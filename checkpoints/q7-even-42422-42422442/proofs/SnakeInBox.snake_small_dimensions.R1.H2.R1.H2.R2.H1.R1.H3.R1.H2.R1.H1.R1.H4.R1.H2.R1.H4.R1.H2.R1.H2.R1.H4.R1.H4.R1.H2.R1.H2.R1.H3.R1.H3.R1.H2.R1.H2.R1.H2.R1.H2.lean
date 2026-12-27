import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit003356
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem balance (w : List Nat) (bounds : ∀ x ∈ w, x < 64)
    (pairs : paired w) : 2 * w.countP odd6 = w.length := by
  match w with
  | [] => simp
  | [_] => exact False.elim pairs
  | x :: y :: xs =>
    have ih := balance xs (fun z hz => bounds z (by simp [hz])) pairs.2
    have f := flip x y (bounds x (by simp)) pairs.1
    cases ex : odd6 x <;> cases ey : odd6 y <;>
      simp [ex,ey] at f ⊢ <;> omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
-- true indexes odd holes (the two even ports).
def fstPort (b : Bool) : Nat := if b then 0 else 28
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [12,60]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [20,24,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [36,40,45,46]
def region (b : Bool) := common b ++ exclL b ++ exclR b
def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def outside (b : Bool) := (columns b).filter (fun x => !(region b).contains x)
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem balanceBoth (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w) (b : Bool) : missing w (columns b) = 8 := by
  have no : (columns b).Nodup := List.nodup_range.sublist List.filter_sublist
  have bal := balance w bounds pairs
  have cnt : w.countP (fun x => odd6 x == b) = 24 := by
    have splitCount (l : List Nat) :
        l.countP odd6 + l.countP (fun x => !odd6 x) = l.length := by
      induction l with
      | nil => simp
      | cons x xs ih => cases e : odd6 x <;> simp [e] <;> omega
    have := splitCount w
    cases b
    · simp; change w.countP (fun x => !odd6 x) = 24; omega
    · simp; change w.countP odd6 = 24; omega
  have eq : ((columns b).filter w.contains).length = w.countP (fun x => odd6 x == b) := by
    rw [List.countP_eq_length_filter]
    apply Nat.le_antisymm
    · apply List.Nodup.length_le_of_subset (no.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem] at hx ⊢
      exact ⟨hx.2,hx.1.2⟩
    · apply List.Nodup.length_le_of_subset (nd.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem,List.mem_range] at hx ⊢
      exact ⟨⟨bounds x hx.1,hx.2⟩,hx.1⟩
  have part := partition (columns b) w (fun _ => true)
  have trivialFilter (l : List Nat) : l.filter (fun _ => true) = l := by
    induction l with
    | nil => rfl
    | cons x xs ih => simp [ih]
  simp only [List.countP_eq_length_filter, trivialFilter] at part
  have total : (columns b).length = 32 := by cases b <;> decide
  unfold missing
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem missing_append (w a b : List Nat) :
    missing w (a++b) = missing w a + missing w b := by simp [missing,List.filter_append]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem demand (w ns : List Nat) (x : Nat) (nsOk : ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y)
    (degree : w.countP (adjacent x) ≤ 2) : 4 ≤ missing w ns := by
  have part := partition ns w (adjacent x)
  have all (l : List Nat) (h : ∀ y ∈ l, adjacent x y) : l.countP (adjacent x) = l.length := by
    induction l with
    | nil => rfl
    | cons y ys ih =>
      simp [h y (by simp),ih (fun z hz => h z (by simp [hz]))]
  have sub := subsetCount ns w (adjacent x) nsOk.1
  rw [all ns nsOk.2.2,all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1),
    all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at part
  rw [all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at sub
  unfold missing; omega

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,28,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  have dl := demand w (common b ++ exclL b) (fstPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have dr := demand w (common b ++ exclR b) (sndPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at dl dr bound
  exact ⟨eight,by omega,by omega,by omega⟩
end Q7.Orbit003356
namespace Q7.Orbit003356
abbrev Path := Fin 52 → Bool × Fin 64
abbrev pack (x : Fin 64) := x.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_lt (x : Fin 64) : pack x < 64 := x.isLt
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_injective : Function.Injective pack := fun _ _ e => Fin.ext e
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧ ∀ i j,
  ((p i).1=(p j).1 ∧ adjacent (col p i) (col p j)) ∨ ((p i).1≠(p j).1 ∧ (p i).2=(p j).2) ↔
  i.val+1=j.val ∨ j.val+1=i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adj_pack (x y : Fin 64) : adjacent (pack x) (pack y) ↔ adjacent (pack x) (pack y) := Iff.rfl
def Ports (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47) :=
  [col p ⟨a,by omega⟩,col p ⟨a+1+b+1,by omega⟩,
   col p ⟨a+1+b+1+c,by omega⟩,col p ⟨a+1+b+1+c+1+d+1,by omega⟩]

def side (p : Path) (k l m n : Nat) (i : Nat) :=
  if i ≤ k ∨ (l < i ∧ i ≤ m) ∨ n < i then (p 0).1 else !(p 0).1


def Shape (p : Path) (a b c d e : Nat) :=
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sides (p : Path) (a b c d e : Nat) (_ : a+b+c+d+e=47) (sh : Shape p a b c d e) :
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val := sh
structure Cuts where
  k : Nat
  l : Nat
  m : Nat
  n : Nat
  kl : k+1 < l
  lm : l+1 < m
  mn : m+1 < n
  hi : n < 51

def Cuts.cross (t : Cuts) (i : Nat) := i=t.k ∨ i=t.l ∨ i=t.m ∨ i=t.n
def Cuts.rank (t : Cuts) (i : Nat) :=
  if i ≤ t.k then i else if i ≤ t.l then i-1 else if i ≤ t.m then i-2 else if i ≤ t.n then i-3 else i-4

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem step (t : Cuts) (p : Path) (ord : Good p)
    (sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val)
    (i j : Fin 52) (ij : i.val+1=j.val) :
    (t.cross i.val ∧ t.rank i.val = t.rank j.val ∧ col p i = col p j ∧ (p i).1 ≠ (p j).1) ∨
    (¬t.cross i.val ∧ t.rank i.val + 1 = t.rank j.val ∧ adjacent (col p i) (col p j)) := by
  have a := t.kl
  have b := t.lm
  have c := t.mn
  have dh : (p i).1 ≠ (p j).1 ↔ t.cross i.val := by
    rw [sh,sh]
    unfold side Cuts.cross
    split <;> split <;> simp <;> omega
  rcases (ord.2 i j).mpr (Or.inl ij) with h | h
  · have nc := mt dh.mpr (fun z => z h.1)
    refine Or.inr ⟨nc,?_,(adj_pack _ _).mpr h.2⟩
    unfold Cuts.cross at nc
    unfold Cuts.rank
    repeat' first | omega | split
  · have cr := dh.mp h.1
    refine Or.inl ⟨cr,?_,congrArg pack h.2,h.1⟩
    unfold Cuts.cross at cr
    unfold Cuts.rank
    repeat' first | omega | split

def Cuts.pick (t : Cuts) (i : Fin 48) : Fin 52 :=
  ⟨if i.val ≤ t.k then i.val else if i.val+1 ≤ t.l then i.val+1 else
    if i.val+2 ≤ t.m then i.val+2 else if i.val+3 ≤ t.n then i.val+3 else i.val+4,
    by repeat' first | omega | split⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.right (t : Cuts) (i : Fin 48) : t.rank (t.pick i) = i.val := by
  unfold pick rank
  simp only
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.bound (t : Cuts) (i : Fin 52) : t.rank i.val < 48 := by
  have := t.kl; have := t.lm; have := t.mn; have := t.hi
  unfold rank
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.fiber (t : Cuts) (i j : Fin 52) (le : i.val < j.val) :
    t.rank i.val = t.rank j.val → i.val+1=j.val := by
  have := t.kl; have := t.lm; have := t.mn
  unfold rank
  repeat' first | omega | split | intro

structure Trace (t : Cuts) (p : Path) : Prop where
  ord : Good p
  sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val

variable {t : Cuts} {p : Path}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.same (h : Trace t p) (i j : Fin 52) :
    col p i = col p j ↔ t.rank i.val = t.rank j.val := by
  have f : ∀ u v : Fin 52, u.val + 1 = v.val →
      (col p u = col p v ↔ t.rank u.val = t.rank v.val) := by
    intro u v uv
    rcases step t p h.ord h.sh u v uv with a|a
    · exact iff_of_true a.2.2.1 a.2.1
    · have ne : col p u ≠ col p v := by
        intro eq
        have ad := a.2.2
        rw [eq, adjacent,Nat.xor_self] at ad
        contradiction
      exact iff_of_false ne (by have := a.2.1; omega)
  constructor
  · intro eq
    by_cases s : (p i).1 = (p j).1
    · rw [h.ord.1 (Prod.ext s (pack_injective eq))]
    rcases (h.ord.2 i j).mp (Or.inr ⟨s,pack_injective eq⟩) with a|a
    · exact (f i j a).mp eq
    · exact ((f j i a).mp eq.symm).symm
  · intro e
    by_cases l : i.val < j.val
    · exact (f i j (t.fiber i j l e)).mpr e
    by_cases g : j.val < i.val
    · exact ((f j i (t.fiber j i g e.symm)).mpr e.symm).symm
    rw [show i=j from Fin.ext (by omega)]

def walk (t : Cuts) (p : Path) := List.ofFn fun i : Fin 48 => col p (t.pick i)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.mem (h : Trace t p) (x : Nat) : x ∈ walk t p ↔ ∃ i, col p i = x := by
  rw [walk,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩; exact ⟨_,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨_,t.bound i⟩,(h.same _ _).mpr (t.right _)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.nd (h : Trace t p) : (walk t p).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  simp only [walk,List.getElem_ofFn] at eq
  have e := (h.same _ _).mp eq
  rw [t.right,t.right] at e
  exact Nat.ne_of_lt lt e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem paired_fn {n : Nat} (f : Fin n → Nat) (even : n%2 = 0)
    (adj : ∀ i j, i.val+1=j.val → adjacent (f i) (f j)) : paired (List.ofFn f) := by
  match n with
  | 0 => simp [paired]
  | 1 => omega
  | n+2 =>
    rw [List.ofFn_succ,List.ofFn_succ,paired]
    exact ⟨adj 0 (Fin.succ 0) rfl,paired_fn _ (by omega) (fun i j e =>
      adj i.succ.succ j.succ.succ (by simp; omega))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.pairs (h : Trace t p) : paired (walk t p) := by
  apply paired_fn _ (by decide)
  intro i j ij
  have r := t.right j
  have pos : 0 < (t.pick j).val := by
    apply Classical.byContradiction; intro e
    rw [show (t.pick j).val=0 by omega] at r
    simp [Cuts.rank] at r
    omega
  let v : Fin 52 := ⟨(t.pick j).val - 1,by omega⟩
  have ev : v.val+1=(t.pick j).val := by simp [v]; omega
  rcases step t p h.ord h.sh v (t.pick j) ev with a|a
  · have ne : (t.pick j).val ≠ 0 := by omega
    have pick_first : ∀ u : Fin 52, t.rank u.val = j.val → (t.pick j).val ≤ u.val := by
      intro u
      unfold Cuts.rank Cuts.pick
      simp only
      repeat' first | omega | split | intro
    have := pick_first v (a.2.1.trans r)
    omega
  · have eq := (h.same v (t.pick i)).mpr (by rw [t.right]; have := a.2.1; omega)
    rw [← eq]
    exact a.2.2

def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧
  col p i = x ∧ col p j = x ∧ (p i).1 ≠ (p j).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.doubled (h : Trace t p) (i : Fin 52) (cr : t.cross i.val) : Double p (col p i) := by
  have b : i.val < 51 := by
    have := t.kl; have := t.lm; have := t.mn; have := t.hi
    unfold Cuts.cross at cr
    omega
  let j : Fin 52 := ⟨i.val+1,by omega⟩
  rcases step t p h.ord h.sh i j rfl with a|a
  · exact ⟨i,j,rfl,rfl,a.2.2.1.symm,a.2.2.2⟩
  · exact (a.1 cr).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.degree (h : Trace t p) (x : Nat) (dbl : Double p x) :
    (walk t p).countP (adjacent x) ≤ 2 := by
  obtain ⟨i,j,ij,ci,cj,ne⟩ := dbl
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(j.val+1)%52,by omega⟩
  rw [List.countP_eq_length_filter]
  suffices sub : (walk t p).filter (adjacent x) ⊆ [col p l,col p r] from
    (h.nd.sublist List.filter_sublist).length_le_of_subset sub
  intro y mem
  obtain ⟨m,a⟩ := List.mem_filter.mp mem
  obtain ⟨v,rfl⟩ := (h.mem y).mp m
  have sep : col p v ≠ x := by
    intro eq
    rw [eq,adjacent,Nat.xor_self] at a
    contradiction
  have vi : v ≠ i := fun e => sep (e ▸ ci)
  have vj : v ≠ j := fun e => sep (e ▸ cj)
  have close : ∀ u, col p u = x → (p u).1 = (p v).1 →
      u.val+1=v.val ∨ v.val+1=u.val := by
    intro u c s
    rw [← c] at a
    exact (h.ord.2 u v).mp (Or.inl ⟨s,(adj_pack _ _).mp a⟩)
  by_cases si : (p i).1 = (p v).1
  · have := close i ci si
    have eq : v = l := Fin.ext (by simp [l]; omega)
    exact List.mem_cons.mpr (Or.inl (congrArg (col p) eq))
  · have sj : (p j).1 = (p v).1 := by
      cases e : (p i).1 <;> cases f : (p j).1 <;> cases g : (p v).1 <;> simp_all
    have := close j cj sj
    have eq : v = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show j.val+1<52 by omega)]; omega)
    simp [eq]

def cutsOf (a b c d e : Nat) (len : a+b+c+d+e=47) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) :
    Cuts := ⟨a,a+b+1,a+b+c+2,a+b+c+d+3,by omega,by omega,by omega,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem port_double {a b c d e : Nat} {len : a+b+c+d+e=47} {hb : 2≤b} {hc : 2≤c} {hd : 2≤d}
    (h : Trace (cutsOf a b c d e len hb hc hd) p) (x : Nat)
    (hx : x ∈ Ports p a b c d e len) : Double p x := by
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false] at hx
  have after : ∀ i : Fin 52, i.val = a+1+b+1 ∨ i.val = a+1+b+1+c+1+d+1 → Double p (col p i) := by
    intro i e1
    let j : Fin 52 := ⟨i.val-1,by omega⟩
    have cr : (cutsOf a b c d e len hb hc hd).cross j.val := by
      simp only [Cuts.cross,cutsOf,j]
      rcases e1 with e1|e1
      · right; left; omega
      · right; right; right; omega
    rcases step _ _ h.ord h.sh j i (by simp [j]; omega) with g|g
    · rw [← g.2.2.1]; exact h.doubled j cr
    · exact (g.1 cr).elim
  rcases hx with rfl|rfl|rfl|rfl
  · exact h.doubled _ (Or.inl rfl)
  · exact after _ (Or.inl rfl)
  · apply h.doubled; right; right; left; simp [cutsOf]; omega
  · exact after _ (Or.inr rfl)

end Q7.Orbit003356
namespace Cert003356
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

def pos (i : Nat) := 2^(2*i)
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem resolve (f : Nat → Bool) (a b i : Nat) (u : Valid f a) (v : Valid f b) :
    Valid f ((a ^^^ pos i) ||| (b ^^^ neg i)) := by
  obtain ⟨x,hx,ex⟩ := u
  obtain ⟨y,hy,ey⟩ := v
  by_cases h : 2*i=x
  · by_cases g : 2*i+1=y
    · subst x y
      rw [show 2*i/2=i by omega,show 2*i%2=0 by omega] at ex
      rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega] at ey
      simp_all
    · exact ⟨y,by simp [Nat.testBit_or,Nat.testBit_xor,neg,g,hy],ey⟩
  · exact ⟨x,by simp [Nat.testBit_or,Nat.testBit_xor,pos,h,hx],ex⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem empty (f : Nat → Bool) (h : Valid f 0) : False := by
  obtain ⟨k,hk,_⟩ := h
  simp at hk
end Cert003356
namespace Cert003356
open Q7.Orbit003356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,28,44,48]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

structure Model (f : Assignment) : Prop where
  port : ∀ x s, x ∈ ports → s < 2 → f (slot x s) = true
  sep : ∀ x, x < 64 → x ∉ ports → f (slot x 0) = true → f (slot x 1) = true → False
  upper : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 2 else 3) → f (slot x s) = true →
    (∀ y ∈ ns, f (slot y s) = true) → False
  lower : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 6 else 5) → f (slot x s) = true →
    (s = 0 ∧ f (endpoint x) = true) ∨ ∃ y ∈ ns, f (slot y s) = true
  bit : ∀ x i, x < 64 → i < 6 → f (endpoint x) = true → f (digit x i) = true
  conflict : ∀ k, k < 12 → f (193+2*k) = true → f (194+2*k) = true → False
  limit : ∀ b xs cs, xs.Nodup → cs.Nodup → xs ⊆ outside b → cs ⊆ common b →
    xs.length + cs.length = 3 → (∀ y ∈ cs, present f y) → ∃ x ∈ xs, present f x

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

namespace Model
variable {f : Assignment} (m : Model f)
include m
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pinC (x s : Nat) (h : x ∈ ports ∧ s < 2) : Valid f (pos (slot x s)) :=
  posOk (m.port x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sepC (x : Nat) (h : x < 64 ∧ x ∉ ports) : Valid f (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : f (slot x 0)
  · exact right (negOk (m.sep x h.1 h.2 a))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem upC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 2 else 3)) :
    Valid f (neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · apply right
    apply Classical.byContradiction
    intro no
    apply m.upper x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a
    intro y hy
    exact Classical.byContradiction (fun ne => no (anyOk (g:=fun z => neg (slot z s)) hy (negOk ne)))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem lowC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 6 else 5)) :
    Valid f (neg (slot x s) ||| (if s = 0 then pos (endpoint x) else 0) |||
      lits (fun y => pos (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · rcases m.lower x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a with ⟨rfl,b⟩|⟨y,hy,b⟩
    · exact left (right (posOk b))
    · exact right (anyOk (g:=fun z => pos (slot z s)) hy (posOk b))
  exact left (left (negOk a))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bitC (x i : Nat) (h : x < 64 ∧ i < 6) : Valid f (neg (endpoint x) ||| pos (digit x i)) := by
  by_cases a : f (endpoint x)
  · exact right (posOk (m.bit x i h.1 h.2 a))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem conC (k : Nat) (h : k < 12) : Valid f (neg (193+2*k) ||| neg (194+2*k)) := by
  by_cases a : f (193+2*k)
  · exact right (negOk (m.conflict k h a))
  exact left (negOk a)
def both (x : Nat) := pos (slot x 0) ||| pos (slot x 1)
def regionList (b : Bool) : List Nat :=
  if b then [7,11,13,14,19,21,22,25,26,31,35,37,38,41,42,47,55,59,61,62]
  else [3,5,6,9,10,15,17,18,23,27,33,34,39,43,51,53,54,57,58,63]
def which (s t x : Nat) := if x < 32 then s else t
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem poolC (b : Bool) (xs cs : List Nat) (s t : Nat)
    (h : xs.Nodup ∧ cs.Nodup ∧ xs ⊆ regionList b ∧ cs ⊆ common b ∧
      xs.length + cs.length = 3 ∧ s<2 ∧ t<2) :
    Valid f (lits both xs ||| lits (fun y => neg (slot y (which s t y))) cs) := by
  obtain ⟨nx,nc,xo,cc,len,hs,ht⟩ := h
  have sub : regionList b ⊆ outside b := by cases b <;> decide
  by_cases a : ∀ y ∈ cs, f (slot y (which s t y)) = true
  · have pc : ∀ y ∈ cs, present f y := by
      intro y hy
      have e := a y hy
      have dy : which s t y < 2 := by unfold which; split <;> assumption
      rcases (show which s t y = 0 ∨ which s t y = 1 by omega) with g|g
      · rw [g] at e; exact Or.inl e
      · rw [g] at e; exact Or.inr e
    obtain ⟨x,hx,p⟩ := m.limit b xs cs nx nc (fun _ h => sub (xo h)) cc len pc
    apply left
    apply anyOk hx
    exact p.elim (fun u => left (posOk u)) (fun u => right (posOk u))
  · apply right
    apply Classical.byContradiction
    intro no
    apply a
    intro y hy
    exact Classical.byContradiction (fun ne =>
      no (anyOk (g:=fun z => neg (slot z (which s t z))) hy (negOk ne)))
end Model
end Cert003356
namespace Q7.Orbit003356
open Cert003356
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

structure Physical (t : Cuts) (p : Path) : Prop extends Trace t p where
  dbl : ∀ x ∈ ports, Double p x
  only : ∀ i : Fin 52, t.cross i.val → col p i ∈ ports

variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physical {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : Ports p a b c d e len = ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x (portsEq.symm ▸ hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  rw [←portsEq]
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical t p) : layer p 51 = 0 := by
  have e := h.sh 51
  rw [side,if_pos (by right; right; exact t.hi)] at e
  exact if_pos e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.both (h : Physical t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.sameCol (h : Physical t p) (i j : Fin 52) (eq : col p i = col p j) (ne : i ≠ j) :
    col p i ∈ ports := by
  have dif : (p i).1 ≠ (p j).1 := fun e => ne (h.ord.1 (Prod.ext e (pack_injective eq)))
  have cross : ∀ u v : Fin 52, u.val+1=v.val → col p u = col p v → col p u ∈ ports := by
    intro u v uv e
    rcases step _ _ h.ord h.sh u v uv with g|g
    · exact h.only u g.1
    · have := (h.toTrace.same u v).mp e
      have := g.2.1
      omega
  rcases (h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective eq⟩) with a|a
  · exact cross i j a eq
  · rw [eq]; exact cross j i a eq.symm

def color (p : Path) (i : Fin 52) : Bool := odd6 (col p i) != (p i).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flipSix (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.opp (h : Physical t p) : odd6 (col p 0) ≠ odd6 (col p 51) := by
  have flip : ∀ i j : Fin 52, i.val+1=j.val → color p j = !(color p i) := by
    intro i j ij
    unfold color
    rcases (h.ord.2 i j).mpr (Or.inl ij) with ⟨s,a⟩|⟨s,a⟩
    · have e := flipSix _ _ (col_lt p i) ((adj_pack _ _).mpr a)
      rw [s]
      revert e
      change (odd6 (col p i) != odd6 (col p j)) = true → _
      cases odd6 (col p i) <;> cases odd6 (col p j) <;> cases (p j).1 <;> decide
    · rw [show col p i = col p j from congrArg pack a,Bool.eq_not_of_ne s]
      cases odd6 (col p j) <;> cases (p j).1 <;> decide
  have parity : ∀ n (hn : n < 52), color p ⟨n,hn⟩ =
      if n%2=0 then color p 0 else !(color p 0) := by
    intro n
    induction n with
    | zero => intro; rfl
    | succ n ih =>
      intro hn
      rw [flip ⟨n,by omega⟩ ⟨n+1,hn⟩ rfl,ih]
      split <;> split <;> first | omega | simp
  have e : color p 51 = !(color p 0) := parity 51 (by decide)
  have s : (p 51).1 = (p 0).1 := (layer_eq p 51 0).mp (by rw [h.endLayer];simp [layer])
  intro eq
  unfold color at e
  rw [eq,s] at e
  exact (Bool.not_eq_self _).mp e.symm

open scoped Classical
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 192 then EndAt p (n-129)
                else ∃ x i, EndAt p x ∧ i < 6 ∧ digit x i = n)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem atEnd {x : Nat} (hx : x < 64) : assign p (endpoint x) = true ↔ EndAt p x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),show 129+x-129=x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bits {x i : Nat} (hx : x < 64) (hi : i < 6) (a : assign p (endpoint x) = true) :
    assign p (digit x i) = true := by
  have lo : 192 < digit x i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨x,i,(atEnd hx).mp a,hi,rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.conflict (h : Physical t p) (k : Nat) (_ : k < 12)
    (a : assign p (193+2*k) = true) (b : assign p (194+2*k) = true) : False := by
  unfold assign at a b
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)] at a b
  obtain ⟨x,i,ex,hi,dx⟩ := a
  obtain ⟨y,j,ey,hj,dy⟩ := b
  unfold digit at dx dy
  have eq : odd6 x = odd6 y ∧ i = j := by
    cases px : odd6 x <;> cases py : odd6 y <;>
      cases bx : x.testBit i <;> cases byy : y.testBit j <;>
      simp only [px,py,bx,byy,Bool.toNat_false,Bool.toNat_true] at dx dy <;> simp <;> omega
  have xy : x = y := by
    have neq := h.opp
    rcases ex with rfl|rfl <;> rcases ey with rfl|rfl <;> first | rfl | exact (neq eq.1).elim | exact (neq eq.1.symm).elim
  rw [xy,eq.2] at dx
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.present_iff (h : Physical t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ walk t p := by
  rw [present, cell hx (by decide),cell hx (by decide), h.toTrace.mem]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adjBound {x y : Nat} (bx : x < 64) (a : adjacent x y) : y < 64 := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => decide ((i.val ^^^ k) < 64)) = true := by decide
  have g := List.all_eq_true.mp (all ⟨x,bx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp [← Nat.xor_assoc] at g
  exact g

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.upper (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 2 else 3)
    (a : assign p (slot x s)) (all : ∀ y ∈ ns, assign p (slot y s) = true) : False := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have close : ∀ j : Fin 52, (i.val+1=j.val ∨ j.val+1=i.val) →
      col p j ∈ [col p l,col p r] := by
    intro j e
    rcases e with e|e
    · have g : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)]; omega)
      simp [g]
    · have g : j=l := Fin.ext (by simp [l]; omega)
      simp [g]
  have sub : ns ⊆ [col p l,col p r] := by
    intro y hy
    have adj := n.2 y hy
    obtain ⟨j,cj,lj⟩ := (cell (adjBound bx adj) bs).mp (all y hy)
    rw [← ci,← cj] at adj
    rw [← cj]
    exact close j ((h.ord.2 i j).mp (Or.inl ⟨(layer_eq p i j).mp (li.trans lj.symm),
      (adj_pack _ _).mp adj⟩))
  split at sz
  · rename_i hit
    have hp : x ∈ ports := List.contains_iff_mem.mp hit
    have xx : x ∉ ns := by
      intro hx
      have ad := n.2 x hx
      rw [adjacent,Nat.xor_self] at ad; contradiction
    have ox : x ∈ [col p l,col p r] := by
      obtain ⟨j,cj,lj⟩ := h.both x (1-s) hp (by omega)
      have dif : (p i).1 ≠ (p j).1 := by
        intro e
        have := (layer_eq p i j).mpr e
        omega
      rw [← cj]
      exact close j ((h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective (ci.trans cj.symm)⟩))
    have b := (List.nodup_cons.mpr ⟨xx,n.1⟩).length_le_of_subset (List.cons_subset.mpr ⟨ox,sub⟩)
    simp [sz] at b
  · have b := n.1.length_le_of_subset sub
    simp [sz] at b

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.lower (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 6 else 5)
    (a : assign p (slot x s)) :
    (s = 0 ∧ assign p (endpoint x) = true) ∨ ∃ y ∈ ns, assign p (slot y s) = true := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  by_cases lo : i = 0
  · subst i
    exact Or.inl ⟨by simpa [layer] using li.symm,(atEnd bx).mpr (Or.inl ci)⟩
  by_cases hi : i = 51
  · subst i
    exact Or.inl ⟨li.symm.trans h.endLayer,(atEnd bx).mpr (Or.inr ci)⟩
  right
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨i.val+1,by omega⟩
  have le : l.val+1=i.val := by simp [l]; omega
  have re : i.val+1=r.val := rfl
  have lr : col p l ≠ col p r := by
    intro eq
    have := t.fiber l r (by omega) ((h.toTrace.same l r).mp eq)
    omega
  apply Classical.byContradiction
  intro no
  have near : ∀ j : Fin 52, i.val+1=j.val ∨ j.val+1=i.val →
      (col p j = x ∧ x ∈ ports) ∨ (adjacent x (col p j) = true ∧ col p j ∉ ns) := by
    intro j ij
    rcases (h.ord.2 i j).mpr ij with ⟨sl,adj⟩|⟨dif,eq⟩
    · right
      refine ⟨ci ▸ (adj_pack _ _).mpr adj,?_⟩
      intro mem
      exact no ⟨_,mem,(cell (col_lt p j) bs).mpr ⟨j,rfl,((layer_eq p i j).mpr sl).symm.trans li⟩⟩
    · have same : col p i = col p j := congrArg pack eq
      exact Or.inl ⟨same.symm.trans ci,ci ▸ h.sameCol i j same (by omega)⟩
  have six : ∀ y, adjacent x y → y ∉ ns → ns.length ≤ 5 := by
    intro y ad ny
    have b := sixCap (x:=x) (List.nodup_cons.mpr ⟨ny,n.1⟩) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ad
      exact n.2 _ m)
    simp at b
    omega
  have u := near l (Or.inr le)
  have v := near r (Or.inl re)
  simp only [pin,List.contains_iff_mem] at sz
  rcases u with ⟨u,hp⟩|⟨u,nu⟩ <;> rcases v with ⟨v,hq⟩|⟨v,nv⟩
  · exact lr (u.trans v.symm)
  · rw [if_pos hp] at sz; have := six _ v nv; omega
  · rw [if_pos hq] at sz; have := six _ u nu; omega
  · have nd : (col p l :: col p r :: ns).Nodup :=
      List.nodup_cons.mpr ⟨by simp [lr,nu],List.nodup_cons.mpr ⟨nv,n.1⟩⟩
    have b := sixCap (x:=x) nd (by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|m
      · exact u
      · exact v
      exact n.2 _ m)
    simp at b
    split at sz <;> omega
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 28 44 48 = [0,0,3,3,5,6] := by decide

-- A pair of ports has a two-column intersection. If k of these are occupied,
-- at most 2-k columns can be missing outside the two neighborhoods.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.limit (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b)
    (b : Bool) (xs cs : List Nat) (nx : xs.Nodup) (nc : cs.Nodup)
    (xo : xs ⊆ outside b) (cc : cs ⊆ common b)
    (len : xs.length + cs.length = 3) (pc : ∀ y ∈ cs, present (assign p) y) :
    ∃ x ∈ xs, present (assign p) x := by
  apply Classical.byContradiction
  intro no
  let w := walk t p
  have xm : xs.length ≤ missing w (outside b) := by
    apply nx.length_le_of_subset
    intro x hx
    have o := xo hx
    have bx := List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp o).1).1
    have nw : x ∉ w := fun yes => no ⟨x,hx,(h.present_iff bx).mpr yes⟩
    exact List.mem_filter.mpr ⟨o,by simp [nw]⟩
  let vacant := (common b).filter (fun x => !w.contains x)
  have nd : (common b).Nodup := by cases b <;> decide
  have both : (cs ++ vacant).Nodup := by
    refine List.nodup_append.mpr ⟨nc,nd.sublist List.filter_sublist,?_⟩
    intro x hx y hy e
    subst y
    have bx : x<64 := List.mem_range.mp ((show common b ⊆ List.range 64 by cases b <;> decide) (cc hx))
    have mem : x ∈ w := (h.present_iff bx).mp (pc x hx)
    have miss := (List.mem_filter.mp hy).2
    simp [mem] at miss
  have sub : cs ++ vacant ⊆ common b := by
    intro x hx
    exact (List.mem_append.mp hx).elim (fun u => cc u) (fun u => (List.mem_filter.mp u).1)
  have sum := both.length_le_of_subset sub
  rw [List.length_append,show (common b).length = 2 by cases b <;> decide] at sum
  change cs.length + missing w (common b) ≤ 2 at sum
  have bound : missing w (outside b) ≤ missing w (common b) := (cut b).outer
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.limit cut⟩
  · intro x s hx hs
    have bx : x<64 := by
      simp [ports] at hx;omega
    exact (cell bx hs).mpr (h.both x s hx hs)
  · intro x bx out a b
    obtain ⟨i,ci,li⟩ := (cell bx (by decide)).mp a
    obtain ⟨j,cj,lj⟩ := (cell bx (by decide)).mp b
    apply out
    rw [← ci]
    exact h.sameCol i j (ci.trans cj.symm) (by intro e; subst j;omega)
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physicalSet {p : Path} {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x ((portsEq x).mpr hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  apply (portsEq _).mp
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridgeSet (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,28,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit003356
open Q7.Orbit003356 Cert003356



namespace ReplayFast

def Sat (f : Nat → Bool) (m : Nat) : Prop :=
  ∃ i, m.testBit i = true ∧ f (i / 2) = (i % 2 == 0)

def merge (x y k : Nat) : Nat :=
  (x ^^^ (2 ^ (2 * k))) ||| (y ^^^ (2 ^ (2 * k + 1)))

theorem merge_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) :
    Sat f (merge x y k) := by
  obtain ⟨i, h, e⟩ := a
  obtain ⟨j, g, d⟩ := b
  by_cases u : 2 * k = i
  · by_cases v : 2 * k + 1 = j
    · subst i j
      have e' : f k = true := by simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using e
      have d' : f k = false := by
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        rw [h1, h2] at d
        exact d
      rw [e'] at d'; cases d'
    · refine ⟨j, ?_, d⟩
      simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, v, g]
  · refine ⟨i, ?_, e⟩
    simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, u, h]

theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) : Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i, a, _⟩ := h
  simp at a

def evenMask (n : Nat) : Nat := (4 ^ n - 1) / 3

theorem evenMask_succ (n : Nat) : evenMask (n + 1) = 1 + 4 * evenMask n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMask
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMask n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMask n) / 2 = 2 * evenMask n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMask n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMask n) / 2 / 2 = evenMask n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Sat f x) (b : Sat f y) :
    Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact merge_sound a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact merge_sound b a (j / 2)
    · exact or_sound a

/-- Compact sparse clause decoder: packs 13-bit literal indices (supports up to 4,096 vars). -/
def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def lf (v : Nat) : Store4 := .tip (mkLits 64 v)

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Sat f m
  | .node a b c d => Claims4 f a ∧ Claims4 f b ∧ Claims4 f c ∧ Claims4 f d

theorem init4 {s : Store4} {f : Nat → Bool} (h : Claims4 f s) : Good4 f s := by
  induction s with
  | tip m => exact fun _ => h
  | node a b c d iha ihb ihc ihd =>
    obtain ⟨ha, hb, hc, hd⟩ := h; intro i; rw [get4]
    split <;> split
    · exact iha ha _
    · exact ihb hb _
    · exact ihc hc _
    · exact ihd hd _

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

/-- Chunked splice: transfers ONLY the changed live slots between independent kernel theorems,
    resetting Lean's WHNF cache so peak RAM stays flat across arbitrary numbers of chunks! -/
def fits4 (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i, v) :: t => (get4 s i == mkLits 64 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 64 v)

theorem splice4 {f : Nat → Bool} {depth n : Nat} {s : Store4} (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth s a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hs
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

theorem finish_prog {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = 0) : False := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact refute h

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s32619 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8120967233) (lf 9076861030542101807152) (lf 57349)) (node (lf 8486322024707295297670) (lf 1135012667535679552) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12819292335) (lf 8053702696) (lf 12819292335) (lf 12819292335)) (node (lf 8389402717) (lf 7674512142180183867400) (lf 8389402717) (lf 8389402717))) (node (node (lf 13422895238) (lf 3391797) (lf 13422895238) (lf 13422895238)) (node (lf 26941189349415) (lf 131951999451166) (lf 26941189349415) (lf 26941189349415)) (node (lf 14564270279) (lf 8855301946572114755638) (lf 14564270279) (lf 14564270279)) (node (lf 15906709733) (lf 6051207673089068548108) (lf 15906709733) (lf 15906709733))) (node (node (lf 5704491029) (lf 3211625) (lf 5704491029) (lf 5704491029)) (node (lf 64324987297813) (lf 112163071557696) (lf 64324987297813) (lf 64324987297813)) (node (lf 62127843418185) (lf 1062934733338279944) (lf 62127843418185) (lf 62127843418185)) (node (lf 139104127639757) (lf 6125057704176870785044) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 10537312397) (lf 85767142006812) (lf 10537312397) (lf 10537312397)) (node (lf 3825639465) (lf 774706000279437342) (lf 3825639465) (lf 3825639465)) (node (lf 135804250415255) (lf 936839992360697894) (lf 135804250415255) (lf 135804250415255)) (node (lf 139104664576213) (lf 9002758795676143108132) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 729663413244969092) (lf 3227913) (lf 9003056051943247773766) (lf 729663413244969092)) (node (lf 57727112224777) (lf 8053702723) (lf 57727112224777) (lf 57727112224777)) (node (lf 869299194305118384) (lf 864785694508711980) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 14832738461) (lf 8560027915313891016712) (lf 14832738461) (lf 14832738461))) (node (node (lf 42334217805837) (lf 3408193) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318524477583) (lf 16912449576) (lf 97318524477583) (lf 97318524477583)) (node (lf 119311039013001) (lf 8855446067257749012544) (lf 119311039013001) (lf 119311039013001)) (node (lf 6912794663) (lf 8707610877302113878028) (lf 6912794663) (lf 6912794663))) (node (node (lf 3691241495) (lf 3449251) (lf 3691241495) (lf 3691241495)) (node (lf 134702322458773) (lf 116561923440716) (lf 134702322458773) (lf 134702322458773)) (node (lf 1080987069898653896) (lf 1107970729880502284) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 9298226494919463764140) (lf 9002902902068126203924) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 14966579343) (lf 1008893184392585246) (lf 14966579343) (lf 14966579343)) (node (lf 516147) (lf 819742001653530654) (lf 516147) (lf 516147)) (node (lf 48934106603593) (lf 936849885817864248) (lf 48934106603593) (lf 48934106603593)) (node (lf 13798705064518622167094) (lf 7969885242734605287460) (lf 13798705064518622167094) (lf 13798705064518622167094)))) (node (node (node (lf 1220741) (lf 3473693) (lf 1220741) (lf 1220741)) (node (lf 24741897609229) (lf 1135039058432458864) (lf 24741897609229) (lf 24741897609229)) (node (lf 125358554284164) (lf 819750797746552878) (lf 125358554284164) (lf 125358554284164)) (node (lf 6510338137) (lf 7305739390291907379208) (lf 6510338137) (lf 6510338137))) (node (node (lf 918828892453707908) (lf 3408207) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 35737416605737) (lf 105564793733166) (lf 35737416605737) (lf 35737416605737)) (node (lf 12249124504285802504204) (lf 8855401037858544992332) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 108807751488355205487820872) (lf 9002677718788222386190) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 963857191810515078) (lf 11544059948) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 93696104730989123407855638) (lf 138552693194836) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14564368595) (lf 747682760227078164) (lf 14564368595) (lf 14564368595)) (node (lf 7584161873) (lf 7969732112650693017622) (lf 7584161873) (lf 7584161873))) (node (node (lf 1368227) (lf 94563235029036) (lf 1368227) (lf 1368227)) (node (lf 1548349) (lf 9298239963929923944478) (lf 1548349) (lf 1548349)) (node (lf 123709622509781) (lf 1044953871208480856) (lf 123709622509781) (lf 123709622509781)) (node (lf 8121131113) (lf 9076861023945032040484) (lf 8121131113) (lf 8121131113)))) (node (node (node (lf 13355786375) (lf 3227943) (lf 13355786375) (lf 13355786375)) (node (lf 103915728511141) (lf 123155772080156) (lf 103915728511141) (lf 103915728511141)) (node (lf 117661167575174) (lf 1135002771931463726) (lf 117661167575174) (lf 117661167575174)) (node (lf 1925349) (lf 9002983960264349253640) (lf 1925349) (lf 1925349))) (node (node (lf 1204243) (lf 3359067) (lf 1204243) (lf 1204243)) (node (lf 131954281685164) (lf 117659824472116) (lf 131954281685164) (lf 131954281685164)) (node (lf 44535523106831) (lf 1135030259722158176) (lf 44535523106831) (lf 44535523106831)) (node (lf 1941739) (lf 9076536752677232869390) (lf 1941739) (lf 1941739))) (node (node (lf 1261056277933637640) (lf 15033172003) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 9076653869361651925158) (lf 7379472334386467536924) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 65426915254295) (lf 1107970730551590934) (lf 65426915254295) (lf 65426915254295)) (node (lf 16577896691) (lf 7969885235038023893014) (lf 16577896691) (lf 16577896691))) (node (node (lf 1026919682161262724) (lf 918834384642531382) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 16980091061) (lf 1135006070465789992) (lf 16980091061) (lf 16980091061)) (node (lf 680011) (lf 6789032397843495747592) (lf 680011) (lf 680011)) (node (lf 114852565098911132447113276) (lf 9002983976757023670310) (lf 114852565098911132447113276) (lf 114852565098911132447113276))))) (node (node (node (node (lf 548869) (lf 3162371) (lf 8560226100085774745656) (lf 548869)) (node (lf 57727112241189) (lf 112161125417036) (lf 57727112241189) (lf 57727112241189)) (node (lf 1564847) (lf 1008923970718318632) (lf 1564847) (lf 1564847)) (node (lf 6241820701) (lf 6789077433839769534472) (lf 6241820701) (lf 6241820701))) (node (node (lf 80396297311661228071944203) (lf 3408183) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 25841409253391) (lf 11677319208) (lf 25841409253391) (lf 25841409253391)) (node (lf 128107132035271) (lf 100063611830326) (lf 128107132035271) (lf 128107132035271)) (node (lf 16443613413) (lf 6125057699778824273932) (lf 16443613413) (lf 16443613413))) (node (node (lf 99516339626131) (lf 3342697) (lf 99516339626131) (lf 99516339626131)) (node (lf 101716973740197) (lf 123158187999296) (lf 101716973740197) (lf 101716973740197)) (node (lf 12396644407632502292552) (lf 698139315498287116) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 132507057823949) (lf 7969732111551181389844) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 14832345229) (lf 1080949679992627228) (lf 14832345229) (lf 14832345229)) (node (lf 8120705081) (lf 86869471985694) (lf 8120705081) (lf 8120705081)) (node (lf 135804653068487) (lf 1098969578946330662) (lf 135804653068487) (lf 135804653068487)) (node (lf 139104664461493) (lf 7674638258362913259556) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 2483101701) (lf 3195149) (lf 8707908152260916215888) (lf 2483101701)) (node (lf 57728185999369) (lf 1080980466318344259) (lf 57728185999369) (lf 57728185999369)) (node (lf 14295867593) (lf 9298059827641410191404) (lf 14295867593) (lf 14295867593)) (node (lf 6510338127) (lf 6789149491433807593480) (lf 6510338127) (lf 6510338127))) (node (node (lf 95118293049483) (lf 3211591) (lf 95118293049483) (lf 95118293049483)) (node (lf 11745452199) (lf 105564659515436) (lf 11745452199) (lf 11745452199)) (node (lf 1663051) (lf 9298239982621621616704) (lf 1663051) (lf 1663051)) (node (lf 15638257831) (lf 8560117989505461846028) (lf 15638257831) (lf 15638257831))) (node (node (lf 47830836371475) (lf 3391869) (lf 47830836371475) (lf 47830836371475)) (node (lf 9002839869819446395028) (lf 13691191372) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14430150867) (lf 738668406630473742) (lf 14430150867) (lf 14430150867)) (node (lf 16175128751) (lf 8560262109091584475156) (lf 16175128751) (lf 16175128751))) (node (node (lf 15100797085) (lf 94568939094056) (lf 15100797085) (lf 15100797085)) (node (lf 94905178124558540946620442) (lf 8855301933377975222302) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6510288983) (lf 936857584546742342) (lf 6510288983) (lf 6510288983)) (node (lf 16577781975) (lf 7969930278730879074340) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1543577607) (lf 3408159) (lf 1543577607) (lf 1543577607)) (node (lf 33538124849165) (lf 86871887822876) (lf 33538124849165) (lf 33538124849165)) (node (lf 47833655336967) (lf 9298023799943902789678) (lf 47833655336967) (lf 47833655336967)) (node (lf 15101321433) (lf 8707691939896383438856) (lf 15101321433) (lf 15101321433))) (node (node (lf 9961448981879698046982) (lf 3244369) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 11216124826914795126824) (lf 116559910174766) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 13758980237) (lf 963886874261880910) (lf 13758980237) (lf 13758980237)) (node (lf 108807751488355205487591464) (lf 6789077437138304417806) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 7896026205551422750854) (lf 12214362166) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 135802102669491) (lf 138552827412566) (lf 135802102669491) (lf 135802102669491)) (node (lf 121510599237781) (lf 972862741596012564) (lf 121510599237781) (lf 121510599237781)) (node (lf 16175177961) (lf 6789149499130388987926) (lf 16175177961) (lf 16175177961))) (node (node (lf 29140078370853) (lf 864786790463569966) (lf 29140078370853) (lf 29140078370853)) (node (lf 4094074925) (lf 864785690750451752) (lf 4094074925) (lf 4094074925)) (node (lf 1008925627905638600) (lf 1062977065811017832) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 66528306077753) (lf 8560081975002093977638) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 11208417415) (lf 3375405) (lf 11208417415) (lf 11208417415)) (node (lf 130304812916909) (lf 10603528222) (lf 130304812916909) (lf 130304812916909)) (node (lf 1646665) (lf 9298023803242437673012) (lf 1646665) (lf 1646665)) (node (lf 1990887) (lf 9003074032256896827400) (lf 1990887) (lf 1990887))) (node (node (lf 10134659219) (lf 3490139) (lf 10134659219) (lf 10134659219)) (node (lf 7717953587) (lf 138550545711156) (lf 7717953587) (lf 7717953587)) (node (lf 100948774286038799349235726) (lf 698134917183275016) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1925291) (lf 6789194530728616263694) (lf 1925291) (lf 1925291))) (node (node (lf 253979) (lf 1335416) (lf 253979) (lf 253979)) (node (lf 9076653868811560468630) (lf 783712105122873372) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 103366625961301253300994070) (lf 891802896575283236) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16577880243) (lf 9002947939163911618582) (lf 16577880243) (lf 16577880243))) (node (node (lf 88858040197222780681601030) (lf 1008906378532118582) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 9298023808193998979228) (lf 105558351282216) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1810635) (lf 8707493781512778776584) (lf 1810635) (lf 1810635)) (node (lf 139104597278908) (lf 9076861025044543668262) (lf 139104597278908) (lf 139104597278908))))) (node (node (node (node (lf 1138821) (lf 3326211) (lf 9076861034940148318264) (lf 1138821)) (node (lf 31338833174537) (lf 1008918473160097859) (lf 31338833174537) (lf 31338833174537)) (node (lf 11806208975238779568176) (lf 138546787581992) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15101305045) (lf 8559964864919107715080) (lf 15101305045) (lf 15101305045))) (node (node (lf 11476787339) (lf 3522871) (lf 11476787339) (lf 11476787339)) (node (lf 11142049619144025096206) (lf 13422362664) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 128106595147913) (lf 918839882334961728) (lf 128106595147913) (lf 128106595147913)) (node (lf 16443547813) (lf 7969732107153134878732) (lf 16443547813) (lf 16443547813))) (node (node (lf 117110136348821) (lf 3482023) (lf 117110136348821) (lf 117110136348821)) (node (lf 134702322573461) (lf 112163608428616) (lf 134702322573461) (lf 134702322573461)) (node (lf 123709085556937) (lf 792718755963994124) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507057627309) (lf 7305739396888977145876) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 10551816850382935736334) (lf 810734798842003486) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 105565532897460) (lf 774706005379743774) (lf 105565532897460) (lf 105565532897460)) (node (lf 9076798002144061571270) (lf 936845489918836784) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1135041812513980596) (lf 9002803831672416895012) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 9463472261) (lf 3244303) (lf 9003074076237361938520) (lf 9463472261)) (node (lf 11745468587) (lf 1080981565829988419) (lf 11745468587) (lf 11745468587)) (node (lf 14295834757) (lf 1080958476622889004) (lf 14295834757) (lf 14295834757)) (node (lf 6375989279) (lf 8707610875103090622472) (lf 6375989279) (lf 6375989279))) (node (node (lf 112710479093893) (lf 3342663) (lf 112710479093893) (lf 112710479093893)) (node (lf 12819226767) (lf 116559775957036) (lf 12819226767) (lf 12819226767)) (node (lf 13758980235) (lf 1135017065582280776) (lf 13758980235) (lf 13758980235)) (node (lf 16577781959) (lf 8707754992490189996044) (lf 16577781959) (lf 16577781959))) (node (node (lf 100615985488019) (lf 3383707) (lf 100615985488019) (lf 100615985488019)) (node (lf 31339772698647) (lf 15033172046) (lf 31339772698647) (lf 31339772698647)) (node (lf 16309182611) (lf 792718756098211854) (lf 16309182611) (lf 16309182611)) (node (lf 131957100691630) (lf 8707908119275567382548) (lf 131957100691630) (lf 131957100691630))) (node (node (lf 15033680028) (lf 138549404860456) (lf 15033680028) (lf 15033680028)) (node (lf 1548443) (lf 8855355976573503766558) (lf 1548443) (lf 1548443)) (node (lf 66526963769429) (lf 1062958374113345606) (lf 66526963769429) (lf 66526963769429)) (node (lf 8121147509) (lf 9076734923155465437220) (lf 8121147509) (lf 8121147509)))) (node (node (node (lf 2617368583) (lf 3522847) (lf 2617368583) (lf 2617368583)) (node (lf 90673421238059478307651596) (lf 98966515908636) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 98530627489893313900199942) (lf 7822338317239982850094) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15101272273) (lf 7969885227341442498568) (lf 15101272273) (lf 15101272273))) (node (node (lf 96217938911371) (lf 3424597) (lf 96217938911371) (lf 96217938911371)) (node (lf 106114751783085) (lf 11677925422) (lf 106114751783085) (lf 106114751783085)) (node (lf 14027432077) (lf 131949449314382) (lf 14027432077) (lf 14027432077)) (node (lf 131957033582820) (lf 6493992582353198022670) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 3825393673) (lf 13422362691) (lf 3825393673) (lf 3825393673)) (node (lf 101717107859607) (lf 16107110512) (lf 101717107859607) (lf 101717107859607)) (node (lf 16443482325) (lf 747682760361295894) (lf 16443482325) (lf 16443482325)) (node (lf 16175145137) (lf 6789194535126662774806) (lf 16175145137) (lf 16175145137))) (node (node (lf 88255274414891845003001860) (lf 1080959575597277230) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8389107757) (lf 1080958476085461032) (lf 8389107757) (lf 8389107757)) (node (lf 123159866671304) (lf 1108015258624950299) (lf 123159866671304) (lf 123159866671304)) (node (lf 66527500640313) (lf 7969822193439333613606) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 1122313) (lf 3359023) (lf 1122313) (lf 1122313)) (node (lf 130303739076749) (lf 100066161770526) (lf 130303739076749) (lf 130303739076749)) (node (lf 57730333745223) (lf 918833288083767348) (lf 57730333745223) (lf 57730333745223)) (node (lf 1089999768121016482) (lf 6124958620587021942796) (lf 1089999768121016482) (lf 1089999768121016482))) (node (node (lf 14161436819) (lf 3408225) (lf 14161436819) (lf 14161436819)) (node (lf 16308936883) (lf 12214452278) (lf 16308936883) (lf 16308936883)) (node (lf 12322848423038629232654) (lf 738675560167014408) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 68727060930637) (lf 9002839848374808018958) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1269907) (lf 711654507528044572) (lf 1269907) (lf 1269907)) (node (lf 66524279136309) (lf 864776898415689756) (lf 66524279136309) (lf 66524279136309)) (node (lf 103367511432038389123694614) (lf 972867689868099620) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 68727597867123) (lf 9076861016248450646038) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 88859811120685952352403462) (lf 954868679756505152) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4362592287) (lf 109956397858856) (lf 4362592287) (lf 4362592287)) (node (lf 1826971) (lf 6493893499862860808200) (lf 1826971) (lf 1826971)) (node (lf 8389599345) (lf 8707691961886615994416) (lf 8389599345) (lf 8389599345))))) (node (node (node (node (lf 1204359) (lf 3547567) (lf 8560262136579375169606) (lf 1204359)) (node (lf 26940786647049) (lf 116553870327875) (lf 26940786647049) (lf 26940786647049)) (node (lf 106115557171377) (lf 7527082324569524437036) (lf 106115557171377) (lf 106115557171377)) (node (lf 14832804045) (lf 6789140484234552836104) (lf 14832804045) (lf 14832804045))) (node (node (lf 1155085) (lf 3473723) (lf 1155085) (lf 1155085)) (node (lf 97318524510375) (lf 14362001448) (lf 97318524510375) (lf 97318524510375)) (node (lf 15638143177) (lf 9298077853035035983936) (lf 15638143177) (lf 15638143177)) (node (lf 7047274567) (lf 6494001588452941152268) (lf 7047274567) (lf 7047274567))) (node (node (lf 954862087049461892) (lf 3277175) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 134702591025317) (lf 131954818023496) (lf 134702591025317) (lf 134702591025317)) (node (lf 123159329734856) (lf 972862741059141644) (lf 123159329734856) (lf 123159329734856)) (node (lf 139104127393965) (lf 9002839851673342902292) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 86441664369572064459407374) (lf 918821190502998046) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12886417588) (lf 7084360459103108497438) (lf 12886417588) (lf 12886417588)) (node (lf 9076798002144061472918) (lf 1098975076504469552) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2023543) (lf 7969822192339821985828) (lf 2023543) (lf 2023543)))) (node (node (node (lf 10000375941) (lf 3424537) (lf 9076897092324469669996) (lf 10000375941)) (node (lf 15772016811) (lf 123153356161091) (lf 15772016811) (lf 15772016811)) (node (lf 15369674885) (lf 7084369475098456277038) (lf 15369674885) (lf 15369674885)) (node (lf 1827031) (lf 7674638242969750470664) (lf 1827031) (lf 1827031))) (node (node (lf 918820095354028164) (lf 3457357) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 35737416622125) (lf 11543707692) (lf 35737416622125) (lf 35737416622125)) (node (lf 12249124504285802504266) (lf 112158239735884) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 66528037642313) (lf 9002983962463372509196) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 118208171532423) (lf 10469531676) (lf 118208171532423) (lf 118208171532423)) (node (lf 34638307581975) (lf 117661971955796) (lf 34638307581975) (lf 34638307581975)) (node (lf 12544308438262711230546) (lf 1044920335231418382) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 62129722695729) (lf 6493992586751244533782) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 15033958556) (lf 864785690951942188) (lf 15033958556) (lf 15033958556)) (node (lf 1466539) (lf 86869472296990) (lf 1466539) (lf 1466539)) (node (lf 6510288969) (lf 1044949473161969744) (lf 6510288969) (lf 6510288969)) (node (lf 8121147481) (lf 9076770951952484466724) (lf 8121147481) (lf 8121147481)))) (node (node (node (lf 4765048839) (lf 3260709) (lf 4765048839) (lf 4765048839)) (node (lf 130304007577771) (lf 112160655638556) (lf 130304007577771) (lf 130304007577771)) (node (lf 118210990497927) (lf 95665565319214) (lf 118210990497927) (lf 118210990497927)) (node (lf 827459) (lf 8560226073697495678984) (lf 827459) (lf 827459))) (node (node (lf 95667109314694) (lf 3424599) (lf 95667109314694) (lf 95667109314694)) (node (lf 105564995961004) (lf 109963242962996) (lf 105564995961004) (lf 105564995961004)) (node (lf 15906480269) (lf 1135023662652391508) (lf 15906480269) (lf 15906480269)) (node (lf 131957033566408) (lf 7969732108252646506510) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 5972860937) (lf 1335374) (lf 5972860937) (lf 5972860937)) (node (lf 135801968418983) (lf 711654511084814364) (lf 135801968418983) (lf 135801968418983)) (node (lf 1761367) (lf 936833944711200790) (lf 1761367) (lf 1761367)) (node (lf 132506789224625) (lf 7969822184643240591382) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 125905692565637) (lf 98961281540148) (lf 125905692565637) (lf 125905692565637)) (node (lf 12953559197) (lf 819754091852234792) (lf 12953559197) (lf 12953559197)) (node (lf 1007709) (lf 5239505895649074839560) (lf 1007709) (lf 1007709)) (node (lf 2072701) (lf 8560226090190170095654) (lf 2072701) (lf 2072701)))) (node (node (node (lf 9195012228) (lf 3178801) (lf 9195012228) (lf 9195012228)) (node (lf 8707709976289488486540) (lf 10603839518) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 48933703852041) (lf 7527136373262611120182) (lf 48933703852041) (lf 48933703852041)) (node (lf 7047258149) (lf 8707502790911056789516) (lf 7047258149) (lf 7047258149))) (node (node (lf 3556941843) (lf 3539297) (lf 3556941843) (lf 3556941843)) (node (lf 1482805) (lf 131953610063926) (lf 1482805) (lf 1482805)) (node (lf 62127843434573) (lf 891797947497889800) (lf 62127843434573) (lf 62127843434573)) (node (lf 68726792233005) (lf 6789077440436839301140) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10478164980977407000588) (lf 864776894858919964) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 66524279136297) (lf 85769960669212) (lf 66524279136297) (lf 66524279136297)) (node (lf 122610110881991) (lf 792724804284579878) (lf 122610110881991) (lf 122610110881991)) (node (lf 66528305913909) (lf 7674593222366639472676) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 819750800901554310) (lf 1080969471201927232) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12953575607) (lf 109959216431144) (lf 12953575607) (lf 12953575607)) (node (lf 999920077649821850) (lf 9002650693891923230728) (lf 999920077649821850) (lf 999920077649821850)) (node (lf 8389533761) (lf 7969930285327948841008) (lf 8389533761) (lf 8389533761)))))) (node (node (node (node (node (lf 90117) (lf 7584096321) (lf 7674737348549831868472) (lf 90117)) (node (lf 26940786663461) (lf 918844280247222339) (lf 26940786663461) (lf 26940786663461)) (node (lf 12819292319) (lf 138546787237928) (lf 12819292319) (lf 12819292319)) (node (lf 6510321693) (lf 7969660047360073564168) (lf 6510321693) (lf 6510321693))) (node (node (lf 13422895236) (lf 3424565) (lf 13422895236) (lf 13422895236)) (node (lf 26941189349391) (lf 10604183582) (lf 26941189349391) (lf 26941189349391)) (node (lf 15638012103) (lf 864791192066850870) (lf 15638012103) (lf 15638012103)) (node (lf 16443580645) (lf 6124994649384040972300) (lf 16443580645) (lf 16443580645))) (node (node (lf 3556941829) (lf 3228009) (lf 3556941829) (lf 3556941829)) (node (lf 93089501971846011145191444) (lf 12885540928) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 62128917192781) (lf 1098963530357309448) (lf 62128917192781) (lf 62128917192781)) (node (lf 139104127639725) (lf 6493992585651732906004) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 12684861589) (lf 954848888547205148) (lf 12684861589) (lf 12684861589)) (node (lf 66524279119913) (lf 783713199668396062) (lf 66524279119913) (lf 66524279119913)) (node (lf 135804116164807) (lf 972868789379727398) (lf 135804116164807) (lf 135804116164807)) (node (lf 139104664576181) (lf 9076545771971115532324) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 1089541) (lf 3293449) (lf 9076861042636729712710) (lf 1089541)) (node (lf 31339370061833) (lf 138546787237955) (lf 31339370061833) (lf 31339370061833)) (node (lf 581699) (lf 7527172396562072010796) (lf 581699) (lf 581699)) (node (lf 16980353181) (lf 8707601867903835865096) (lf 16980353181) (lf 16980353181))) (node (node (lf 9887652997285959254020) (lf 3522881) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 11879702695) (lf 95669054717996) (lf 11879702695) (lf 11879702695)) (node (lf 128107132035209) (lf 1008911877701107776) (lf 128107132035209) (lf 128107132035209)) (node (lf 1908967) (lf 7305703363693911605260) (lf 1908967) (lf 1908967))) (node (node (lf 5838725143) (lf 3539321) (lf 5838725143) (lf 5838725143)) (node (lf 6936804533563976614036) (lf 117661435084876) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1728595) (lf 698139315632504846) (lf 1728595) (lf 1728595)) (node (lf 1974507) (lf 8560226080294565445652) (lf 1974507) (lf 1974507))) (node (node (lf 105014031999119) (lf 1080950779504255006) (lf 105014031999119) (lf 105014031999119)) (node (lf 516139) (lf 9297978755151535980574) (lf 516139) (lf 516139)) (node (lf 66526426882133) (lf 1044936279022436408) (lf 66526426882133) (lf 66526426882133)) (node (lf 113038991888536552793096246) (lf 8560181053094384680996) (lf 113038991888536552793096246) (lf 113038991888536552793096246)))) (node (node (node (lf 1351813) (lf 3490077) (lf 1351813) (lf 1351813)) (node (lf 26941055082509) (lf 1135039055815114819) (lf 26941055082509) (lf 26941055082509)) (node (lf 125358554316932) (lf 7527136368864564609070) (lf 125358554316932) (lf 125358554316932)) (node (lf 6510321745) (lf 7674674271766769500168) (lf 6510321745) (lf 6510321745))) (node (node (lf 1171471) (lf 3457359) (lf 1171471) (lf 1171471)) (node (lf 62125695672361) (lf 109962840309806) (lf 62125695672361) (lf 62125695672361)) (node (lf 14027432139) (lf 963882478497087564) (lf 14027432139) (lf 14027432139)) (node (lf 108807751488355205487820840) (lf 6051207674188580175886) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 963870386419851410) (lf 11543273516) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 93696104703966975552176150) (lf 123159664394326) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 119311307530389) (lf 792718756500865044) (lf 119311307530389) (lf 119311307530389)) (node (lf 7584161841) (lf 8560027923010472411158) (lf 7584161841) (lf 7584161841))) (node (node (lf 1400995) (lf 1008900880973979692) (lf 1400995) (lf 1400995)) (node (lf 4362575925) (lf 1134993975838441502) (lf 4362575925) (lf 4362575925)) (node (lf 119311441764553) (lf 1062968269717995608) (lf 119311441764553) (lf 119311441764553)) (node (lf 8121131097) (lf 6789194543922755797030) (lf 8121131097) (lf 8121131097)))) (node (node (node (lf 10134610055) (lf 3260711) (lf 10134610055) (lf 10134610055)) (node (lf 97318390243469) (lf 131951865233436) (lf 97318390243469) (lf 97318390243469)) (node (lf 126457260597382) (lf 7084369478396991160372) (lf 126457260597382) (lf 126457260597382)) (node (lf 1990885) (lf 8707908112678497615880) (lf 1990885) (lf 1990885))) (node (node (lf 1543675923) (lf 3391835) (lf 1543675923) (lf 1543675923)) (node (lf 1466419) (lf 123157382692916) (lf 1466419) (lf 1466419)) (node (lf 43435743043599) (lf 1135039055815180400) (lf 43435743043599) (lf 43435743043599)) (node (lf 15906726091) (lf 6494001589552452780046) (lf 15906726091) (lf 15906726091))) (node (node (lf 1261056277933621256) (lf 15033172035) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 9076653869361651925142) (lf 7379481341585722294300) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 52232641372183) (lf 747687708499165220) (lf 52232641372183) (lf 52232641372183)) (node (lf 16443662547) (lf 7969930271034297679894) (lf 16443662547) (lf 16443662547))) (node (node (lf 8412526040113556504708) (lf 100060793167926) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12684992669) (lf 1080963973643681832) (lf 12684992669) (lf 12684992669)) (node (lf 104576584825608356753915930) (lf 7305541231908302716936) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 139104664527037) (lf 8707908129171172032550) (lf 139104664527037) (lf 139104664527037))))) (node (node (node (node (lf 90119) (lf 3195139) (lf 9076734934150581715000) (lf 90119)) (node (lf 31339370061863) (lf 112155421147203) (lf 31339370061863) (lf 31339370061863)) (node (lf 1564831) (lf 117655797940264) (lf 1564831) (lf 1564831)) (node (lf 8389369933) (lf 7305586267904576503816) (lf 8389369933) (lf 8389369933))) (node (node (lf 9597722763) (lf 3424567) (lf 9597722763) (lf 9597722763)) (node (lf 34637770711055) (lf 12080021544) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912455614601) (lf 8265105215404137693238) (lf 114912455614601) (lf 114912455614601)) (node (lf 1941733) (lf 6493992581253686394892) (lf 1941733) (lf 1941733))) (node (node (lf 117108525670547) (lf 3457387) (lf 117108525670547) (lf 117108525670547)) (node (lf 101716973740181) (lf 131954281152576) (lf 101716973740181) (lf 101716973740181)) (node (lf 12396716465226540220488) (lf 698140415009931276) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 132507057823917) (lf 7969741118750436147220) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 8117414155484147122316) (lf 85769960579100) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8120639529) (lf 1134993975837786142) (lf 8120639529) (lf 8120639529)) (node (lf 122609976533143) (lf 1107976778201088038) (lf 122609976533143) (lf 122609976533143)) (node (lf 139104664330421) (lf 7969786163542802956324) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 1409392645) (lf 3244301) (lf 9003074071839315427408) (lf 1409392645)) (node (lf 1400875) (lf 116556286296131) (lf 1400875) (lf 1400875)) (node (lf 15369609417) (lf 8265060173910305767468) (lf 15369609417) (lf 15369609417)) (node (lf 6510338079) (lf 7674593206973476683784) (lf 6510338079) (lf 6510338079))) (node (node (lf 112710479093899) (lf 3227975) (lf 112710479093899) (lf 112710479093899)) (node (lf 11745452175) (lf 109962706092076) (lf 11745452175) (lf 11745452175)) (node (lf 5302231115) (lf 1135012667536113728) (lf 5302231115) (lf 5302231115)) (node (lf 2023655) (lf 8707691942095406694412) (lf 2023655) (lf 2023655))) (node (node (lf 47832446984211) (lf 3416479) (lf 47832446984211) (lf 47832446984211)) (node (lf 9002857884217955877012) (lf 138552156323916) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16309199059) (lf 738675560569667598) (lf 16309199059) (lf 16309199059)) (node (lf 1974447) (lf 8707836061681529323540) (lf 1974447) (lf 1974447))) (node (node (lf 15101075615) (lf 94562496643112) (lf 15101075615) (lf 15101075615)) (node (lf 1564861) (lf 864777997927317534) (lf 1564861) (lf 1564861)) (node (lf 66526426882121) (lf 972886381565771846) (lf 66526426882121) (lf 66526426882121)) (node (lf 16577781943) (lf 8560226089090658467876) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 2617319431) (lf 3440927) (lf 2617319431) (lf 2617319431)) (node (lf 59926403915789) (lf 10469310492) (lf 59926403915789) (lf 59926403915789)) (node (lf 56630687948871) (lf 7896107279136445759534) (lf 56630687948871) (lf 56630687948871)) (node (lf 123709890961617) (lf 9002839845076273135624) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 9961593097067773902854) (lf 3293521) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 11216124835161333678124) (lf 117659421818926) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 130305886871693) (lf 116556286296142) (lf 130305886871693) (lf 130305886871693)) (node (lf 108807751488355205353373736) (lf 7305586271203111387150) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 1543675913) (lf 12886237248) (lf 1543675913) (lf 1543675913)) (node (lf 105015777091751) (lf 131956428636256) (lf 105015777091751) (lf 105015777091751)) (node (lf 16443449557) (lf 1044920335634071572) (lf 16443449557) (lf 16443449557)) (node (lf 16175177937) (lf 7969741119849947774998) (lf 16175177937) (lf 16175177937))) (node (node (lf 88253503491431971867082756) (lf 918829986596020270) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4094074909) (lf 900814488306286632) (lf 4094074909) (lf 4094074909)) (node (lf 123159866687700) (lf 1099005862830047336) (lf 123159866687700) (lf 123159866687700)) (node (lf 8121032793) (lf 9002803832771928522790) (lf 8121032793) (lf 8121032793)))) (node (node (node (lf 13355901063) (lf 3391789) (lf 13355901063) (lf 13355901063)) (node (lf 130304007577741) (lf 94568603549726) (lf 130304007577741) (lf 130304007577741)) (node (lf 48933703852103) (lf 7822320306140008218676) (lf 48933703852103) (lf 48933703852103)) (node (lf 1892515) (lf 9076861008551869251592) (lf 1892515) (lf 1892515))) (node (node (lf 12013707411) (lf 3539291) (lf 12013707411) (lf 12013707411)) (node (lf 7717969971) (lf 105565330604086) (lf 7717969971) (lf 7717969971)) (node (lf 12322785372643846045710) (lf 698136016694919176) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 15772246187) (lf 8560081961807954444302) (lf 15772246187) (lf 15772246187))) (node (node (lf 221195) (lf 983107) (lf 221195) (lf 221195)) (node (lf 1515577) (lf 7379508363183486566428) (lf 1515577) (lf 1515577)) (node (lf 103367511432038939215151126) (lf 936838887815544859) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16309182643) (lf 8560262110191096102934) (lf 16309182643) (lf 16309182643))) (node (node (lf 88859811120685952419553314) (lf 100063611740214) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1564735) (lf 1080969471201902632) (lf 1564735) (lf 1564735)) (node (lf 1810587) (lf 9076428662987640897544) (lf 1810587) (lf 1810587)) (node (lf 139104060407996) (lf 7305739412282139934768) (lf 139104060407996) (lf 139104060407996))))) (node (node (node (node (lf 1204357) (lf 3449251) (lf 7969930297422576746566) (lf 1204357)) (node (lf 57728185999399) (lf 1080976068271767619) (lf 57728185999399) (lf 57728185999399)) (node (lf 106115691389105) (lf 6641611587432091074604) (lf 106115691389105) (lf 106115691389105)) (node (lf 15101305037) (lf 8707538817509052563464) (lf 15101305037) (lf 15101305037))) (node (node (lf 13624270987) (lf 3359035) (lf 13624270987) (lf 13624270987)) (node (lf 11142112670088899674126) (lf 13690830888) (lf 11142112670088899674126) (lf 11142112670088899674126)) (node (lf 14564335817) (lf 7822338327135587500096) (lf 14564335817) (lf 14564335817)) (node (lf 1876133) (lf 8560027917512914272268) (lf 1876133) (lf 1876133))) (node (node (lf 810733704834072708) (lf 3195253) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 103916265447589) (lf 13422411848) (lf 103916265447589) (lf 103916265447589)) (node (lf 132505178579145) (lf 828747552983023628) (lf 132505178579145) (lf 132505178579145)) (node (lf 139104127590605) (lf 7674674278363839266836) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10551960965571011592206) (lf 864777994370547742) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 105565532897460) (lf 9297933719155262193694) (lf 105565532897460) (lf 105565532897460)) (node (lf 8191327264458147414166) (lf 972874286937866288) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1135041812513849524) (lf 9076590807967389319204) (lf 1135041812513849524) (lf 1135041812513849524)))) (node (node (node (lf 10000343173) (lf 3277079) (lf 9076861052532334362712) (lf 10000343173)) (node (lf 11611234443) (lf 117655797940291) (lf 11611234443) (lf 11611234443)) (node (lf 15369576581) (lf 9298239971626505338924) (lf 15369576581) (lf 15369576581)) (node (lf 15101321431) (lf 9002758780282980319240) (lf 15101321431) (lf 15101321431))) (node (node (lf 112711552835717) (lf 3375437) (lf 112711552835717) (lf 112711552835717)) (node (lf 7010555477762724118670) (lf 117659287601196) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 128656552321162) (lf 954873080219074632) (lf 128656552321162) (lf 128656552321162)) (node (lf 16577781927) (lf 7969930265536739541004) (lf 16577781927) (lf 16577781927))) (node (node (lf 118208171532435) (lf 3244417) (lf 118208171532435) (lf 118208171532435)) (node (lf 65424767508519) (lf 16107044942) (lf 65424767508519) (lf 65424767508519)) (node (lf 1089988771796639890) (lf 891797947900542990) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 1974385) (lf 9003056024455457079316) (lf 1974385) (lf 1974385))) (node (node (lf 123158188507292) (lf 783720896249823267) (lf 123158188507292) (lf 123158188507292)) (node (lf 1564851) (lf 918821193455861790) (lf 1564851) (lf 1564851)) (node (lf 6510288981) (lf 1098987171132375110) (lf 6510288981) (lf 6510288981)) (node (lf 66528440393833) (lf 8560262117887677497380) (lf 66528440393833) (lf 66528440393833)))) (node (node (node (lf 4764852231) (lf 3178789) (lf 4764852231) (lf 4764852231)) (node (lf 90673421238057828838834188) (lf 100066027552796) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 98531217785703672605851654) (lf 8855355985369596788782) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1013431976714764496) (lf 8560181037701221892104) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 96217938911367) (lf 3539285) (lf 96217938911367) (lf 96217938911367)) (node (lf 132503030849709) (lf 138550143057966) (lf 132503030849709) (lf 132503030849709)) (node (lf 130306155323533) (lf 138546787582030) (lf 130306155323533) (lf 130306155323533)) (node (lf 1080992019110461640) (lf 6789140487533087719438) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 5972877321) (lf 13690830883) (lf 5972877321) (lf 5972877321)) (node (lf 135802102669479) (lf 138554572243056) (lf 135802102669479) (lf 135802102669479)) (node (lf 14832803989) (lf 792718756635082774) (lf 14832803989) (lf 14832803989)) (node (lf 16174948529) (lf 7305703369191469744150) (lf 16174948529) (lf 16174948529))) (node (node (lf 88255274414894044026257412) (lf 95665565229102) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8389107741) (lf 819750793317302312) (lf 8389107741) (lf 8389107741)) (node (lf 778333) (lf 1108015261108060268) (lf 778333) (lf 778333)) (node (lf 113643491687329514818043960) (lf 8560118003799113007142) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 2751537157) (lf 3408175) (lf 2751537157) (lf 2751537157)) (node (lf 6936768500368374268044) (lf 105563719991326) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 48933166964745) (lf 98964100202548) (lf 48933166964745) (lf 48933166964745)) (node (lf 1876069) (lf 6789041407241773760524) (lf 1876069) (lf 1876069))) (node (node (lf 7748434236364146507923) (lf 3473761) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12282388627) (lf 116560447045686) (lf 12282388627) (lf 12282388627)) (node (lf 1712209) (lf 747682759421771784) (lf 1712209) (lf 1712209)) (node (lf 68727060930605) (lf 7969885230639977381902) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1269899) (lf 85766403588124) (lf 1269899) (lf 1269899)) (node (lf 4362543159) (lf 7822320292945868685340) (lf 4362543159) (lf 4362543159)) (node (lf 119311441748167) (lf 1044925283906158628) (lf 119311441748167) (lf 119311441748167)) (node (lf 68727597867109) (lf 6494001601647080685604) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 100617059360903) (lf 963875879145463872) (lf 100617059360903) (lf 100617059360903)) (node (lf 4228309039) (lf 954873077803057192) (lf 4228309039) (lf 4228309039)) (node (lf 1728715) (lf 6789041405042750504968) (lf 1728715) (lf 1728715)) (node (lf 8389599329) (lf 7969885249331675054128) (lf 8389599329) (lf 8389599329))))) (node (node (node (node (lf 1335431) (lf 3383707) (lf 8707836089169320017990) (lf 1335431)) (node (lf 57727649128485) (lf 117653516173347) (lf 57727649128485) (lf 57727649128485)) (node (lf 12953559225) (lf 7822230229749414133804) (lf 12953559225) (lf 12953559225)) (node (lf 16980353237) (lf 7305649318299359805448) (lf 16980353237) (lf 16980353237))) (node (node (lf 24740957888523) (lf 3506491) (lf 24740957888523) (lf 24740957888523)) (node (lf 97318524510351) (lf 15033172008) (lf 97318524510351) (lf 97318524510351)) (node (lf 14564270217) (lf 1080969471202017344) (lf 14564270217) (lf 14564270217)) (node (lf 7047274535) (lf 7305658327697637818380) (lf 7047274535) (lf 7047274535))) (node (node (lf 954862087519248516) (lf 3309943) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 134702591025301) (lf 13422755912) (lf 134702591025301) (lf 134702591025301)) (node (lf 131955422757064) (lf 972854493581082636) (lf 131955422757064) (lf 131955422757064)) (node (lf 9298240007368016167116) (lf 7674737328758622568468) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 10671546511) (lf 86866653634590) (lf 10671546511) (lf 10671546511)) (node (lf 516157) (lf 810734802398773278) (lf 516157) (lf 516157)) (node (lf 9076798001593970114710) (lf 1107982275759226928) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66528440148023) (lf 8560118002699601379364) (lf 66528440148023) (lf 66528440148023)))) (node (node (node (lf 11074117765) (lf 3375389) (lf 11074117765) (lf 11074117765)) (node (lf 8633859947400709554314) (lf 1135030259721961539) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 125358554317000) (lf 7379517380278345973806) (lf 125358554317000) (lf 125358554317000)) (node (lf 14967038111) (lf 7969786148149640167432) (lf 14967038111) (lf 14967038111))) (node (node (lf 918828891447050372) (lf 3490125) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 62125695688749) (lf 138550008840236) (lf 62125695688749) (lf 62125695688749)) (node (lf 12249052440094493458444) (lf 1135019264605536332) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 66528037642281) (lf 8707908114877520871436) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 118209782210711) (lf 10940039198) (lf 118209782210711) (lf 118209782210711)) (node (lf 65424633159703) (lf 123159530176596) (lf 65424633159703) (lf 65424633159703)) (node (lf 12544200349672429731860) (lf 1062934733740933134) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 7584194641) (lf 6789140491931134230550) (lf 7584194641) (lf 7584194641))) (node (node (lf 303139) (lf 900814494413422636) (lf 303139) (lf 303139)) (node (lf 1466523) (lf 954849990474891294) (lf 1466523) (lf 1466523)) (node (lf 8120967257) (lf 1062963871671484496) (lf 8120967257) (lf 8120967257)) (node (lf 8121147449) (lf 8707908128071660404772) (lf 8121147449) (lf 8121147449)))) (node (node (node (lf 9597689991) (lf 3309861) (lf 9597689991) (lf 9597689991)) (node (lf 95119232770189) (lf 10469621788) (lf 95119232770189) (lf 95119232770189)) (node (lf 127007083520135) (lf 8855392014166615818286) (lf 127007083520135) (lf 127007083520135)) (node (lf 843843) (lf 8707800026287440527368) (lf 843843) (lf 843843))) (node (node (lf 95668115988618) (lf 3490135) (lf 95668115988618) (lf 95668115988618)) (node (lf 1080969475564880044) (lf 112162266251316) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 8707854109071898132620) (lf 1080981566367072342) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1925227) (lf 8560027918612425900046) (lf 1925227) (lf 1925227))) (node (node (lf 5973155861) (lf 639043) (lf 5973155861) (lf 5973155861)) (node (lf 135801968418967) (lf 810733698323644444) (lf 135801968418967) (lf 135801968418967)) (node (lf 48934106587207) (lf 1044920335768289302) (lf 48934106587207) (lf 48934106587207)) (node (lf 1085497268139327664) (lf 8560117995003019984918) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 810742502000967812) (lf 1080962874132160564) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 16980123837) (lf 864790088797028392) (lf 16980123837) (lf 16980123837)) (node (lf 778323) (lf 5534653800828964536328) (lf 778323) (lf 778323)) (node (lf 8389566573) (lf 8707800042780114944038) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 109960357789828) (lf 3211569) (lf 109960357789828) (lf 109960357789828)) (node (lf 8707709974640019669132) (lf 116558836432926) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 57729796874249) (lf 864791189248278582) (lf 57729796874249) (lf 57729796874249)) (node (lf 7852630117) (lf 9002650696090946486284) (lf 7852630117) (lf 7852630117))) (node (node (lf 46731190509587) (lf 3195235) (lf 46731190509587) (lf 46731190509587)) (node (lf 64324987412517) (lf 12214796342) (lf 64324987412517) (lf 64324987412517)) (node (lf 62127843434569) (lf 936833943771676680) (lf 62127843434569) (lf 62127843434569)) (node (lf 139104396091627) (lf 7674521155976508391444) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10478164998020038606868) (lf 900809546141335580) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 8120639543) (lf 1134992876326469660) (lf 8120639543) (lf 8120639543)) (node (lf 122610110881943) (lf 828753601303609382) (lf 122610110881943) (lf 122610110881943)) (node (lf 68727329169461) (lf 7969741127546529169444) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1035927981531652258) (lf 105564055994432) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 12953575599) (lf 1080976068271767592) (lf 12953575599) (lf 12953575599)) (node (lf 1810525) (lf 5534689829625983565832) (lf 1810525) (lf 1810525)) (node (lf 8389402689) (lf 8560226095687728234544) (lf 8389402689) (lf 8389402689)))))) (node (node (node (node (node (lf 155653) (lf 1729450434685173856) (lf 8560181064089500958776) (lf 155653)) (node (lf 31338833174565) (lf 109962102161480) (lf 31338833174565) (lf 31338833174565)) (node (lf 1564855) (lf 116556286296104) (lf 1564855) (lf 1564855)) (node (lf 6241820749) (lf 8559955857719852957704) (lf 6241820749) (lf 6241820749))) (node (node (lf 1138699) (lf 3522869) (lf 1138699) (lf 1138699)) (node (lf 34637904994343) (lf 138549069316126) (lf 34637904994343) (lf 34637904994343)) (node (lf 13490512009) (lf 9298023804341949300790) (lf 13490512009) (lf 13490512009)) (node (lf 1908965) (lf 6493929530858903093260) (lf 1908965) (lf 1908965))) (node (node (lf 5704687637) (lf 3260777) (lf 5704687637) (lf 5704687637)) (node (lf 93091568025198314593337364) (lf 116561118134336) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 62128917192777) (lf 1107970729612066824) (lf 62128917192777) (lf 62128917192777)) (node (lf 130307900154029) (lf 7305649324896429572116) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 14832345237) (lf 963856087936163868) (lf 14832345237) (lf 14832345237)) (node (lf 8120639541) (lf 918821190502776862) (lf 8120639541) (lf 8120639541)) (node (lf 118211661586583) (lf 1044926383417786406) (lf 118211661586583) (lf 118211661586583)) (node (lf 134706483601589) (lf 6789194542823244169252) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 872488965) (lf 3326217) (lf 8560262142076933308496) (lf 872488965)) (node (lf 57728186064937) (lf 963886874261880899) (lf 57728186064937) (lf 57728186064937)) (node (lf 614467) (lf 900814488709169196) (lf 614467) (lf 614467)) (node (lf 1826911) (lf 9002749773083725561864) (lf 1826911) (lf 1826911))) (node (node (lf 9887797112474035109892) (lf 3547567) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 12819243183) (lf 98967589650476) (lf 12819243183) (lf 12819243183)) (node (lf 128107668906121) (lf 9298167925027583557696) (lf 128107668906121) (lf 128107668906121)) (node (lf 16577798375) (lf 7969786150348663422988) (lf 16577798375) (lf 16577798375))) (node (node (lf 5838921751) (lf 3187075) (lf 5838921751) (lf 5838921751)) (node (lf 9002857885867424759972) (lf 123158993305676) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5839167571) (lf 698140415144149006) (lf 5839167571) (lf 5839167571)) (node (lf 16175161519) (lf 8707800032884510294036) (lf 16175161519) (lf 16175161519))) (node (node (lf 8191210140077751713934) (lf 86869472206878) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1007679) (lf 7527136360068471586846) (lf 1007679) (lf 1007679)) (node (lf 5973401685) (lf 1062950677531951160) (lf 5973401685) (lf 5973401685)) (node (lf 16577880279) (lf 8707755005684329529380) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 1105927) (lf 3522845) (lf 1105927) (lf 1105927)) (node (lf 59926672416805) (lf 138549404860536) (lf 59926672416805) (lf 59926672416805)) (node (lf 1630279) (lf 8855301942174068244526) (lf 1630279) (lf 1630279)) (node (lf 6510288977) (lf 7969822176946659196936) (lf 6510288977) (lf 6510288977))) (node (node (lf 43433863536651) (lf 3539279) (lf 43433863536651) (lf 43433863536651)) (node (lf 62126769446957) (lf 112161863598126) (lf 62126769446957) (lf 62126769446957)) (node (lf 114912724082829) (lf 1080976068808933452) (lf 114912724082829) (lf 114912724082829)) (node (lf 108807456308923179341512744) (lf 6124994650483552600078) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 963870385950048390) (lf 11678277678) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 93696104730989123407757334) (lf 131955757547606) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16443416787) (lf 891797948303196180) (lf 16443416787) (lf 16443416787)) (node (lf 62129454063665) (lf 8707601875600417259542) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1466531) (lf 1080958479508570156) (lf 1466531) (lf 1466531)) (node (lf 4362575917) (lf 783720896249823272) (lf 4362575917) (lf 4362575917)) (node (lf 123709622509769) (lf 1098997066737025112) (lf 123709622509769) (lf 123709622509769)) (node (lf 8121131065) (lf 7674638259462424887334) (lf 8121131065) (lf 8121131065)))) (node (node (node (lf 11208351879) (lf 3309863) (lf 11208351879) (lf 11208351879)) (node (lf 130304007577765) (lf 10469965852) (lf 130304007577765) (lf 130304007577765)) (node (lf 1035945575462789254) (lf 819754096281436212) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1876131) (lf 9003056017858387312648) (lf 1876131) (lf 1876131))) (node (node (lf 3422724115) (lf 3440987) (lf 3422724115) (lf 3422724115)) (node (lf 3691421747) (lf 131953475846196) (lf 3691421747) (lf 3691421747)) (node (lf 52232104501263) (lf 96767426125872) (lf 52232104501263) (lf 52232104501263)) (node (lf 15906726059) (lf 6789149494732342476814) (lf 15906726059) (lf 15906726059))) (node (node (lf 1269787) (lf 16107462768) (lf 1269787) (lf 1269787)) (node (lf 9076626847213796245654) (lf 7527055294175667142684) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 65426780905495) (lf 792723704772952100) (lf 65426780905495) (lf 65426780905495)) (node (lf 16443662515) (lf 8560226081394077073430) (lf 16443662515) (lf 16443662515))) (node (node (lf 1368103) (lf 954863182198366262) (lf 1368103) (lf 1368103)) (node (lf 16980091053) (lf 100063611633704) (lf 16980091053) (lf 16980091053)) (node (lf 1827037) (lf 7969624018563054534664) (lf 1827037) (lf 1827037)) (node (lf 139104597410012) (lf 9003056034351061729318) (lf 139104597410012) (lf 139104597410012))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3219847) (lf 8560262128882793775160) (lf 77978150488493595035746308)) (node (lf 26940786663433) (lf 954875276826345539) (lf 26940786663433) (lf 26940786663433)) (node (lf 1581121) (lf 131949449314344) (lf 1581121) (lf 1581121)) (node (lf 6241755165) (lf 7674521149379438624776) (lf 6241755165) (lf 6241755165))) (node (node (lf 11476770955) (lf 3473719) (lf 11476770955) (lf 11476770955)) (node (lf 91276186993368266130636814) (lf 12214255656) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 128107668906183) (lf 1080963974181027894) (lf 128107668906183) (lf 128107668906183)) (node (lf 15906676901) (lf 7305649320498383061004) (lf 15906676901) (lf 15906676901))) (node (node (lf 99516339626117) (lf 3506539) (lf 99516339626117) (lf 99516339626117)) (node (lf 134702591025331) (lf 12885884992) (lf 134702591025331) (lf 134702591025331)) (node (lf 12396716473473078771784) (lf 738675560435449868) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 139104396091597) (lf 9002758786880050085908) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1302559) (lf 1134992876326379548) (lf 1302559) (lf 1302559)) (node (lf 106115288719541) (lf 7084324430306089467934) (lf 106115288719541) (lf 106115288719541)) (node (lf 135804653068439) (lf 828759098861748272) (lf 135804653068439) (lf 135804653068439)) (node (lf 134705544077493) (lf 8560081973902582349860) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 2483134469) (lf 3162383) (lf 9076861048134287851600) (lf 2483134469)) (node (lf 3154485291) (lf 1135023662652096579) (lf 3154485291) (lf 3154485291)) (node (lf 13758963845) (lf 963864884029276204) (lf 13758963845) (lf 13758963845)) (node (lf 6376054863) (lf 7969741112153366380552) (lf 6376054863) (lf 6376054863))) (node (node (lf 112711552835723) (lf 3260743) (lf 112711552835723) (lf 112711552835723)) (node (lf 12819226791) (lf 112161729380396) (lf 12819226791) (lf 12819226791)) (node (lf 7181295691) (lf 963880277192065096) (lf 7181295691) (lf 7181295691)) (node (lf 1892551) (lf 7969885229540465754124) (lf 1892551) (lf 1892551))) (node (node (lf 47832447049751) (lf 3506557) (lf 47832447049751) (lf 47832447049751)) (node (lf 9002857885867424645268) (lf 14227767374) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16309215443) (lf 738668412469018638) (lf 16309215443) (lf 16309215443)) (node (lf 1925295) (lf 9002983966861419020308) (lf 1925295) (lf 1925295))) (node (node (lf 15101075613) (lf 100059182333987) (lf 15101075613) (lf 15101075613)) (node (lf 1548467) (lf 9298023791147809767454) (lf 1548467) (lf 1548467)) (node (lf 5973401673) (lf 972886379418288198) (lf 5973401673) (lf 5973401673)) (node (lf 16577650871) (lf 8707800041680603316260) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 4764803079) (lf 3473695) (lf 4764803079) (lf 4764803079)) (node (lf 90671650296583557193433100) (lf 94568469331996) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 47834057990151) (lf 8855337970971087274030) (lf 47834057990151) (lf 47834057990151)) (node (lf 15101305049) (lf 9076626821371245559816) (lf 15101305049) (lf 15101305049))) (node (node (lf 9961593105863866925062) (lf 3375445) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 11216124835161333678120) (lf 123156980039726) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 14832771277) (lf 1008923970718318670) (lf 14832771277) (lf 14832771277)) (node (lf 132506789388489) (lf 7969669057857863204878) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 3825393685) (lf 12885450816) (lf 3825393685) (lf 3825393685)) (node (lf 105015777091735) (lf 15033368672) (lf 105015777091735) (lf 105015777091735)) (node (lf 14564368533) (lf 1062934734143586324) (lf 14564368533) (lf 14564368533)) (node (lf 16175177905) (lf 8560036930209727168534) (lf 16175177905) (lf 16175177905))) (node (node (lf 88255274414894044227608610) (lf 963865983540813870) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 8389107765) (lf 918828887084204072) (lf 8389107765) (lf 8389107765)) (node (lf 119311374647496) (lf 1108013062084804712) (lf 119311374647496) (lf 119311374647496)) (node (lf 8121032761) (lf 7305739406784581795878) (lf 8121032761) (lf 8121032761)))) (node (node (node (lf 13356032135) (lf 3457325) (lf 13356032135) (lf 13356032135)) (node (lf 103915460010125) (lf 95668115193886) (lf 103915460010125) (lf 103915460010125)) (node (lf 57729796874311) (lf 9298059832039456702516) (lf 57729796874311) (lf 57729796874311)) (node (lf 1990891) (lf 5534662810227242549260) (lf 1990891) (lf 1990891))) (node (node (lf 12013723795) (lf 3318163) (lf 12013723795) (lf 12013723795)) (node (lf 12282405043) (lf 109963377180726) (lf 12282405043) (lf 12282405043)) (node (lf 12322848423588720623630) (lf 698139315229851656) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 1941613) (lf 7969822180245194080270) (lf 1941613) (lf 1941613))) (node (node (lf 1286299) (lf 16912769148) (lf 1286299) (lf 1286299)) (node (lf 35737953558581) (lf 819740902141902876) (lf 35737953558581) (lf 35737953558581)) (node (lf 103367511405016791359471638) (lf 936838892849070116) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1108019665060905138) (lf 8707836062781040951318) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 88859811084653856798556166) (lf 918839882200670272) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4362592311) (lf 105561169854504) (lf 4362592311) (lf 4362592311)) (node (lf 1827027) (lf 6051171642093026263048) (lf 1827027) (lf 1827027)) (node (lf 1139544861982818492) (lf 7674674293757002055728) (lf 1139544861982818492) (lf 1139544861982818492))))) (node (node (node (node (lf 1335429) (lf 3482023) (lf 8560226107782356140102) (lf 1335429)) (node (lf 57727112241161) (lf 112158239719491) (lf 57727112241161) (lf 57727112241161)) (node (lf 12953575609) (lf 8855220876281263800364) (lf 12953575609) (lf 12953575609)) (node (lf 16980386013) (lf 6125057697579801018376) (lf 16980386013) (lf 16980386013))) (node (node (lf 13624500363) (lf 3391803) (lf 13624500363) (lf 13624500363)) (node (lf 11142112670088899641358) (lf 639016) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 15638077641) (lf 8855355995265201438784) (lf 15638077641) (lf 15638077641)) (node (lf 1892455) (lf 8707601870102859120652) (lf 1892455) (lf 1892455))) (node (node (lf 954848892909928580) (lf 3277173) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 103916265447573) (lf 116561655005256) (lf 103916265447573) (lf 103916265447573)) (node (lf 132506252353741) (lf 891797947766325260) (lf 132506252353741) (lf 132506252353741)) (node (lf 139104127590573) (lf 7969822183543728963604) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10551960982613777399830) (lf 900809546275553310) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12416630964) (lf 7084333437505344225310) (lf 12416630964) (lf 12416630964)) (node (lf 9076798002144061571222) (lf 1044931880975925296) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1103514964915290292) (lf 7305739405685070168100) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 11074084997) (lf 3375385) (lf 9003074085033454960744) (lf 11074084997)) (node (lf 15772000427) (lf 1135024762163740739) (lf 15772000427) (lf 15772000427)) (node (lf 15369674957) (lf 1135001672419835948) (lf 15369674957) (lf 15369674957)) (node (lf 1843423) (lf 6789194527430081380360) (lf 1843423) (lf 1843423))) (node (node (lf 112711552966797) (lf 3391821) (lf 112711552966797) (lf 112711552966797)) (node (lf 1450033) (lf 123156845821996) (lf 1450033) (lf 1450033)) (node (lf 1679437) (lf 9298113886230101524552) (lf 1679437) (lf 1679437)) (node (lf 15503777959) (lf 8560262104693537964044) (lf 15503777959) (lf 15503777959))) (node (node (lf 118209782145171) (lf 3342721) (lf 118209782145171) (lf 118209782145171)) (node (lf 65424767508503) (lf 983118) (lf 65424767508503) (lf 65424767508503)) (node (lf 1744981) (lf 936833944174329870) (lf 1744981) (lf 1744981)) (node (lf 7584194665) (lf 9076861015148939018260) (lf 7584194665) (lf 7584194665))) (node (node (lf 123158188507292) (lf 783720904101576748) (lf 123158188507292) (lf 123158188507292)) (node (lf 1564843) (lf 9298077834343338311710) (lf 1564843) (lf 1564843)) (node (lf 5973385289) (lf 1107994370387132486) (lf 5973385289) (lf 5973385289)) (node (lf 66528440393817) (lf 8707836070477622345764) (lf 66528440393817) (lf 66528440393817)))) (node (node (node (lf 2617434119) (lf 3195173) (lf 2617434119) (lf 2617434119)) (node (lf 97318390292645) (lf 105563585773596) (lf 97318390292645) (lf 97318390292645)) (node (lf 98531217821732469624815622) (lf 918829989548884014) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 843877) (lf 8707754990291166740488) (lf 843877) (lf 843877))) (node (node (lf 783713206178758790) (lf 3359063) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 132504104607919) (lf 100067638165556) (lf 132504104607919) (lf 132504104607919)) (node (lf 15906611405) (lf 963886876543598676) (lf 15906611405) (lf 15906611405)) (node (lf 128108541542600) (lf 7305649321597894688782) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 5973155863) (lf 13690830915) (lf 5973155863) (lf 5973155863)) (node (lf 135802102669463) (lf 16912449656) (lf 135802102669463) (lf 135802102669463)) (node (lf 16443416725) (lf 828747553654112278) (lf 16443416725) (lf 16443416725)) (node (lf 132507057856689) (lf 7305739397988488773654) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 99517413499013) (lf 864790088998453300) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953559221) (lf 900815587817930792) (lf 12953559221) (lf 12953559221)) (node (lf 761939) (lf 1108015258960576620) (lf 761939) (lf 761939)) (node (lf 1024123) (lf 8707691956389057855526) (lf 1024123) (lf 1024123)))) (node (node (node (lf 4899282953) (lf 3457327) (lf 4899282953) (lf 4899282953)) (node (lf 8707709976289488486564) (lf 109961766567966) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 57729259986953) (lf 1135006070466002996) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315726437) (lf 7305550241306580729868) (lf 7315726437) (lf 7315726437))) (node (node (lf 1220629) (lf 3490145) (lf 1220629) (lf 1220629)) (node (lf 16308953267) (lf 117659958689846) (lf 16308953267) (lf 16308953267)) (node (lf 44535523156041) (lf 792718755695558664) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129722466349) (lf 8560262105793049591822) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1286173) (lf 810733699330375708) (lf 1286173) (lf 1286173)) (node (lf 66524816023607) (lf 900805695434719260) (lf 66524816023607) (lf 66524816023607)) (node (lf 135804250415315) (lf 1062939682415673380) (lf 135804250415315) (lf 135804250415315)) (node (lf 68727597867093) (lf 6789149506826970382372) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 127005875364007) (lf 1008911876090257472) (lf 127005875364007) (lf 127005875364007)) (node (lf 4228309023) (lf 963880277192015912) (lf 4228309023) (lf 4228309023)) (node (lf 1728667) (lf 8559928836122088685576) (lf 1728667) (lf 1728667)) (node (lf 8389599297) (lf 8560181059691454447664) (lf 8389599297) (lf 8389599297))))) (node (node (node (node (lf 1204363) (lf 3178761) (lf 9002983994349209714758) (lf 1204363)) (node (lf 31338833158153) (lf 117653516173379) (lf 31338833158153) (lf 31338833158153)) (node (lf 12953559217) (lf 9297969755648862617644) (lf 12953559217) (lf 12953559217)) (node (lf 14832803997) (lf 7674584199774221926408) (lf 14832803997) (lf 14832803997))) (node (node (lf 42333143932939) (lf 3350935) (lf 42333143932939) (lf 42333143932939)) (node (lf 11879702699) (lf 16107044904) (lf 11879702699) (lf 11879702699)) (node (lf 15638012041) (lf 105561169969216) (lf 15638012041) (lf 15638012041)) (node (lf 7986798663) (lf 7969741114352389636108) (lf 7986798663) (lf 7986798663))) (node (node (lf 1237015) (lf 3342711) (lf 1237015) (lf 1237015)) (node (lf 103915996881045) (lf 138551887888456) (lf 103915996881045) (lf 103915996881045)) (node (lf 131956429430988) (lf 1044920335097200652) (lf 131956429430988) (lf 131956429430988)) (node (lf 9298240007368016167084) (lf 7969885233938512265236) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 12819095703) (lf 954849988058832926) (lf 12819095703) (lf 12819095703)) (node (lf 499763) (lf 7084369466302363254814) (lf 499763) (lf 499763)) (node (lf 1777753) (lf 891813891691561016) (lf 1777753) (lf 1777753)) (node (lf 65428660084791) (lf 8707691955289546227748) (lf 65428660084791) (lf 65428660084791)))) (node (node (node (lf 1155205) (lf 3391773) (lf 1155205) (lf 1155205)) (node (lf 1417261) (lf 131952335061104) (lf 1417261) (lf 1417261)) (node (lf 116561924391044) (lf 7527091332868290822190) (lf 116561924391044) (lf 116561924391044)) (node (lf 1826975) (lf 8560081958509419560968) (lf 1826975) (lf 1826975))) (node (node (lf 918828892453707914) (lf 3539277) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 35737416622121) (lf 98967723868206) (lf 35737416622121) (lf 35737416622121)) (node (lf 12249124497688531386380) (lf 8855392030659290234956) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 62129453998121) (lf 9003074034455920082956) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 118209782145159) (lf 10603749406) (lf 118209782145159) (lf 118209782145159)) (node (lf 93694038668630720082395158) (lf 131955623329876) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 102762974726248130400632852) (lf 1098963530759962638) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7584194609) (lf 7305649325995941199894) (lf 7584194609) (lf 7584194609))) (node (node (lf 319523) (lf 918828892922937388) (lf 319523) (lf 319523)) (node (lf 1400987) (lf 8265105202209998159902) (lf 1400987) (lf 1400987)) (node (lf 8120901705) (lf 1098992668690514000) (lf 8120901705) (lf 8120901705)) (node (lf 66528440295513) (lf 9003056033251550101540) (lf 66528440295513) (lf 66528440295513)))) (node (node (node (lf 10134560903) (lf 3162407) (lf 10134560903) (lf 10134560903)) (node (lf 130303739125925) (lf 116558702215196) (lf 130303739125925) (lf 130303739125925)) (node (lf 127008023044231) (lf 954858786567913518) (lf 127008023044231) (lf 127008023044231)) (node (lf 106994141370981130044981282) (lf 8560262102494514708488) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 95668115988614) (lf 3539287) (lf 95668115988614) (lf 95668115988614)) (node (lf 1080969475564880044) (lf 12080234548) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 44535523139655) (lf 1080987063925211232) (lf 44535523139655) (lf 44535523139655)) (node (lf 7315742795) (lf 8707601871202370748430) (lf 7315742795) (lf 7315742795))) (node (node (lf 5973155849) (lf 14227767363) (lf 5973155849) (lf 5973155849)) (node (lf 135801968320663) (lf 954848888546983964) (lf 135801968320663) (lf 135801968320663)) (node (lf 65426915254343) (lf 1062934734277804054) (lf 65426915254343) (lf 65426915254343)) (node (lf 1990771) (lf 8707691947592964833302) (lf 1990771) (lf 1990771))) (node (node (lf 1026919682631049378) (lf 98966986227764) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 12685058221) (lf 954862082686615592) (lf 12685058221) (lf 12685058221)) (node (lf 778315) (lf 6124949611188743929864) (lf 778315) (lf 778315)) (node (lf 8389566557) (lf 8560262118987189125158) (lf 8389566557) (lf 8389566557)))) (node (node (node (lf 109960357789828) (lf 3244337) (lf 109960357789828) (lf 109960357789828)) (node (lf 8707709976289488437388) (lf 117658348077086) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 57730333745161) (lf 7822284278442500816950) (lf 57730333745161) (lf 57730333745161)) (node (lf 7315693605) (lf 6789068428839538032652) (lf 7315693605) (lf 7315693605))) (node (node (lf 1946329093) (lf 3309923) (lf 1946329093) (lf 1946329093)) (node (lf 31339638464533) (lf 138550679928886) (lf 31339638464533) (lf 31339638464533)) (node (lf 62128917192783) (lf 972862740790706184) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507057873101) (lf 7969669061156398088212) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 10478164998020038606860) (lf 918820090991370268) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4362543157) (lf 954848890963263516) (lf 4362543157) (lf 4362543157)) (node (lf 135804250415303) (lf 828753599156125734) (lf 135804250415303) (lf 135804250415303)) (node (lf 112434676557187077582389300) (lf 8560036937906308562980) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1035923583015338118) (lf 105561169879104) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12953575583) (lf 112158239719464) (lf 12953575583) (lf 12953575583)) (node (lf 6510321749) (lf 6789068426640514777096) (lf 6510321749) (lf 6510321749)) (node (lf 8121098337) (lf 8560262124484747264048) (lf 8121098337) (lf 8121098337)))))) (node (node (node (node (node (lf 286725) (lf 1729450434685173824) (lf 9076689898154307928120) (lf 286725)) (node (lf 22542605918217) (lf 1080973869248479299) (lf 22542605918217) (lf 22542605918217)) (node (lf 12819226783) (lf 1135023662652096552) (lf 12819226783) (lf 12819226783)) (node (lf 8389369941) (lf 8707529810309797806088) (lf 8389369941) (lf 8389369941))) (node (node (lf 1006739467) (lf 3359031) (lf 1006739467) (lf 1006739467)) (node (lf 26941189316623) (lf 11543085096) (lf 26941189316623) (lf 26941189316623)) (node (lf 119311039013063) (lf 900819989085880374) (lf 119311039013063) (lf 119311039013063)) (node (lf 15638241445) (lf 7969669056758351577100) (lf 15638241445) (lf 15638241445))) (node (node (lf 46732801187861) (lf 3309929) (lf 46732801187861) (lf 46732801187861)) (node (lf 93091568025198314593222676) (lf 117660629778496) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 101553901350691461298487368) (lf 698136016963354636) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 139104396091621) (lf 7674584206371291693076) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 12684861581) (lf 1008892084880957468) (lf 12684861581) (lf 12684861581)) (node (lf 4362543145) (lf 1080950779504033822) (lf 4362543145) (lf 4362543145)) (node (lf 135804116164759) (lf 1062940781927301158) (lf 135804116164759) (lf 135804116164759)) (node (lf 139104664461525) (lf 7305703376888051138596) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 1409359877) (lf 3391755) (lf 8707836094666878156880) (lf 1409359877)) (node (lf 57727649128457) (lf 1008922871206674499) (lf 57727649128457) (lf 57727649128457)) (node (lf 680003) (lf 8855337969871575646252) (lf 680003) (lf 680003)) (node (lf 6510338135) (lf 6494001586253917896712) (lf 6510338135) (lf 6510338135))) (node (node (lf 9887797121270128132100) (lf 3162439) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 11879702671) (lf 100067101294636) (lf 11879702671) (lf 11879702671)) (node (lf 8560262142083443769480) (lf 1080969471739166784) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15638257863) (lf 8560081960708442816524) (lf 15638257863) (lf 15638257863))) (node (node (lf 30238650327059) (lf 3219847) (lf 30238650327059) (lf 30238650327059)) (node (lf 9002857885867424759956) (lf 131955086458956) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 7718232147) (lf 675618017685717006) (lf 7718232147) (lf 7718232147)) (node (lf 1974503) (lf 9002947938064399990804) (lf 1974503) (lf 1974503))) (node (node (lf 12953313437) (lf 1134993975838007326) (lf 12953313437) (lf 12953313437)) (node (lf 417835) (lf 864777995108745246) (lf 417835) (lf 417835)) (node (lf 66526963769431) (lf 1107986673805738040) (lf 66526963769431) (lf 66526963769431)) (node (lf 16577880247) (lf 9076689887159191650340) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 1006706695) (lf 3359007) (lf 1006706695) (lf 1006706695)) (node (lf 59926672416781) (lf 138546787582019) (lf 59926672416781) (lf 59926672416781)) (node (lf 47834058006599) (lf 864786794020339758) (lf 47834058006599) (lf 47834058006599)) (node (lf 12986944728738600517712) (lf 8560117987306438590472) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 43433863667727) (lf 3178833) (lf 43433863667727) (lf 43433863667727)) (node (lf 62126769446953) (lf 11677581358) (lf 62126769446953) (lf 62126769446953)) (node (lf 15906480331) (lf 1135019264605880396) (lf 15906480331) (lf 15906480331)) (node (lf 108807751456828358694338600) (lf 6493929531958414721038) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 963870386419851398) (lf 11677491246) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 101717107957927) (lf 14362280022) (lf 101717107957927) (lf 101717107957927)) (node (lf 14295916693) (lf 936833944576983060) (lf 14295916693) (lf 14295916693)) (node (lf 7583965233) (lf 6494001593950499291158) (lf 7583965233) (lf 7583965233))) (node (node (lf 1351717) (lf 94566053601324) (lf 1351717) (lf 1351717)) (node (lf 4362575901) (lf 810742494416699432) (lf 4362575901) (lf 4362575901)) (node (lf 123709622493385) (lf 1108004265991782488) (lf 123709622493385) (lf 123709622493385)) (node (lf 66528306077785) (lf 7969786164642314584102) (lf 66528306077785) (lf 66528306077785)))) (node (node (node (lf 13355835527) (lf 3326247) (lf 13355835527) (lf 13355835527)) (node (lf 103915728511117) (lf 138548935098396) (lf 103915728511117) (lf 103915728511117)) (node (lf 126458200121478) (lf 864790092555223092) (lf 126458200121478) (lf 126458200121478)) (node (lf 1925351) (lf 9076842994153359736840) (lf 1925351) (lf 1925351))) (node (node (lf 5570207763) (lf 3473755) (lf 5570207763) (lf 5570207763)) (node (lf 3557187603) (lf 12080578612) (lf 3557187603) (lf 3557187603)) (node (lf 12322848423588720623686) (lf 129752774959212) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 1925323) (lf 8560036925811680657422) (lf 1925323) (lf 1925323))) (node (node (lf 237595) (lf 16107044931) (lf 237595) (lf 237595)) (node (lf 9076653869361651826838) (lf 8855220867485170778140) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 103367511432038939215151174) (lf 828752501791981604) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577880275) (lf 8707800033984021921814) (lf 16577880275) (lf 16577880275))) (node (node (lf 30239724216359) (lf 963870381587324982) (lf 30239724216359) (lf 30239724216359)) (node (lf 16980091037) (lf 1135007169977434152) (lf 16980091037) (lf 16980091037)) (node (lf 1810643) (lf 8559919828922833928200) (lf 1810643) (lf 1810643)) (node (lf 139104597409980) (lf 9076843010646034153510) (lf 139104597409980) (lf 139104597409980))))) (node (node (node (node (lf 1106053) (lf 3293443) (lf 8707908139066776682552) (lf 1106053)) (node (lf 57727649128487) (lf 963882476215304259) (lf 57727649128487) (lf 57727649128487)) (node (lf 4362543153) (lf 1135039055815114792) (lf 4362543153) (lf 4362543153)) (node (lf 8389369885) (lf 7969669054559328321544) (lf 8389369885) (lf 8389369885))) (node (node (lf 13624254603) (lf 3506487) (lf 13624254603) (lf 13624254603)) (node (lf 11142112670088899674150) (lf 12885426216) (lf 11142112670088899674150) (lf 11142112670088899674150)) (node (lf 119310502125705) (lf 1135007169977974838) (lf 119310502125705) (lf 119310502125705)) (node (lf 2007269) (lf 7674584201973245181964) (lf 2007269) (lf 2007269))) (node (node (lf 117108525670533) (lf 3285391) (lf 117108525670533) (lf 117108525670533)) (node (lf 134702322573477) (lf 138551351017536) (lf 134702322573477) (lf 134702322573477)) (node (lf 12396716473473078755400) (lf 747682759690207244) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 139104396091565) (lf 9002803822876323872788) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 34636696838159) (lf 783713201077731358) (lf 34636696838159) (lf 34636696838159)) (node (lf 105565532897460) (lf 7895981169550786134046) (lf 105565532897460) (lf 105565532897460)) (node (lf 135804116066455) (lf 891809493645049904) (lf 135804116066455) (lf 135804116066455)) (node (lf 1135041812513980628) (lf 8707655926492527198244) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 2483200005) (lf 3211535) (lf 8707908156658962727000) (lf 2483200005)) (node (lf 3154468875) (lf 1008923970718318659) (lf 3154468875) (lf 3154468875)) (node (lf 15369674953) (lf 954857687056285740) (lf 15369674953) (lf 15369674953)) (node (lf 6376054815) (lf 8560036922513145774088) (lf 6376054815) (lf 6376054815))) (node (node (lf 95118293049477) (lf 3293511) (lf 95118293049477) (lf 95118293049477)) (node (lf 11745419407) (lf 11543363628) (lf 11745419407) (lf 11745419407)) (node (lf 15772262603) (lf 1080973869248528456) (lf 15772262603) (lf 15772262603)) (node (lf 1892519) (lf 8560181039900245147660) (lf 1892519) (lf 1892519))) (node (node (lf 84023517546408279781031942) (lf 3539325) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1499191) (lf 14362001486) (lf 1499191) (lf 1499191)) (node (lf 14430134419) (lf 747682759824424974) (lf 14430134419) (lf 14430134419)) (node (lf 1892527) (lf 9076770943156391444500) (lf 1892527) (lf 1892527))) (node (node (lf 12886196380) (lf 131952334995496) (lf 12886196380) (lf 12886196380)) (node (lf 1548459) (lf 900806794946347038) (lf 1548459) (lf 1548459)) (node (lf 8120901719) (lf 1044943975603830854) (lf 8120901719) (lf 8120901719)) (node (lf 1112522164304265398) (lf 9002947946860493013028) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 1543626759) (lf 3490079) (lf 1543626759) (lf 1543626759)) (node (lf 90673421238059478307651620) (lf 95667980976156) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 98531217821735768226848834) (lf 9298059828740921819182) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 15101305041) (lf 7674737322161552801800) (lf 15101305041) (lf 15101305041))) (node (node (lf 9961593105864873598982) (lf 3391829) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 11216124835161333661736) (lf 131953073193006) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 15906513101) (lf 117655797940302) (lf 15906513101) (lf 15906513101)) (node (lf 1080992019110461640) (lf 6125057700878335901710) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 5972877333) (lf 13423108168) (lf 5972877333) (lf 5972877333)) (node (lf 135802505339063) (lf 138553498501216) (lf 135802505339063) (lf 135802505339063)) (node (lf 134704738771093) (lf 738675561106538518) (lf 134704738771093) (lf 134704738771093)) (node (lf 16175145169) (lf 9002758787979561713686) (lf 16175145169) (lf 16175145169))) (node (node (lf 88255274378863047984037892) (lf 1008901980485607470) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4094009373) (lf 94563234840616) (lf 4094009373) (lf 4094009373)) (node (lf 123159866687688) (lf 1099008061853302892) (lf 123159866687688) (lf 123159866687688)) (node (lf 8120901689) (lf 7674674288259443916838) (lf 8120901689) (lf 8120901689)))) (node (node (node (lf 7305658333200028598407) (lf 3506477) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 130304812884133) (lf 98966650126366) (lf 130304812884133) (lf 130304812884133)) (node (lf 44535120453641) (lf 8855355988668131672116) (lf 44535120453641) (lf 44535120453641)) (node (lf 1925283) (lf 6051171644292049518604) (lf 1925283) (lf 1925283))) (node (node (lf 14161207443) (lf 3375457) (lf 14161207443) (lf 14161207443)) (node (lf 12148170899) (lf 112162400469046) (lf 12148170899) (lf 12148170899)) (node (lf 12322848423588720590862) (lf 698140414741495816) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 68726792478797) (lf 8560117990604973473806) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 1302683) (lf 16912449603) (lf 1302683) (lf 1302683)) (node (lf 3825655861) (lf 7527136358968959959068) (lf 3825655861) (lf 3825655861)) (node (lf 103367511432038939215052822) (lf 936838890701586468) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2007157) (lf 8707908120375079010326) (lf 2007157) (lf 2007157))) (node (node (lf 88859811120682653817520134) (lf 105558351306816) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4362592303) (lf 1135012667535654952) (lf 4362592303) (lf 4362592303)) (node (lf 1827019) (lf 6124958618387998687240) (lf 1827019) (lf 1827019)) (node (lf 16510599358) (lf 8560118009296671146032) (lf 16510599358) (lf 16510599358))))) (node (node (node (node (lf 1138823) (lf 3514795) (lf 8707800060372300988486) (lf 1138823)) (node (lf 31339370061861) (lf 1135019264605519939) (lf 31339370061861) (lf 31339370061861)) (node (lf 12953575601) (lf 783720901215895596) (lf 12953575601) (lf 12953575601)) (node (lf 15101304989) (lf 6493992579054663139336) (lf 15101304989) (lf 15101304989))) (node (node (lf 7453250302387237781643) (lf 3440955) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11142112669538808283150) (lf 14227767336) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 14027399305) (lf 918839885153534016) (lf 14027399305) (lf 14027399305)) (node (lf 7986815079) (lf 9002749775282748817420) (lf 7986815079) (lf 7986815079))) (node (node (lf 954862087519248530) (lf 3252619) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 101716973625493) (lf 123158724870216) (lf 101716973625493) (lf 101716973625493)) (node (lf 132506252353737) (lf 936833944040112140) (lf 132506252353737) (lf 132506252353737)) (node (lf 130307497500845) (lf 8707691946493453205524) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10551960982613777399822) (lf 900806791725080606) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12886417590) (lf 783713204634501150) (lf 12886417590) (lf 12886417590)) (node (lf 9076770979996205891734) (lf 1062946279485440048) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1135041811574325428) (lf 7674674287159932289060) (lf 1135041811574325428) (lf 1135041811574325428)))) (node (node (node (lf 1122437) (lf 3408153) (lf 9076861061328427384936) (lf 1122437)) (node (lf 11745452171) (lf 1080987063388209219) (lf 11745452171) (lf 11745452171)) (node (lf 14295867525) (lf 7527082325669036064814) (lf 14295867525) (lf 14295867525)) (node (lf 15101321375) (lf 7305703361494888349704) (lf 15101321375) (lf 15101321375))) (node (node (lf 774704907278172292) (lf 3440973) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 26941189365801) (lf 131952938975276) (lf 26941189365801) (lf 26941189365801)) (node (lf 59928820162573) (lf 963880279473832008) (lf 59928820162573) (lf 59928820162573)) (node (lf 1908841) (lf 8707836057283482812428) (lf 1908841) (lf 1908841))) (node (node (lf 100615985488007) (lf 109962102112323) (lf 100615985488007) (lf 100615985488007)) (node (lf 30239992635415) (lf 16912449614) (lf 30239992635415) (lf 30239992635415)) (node (lf 64327403610133) (lf 972862741193359374) (lf 64327403610133) (lf 64327403610133)) (node (lf 62129722695761) (lf 6125057705276382412822) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 15033958558) (lf 810742501865848876) (lf 15033958558) (lf 15033958558)) (node (lf 1564827) (lf 963857187447881758) (lf 1564827) (lf 1564827)) (node (lf 8120901717) (lf 972891879123910736) (lf 8120901717) (lf 8120901717)) (node (lf 8121147497) (lf 9002983975657512042532) (lf 8121147497) (lf 8121147497)))) (node (node (node (lf 4764917767) (lf 3227941) (lf 4764917767) (lf 4764917767)) (node (lf 97318390292621) (lf 109961632350236) (lf 97318390292621) (lf 97318390292621)) (node (lf 127008023060679) (lf 9298077843139431333934) (lf 127008023060679) (lf 127008023060679)) (node (lf 942181) (lf 7969930263337716285448) (lf 942181) (lf 942181))) (node (node (lf 86871016292486) (lf 3408215) (lf 86871016292486) (lf 86871016292486)) (node (lf 132504104607917) (lf 105565196386356) (lf 132504104607917) (lf 132504104607917)) (node (lf 14832738445) (lf 1080980466855444564) (lf 14832738445) (lf 14832738445)) (node (lf 131957033582792) (lf 7674584203072756809742) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 3825377289) (lf 639011) (lf 3825377289) (lf 3825377289)) (node (lf 100617327796375) (lf 711654505716105244) (lf 100617327796375) (lf 100617327796375)) (node (lf 9003002018649834406036) (lf 891797948437413910) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507057660081) (lf 7674674279463350894614) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 125906229502117) (lf 918833285130903604) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953559213) (lf 954858784151683112) (lf 12953559213) (lf 12953559213)) (node (lf 761931) (lf 1108019659154571380) (lf 761931) (lf 761931)) (node (lf 1007723) (lf 8560181054193896308774) (lf 1007723) (lf 1007723)))) (node (node (node (lf 9740205152082650513412) (lf 3506479) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 8707655931444491223180) (lf 112160789856286) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 57730333810761) (lf 1080962874669400116) (lf 57730333810761) (lf 57730333810761)) (node (lf 7852597349) (lf 7969633027961332547596) (lf 7852597349) (lf 7852597349))) (node (node (lf 1946329107) (lf 3514795) (lf 1946329107) (lf 1946329107)) (node (lf 8929043885775664726162) (lf 123157516910646) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 53331750412365) (lf 828747552714588168) (lf 53331750412365) (lf 53331750412365)) (node (lf 68726792429645) (lf 9076861011850404134926) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 10478020865789331144716) (lf 819740898585133084) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 3825655849) (lf 9298077833243826683932) (lf 3825655849) (lf 3825655849)) (node (lf 119311441748119) (lf 1107975678689460260) (lf 119311441748119) (lf 119311441748119)) (node (lf 68727597867061) (lf 7305658340891777351716) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 127005338427527) (lf 1080969474624847936) (lf 127005338427527) (lf 127005338427527)) (node (lf 4228243487) (lf 1008916274136809512) (lf 4228243487) (lf 4228243487)) (node (lf 1663131) (lf 8707502788712033533960) (lf 1663131) (lf 1663131)) (node (lf 8389533793) (lf 8707755012281399296048) (lf 8389533793) (lf 8389533793))))) (node (node (node (node (lf 1335435) (lf 3211529) (lf 8707908146763358076998) (lf 1335435)) (node (lf 57728185999397) (lf 131948912164931) (lf 57728185999397) (lf 57728185999397)) (node (lf 12953526449) (lf 819749698234925100) (lf 12953526449) (lf 12953526449)) (node (lf 16980353229) (lf 7969732104954111623176) (lf 16980353229) (lf 16980353229))) (node (node (lf 24740957888517) (lf 3375425) (lf 24740957888517) (lf 24740957888517)) (node (lf 105015240155303) (lf 983080) (lf 105015240155303) (lf 105015240155303)) (node (lf 128107668971721) (lf 954868682172563520) (lf 128107668971721) (lf 128107668971721)) (node (lf 7986798631) (lf 8560036924712169029644) (lf 7986798631) (lf 7986798631))) (node (node (lf 2080563219) (lf 3424633) (lf 2080563219) (lf 2080563219)) (node (lf 134702859460757) (lf 13690847308) (lf 134702859460757) (lf 134702859460757)) (node (lf 131956429430984) (lf 1062934733606715404) (lf 131956429430984) (lf 131956429430984)) (node (lf 8855504637150434525356) (lf 8560181044298291658772) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 14966579351) (lf 963857187447791646) (lf 14966579351) (lf 14966579351)) (node (lf 499755) (lf 8264961087021922041886) (lf 499755) (lf 499755)) (node (lf 53332287348821) (lf 936849882931986459) (lf 53332287348821) (lf 53332287348821)) (node (lf 13798705064518622167126) (lf 7674737337554715590692) (lf 13798705064518622167126) (lf 13798705064518622167126)))) (node (node (node (lf 11074183301) (lf 3440925) (lf 11074183301) (lf 11074183301)) (node (lf 26941055131685) (lf 131949449314371) (lf 26941055131685) (lf 26941055131685)) (node (lf 125358017413252) (lf 8264961095818015064110) (lf 125358017413252) (lf 125358017413252)) (node (lf 1843297) (lf 9002803816279254106120) (lf 1843297) (lf 1843297))) (node (node (lf 7527046286980775231620) (lf 3359055) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 62126769446959) (lf 100067235512366) (lf 62126769446959) (lf 62126769446959)) (node (lf 100344827939109294114947084) (lf 954875279242330188) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 66527500509225) (lf 9076861010750892507148) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 819742003734659206) (lf 1335336) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 93696104730989123407855654) (lf 14228062292) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12544308438262509879316) (lf 1107970730014720014) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 62129722499121) (lf 7674584207470803320854) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1351843) (lf 94568939372588) (lf 1351843) (lf 1351843)) (node (lf 855787295240175770) (lf 1080950780041494558) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 103972048137830297584173128) (lf 1107999867945271376) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 66528440295481) (lf 9076843009546522525732) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 11208302727) (lf 3211559) (lf 11208302727) (lf 11208302727)) (node (lf 130303739125901) (lf 117658213859356) (lf 130303739125901) (lf 130303739125901)) (node (lf 126458200129735) (lf 1080959576134516782) (lf 126458200129735) (lf 126458200129735)) (node (lf 1892581) (lf 8707836055084459556872) (lf 1892581) (lf 1892581))) (node (node (lf 783713206178758790) (lf 3277145) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 131954281685166) (lf 116560312827956) (lf 131954281685166) (lf 131954281685166)) (node (lf 52232238784583) (lf 9298240000213807661152) (lf 52232238784583) (lf 52232238784583)) (node (lf 13355992207901063725098) (lf 9002749776382260445198) (lf 13355992207901063725098) (lf 13355992207901063725098))) (node (node (lf 1261056277933637652) (lf 14362001475) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 7010591510958326464662) (lf 6641602571436743295004) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 48934106488855) (lf 1098963531296833558) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986913395) (lf 9002839852772854530070) (lf 7986913395) (lf 7986913395))) (node (node (lf 1026915284114751620) (lf 98964100112436) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12685058205) (lf 98964099989544) (lf 12685058205) (lf 12685058205)) (node (lf 1007711) (lf 6493884492663606050824) (lf 1007711) (lf 1007711)) (node (lf 8389566525) (lf 8707836071577133973542) (lf 8389566525) (lf 8389566525)))) (node (node (node (lf 109960357789828) (lf 3309873) (lf 109960357789828) (lf 109960357789828)) (node (lf 1433647) (lf 123155906297886) (lf 1433647) (lf 1433647)) (node (lf 14027399367) (lf 7896071254737473241142) (lf 14027399367) (lf 14027399367)) (node (lf 7852564517) (lf 7969660049559096819724) (lf 7852564517) (lf 7852564517))) (node (node (lf 3557007381) (lf 3178857) (lf 3557007381) (lf 3557007381)) (node (lf 64325255864357) (lf 109964048269376) (lf 64325255864357) (lf 64325255864357)) (node (lf 53331750395977) (lf 1044920334828765192) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507057873069) (lf 8707538824106122330132) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 85837127663780156267462668) (lf 89620667285532) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 66524816023605) (lf 1080949680529866780) (lf 66524816023605) (lf 66524816023605)) (node (lf 119311441649815) (lf 891803996086911014) (lf 119311441649815) (lf 119311441649815)) (node (lf 112434528969722038816768052) (lf 8707610890496253411364) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1035927981061849222) (lf 1135012670153392192) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1581247) (lf 117653516173352) (lf 1581247) (lf 1581247)) (node (lf 6510321741) (lf 7305577260705321746440) (lf 6510321741) (lf 6510321741)) (node (lf 8121098305) (lf 8707836077074692112432) (lf 8121098305) (lf 8121098305)))))))
set_option maxRecDepth 524288 in
private def p32619 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3e5c1aa86a1037a013421181590b5e3c1c22a9077115e066c4768ed710ca469e14381eca34b108c0de86a103de115419785590f5d468e13f80dea3431a840de8423104a208c44e88ed1162219422a81ed0ab209fc8ce87aea33f3e7c35081bd1f5201347d89193115e229c476892510ca20740f78077065e0cec0ac802322ae3cfc783818101d241dc8688145033e151c2c8519d8cda1cc28cdc5512333054c79f519782ba3e5a8cac181007243428c9c4230d3a157422a5191854642c28c7c2a303f946363e586c6a31722bc47689070f961b028add15b10cd4626007868f230f152c220518582b23c1a8c1c1812303003c00c917f8a9a04528bed16f22f71f047d7517984ce095c1df5177a2ca0d542c091758d561f0489d8faea2e7049422a517182a23cfa8b7c00f0032153c8b6c31b023145ae20f8396a2d31aac3d7516791da21928b2c7b71f6115ee13f873305bd02ee13584d9017515de33a86c6801315ec2bb85f8800f23b4483400180d23de40358f9f0d42018c76b80030002001c0048287229207b40c68867113a22c422a85590aba050c1aa8fb08b1b009c78380e922ae008c6b68181022a151c2a984290172023c2fc858d22a5458e336878e8b333b5c0cd81428b2f165c2f68598a0ff01b483f51618ec21a3c338515f8d1e152c86f515d867644f28adc89d12121b0a8acc41f035d455e01480251d1d455634e856508a9454e0cf9120a2a323b441143678d620184232436586ca0ecc1b3514f8d061b528a6c04f010e003217ec1bb05f944f60de913ca297246c32b879ea29306f414381ed0192451e4309145922e20c28a1c57f08c94506009800f027d44fe0078140a27b1a6c02a81eea2771d843d74833921e20ca196c4a501010ca619683ad065141a60369068a27315f422f5137892a44d634286cea26717940a3c4050fdd050e0a38019028544c60df803b03b544be1c5838718cd1e5e07481128f271e5c331879290db2444436512d8d321b1a895c22d052544a62a385f8a24f022c05b47918ec21e42892c34f22470d241df512181d2050288fc7cd1de9447644e8908839f06ec016824b039d446e0748118a2331b843905117a0ba0efc3b482f6a22b1d843ca511383824446359820091172484445510f84ea09f411980b8a21b022c05c510b82e605b405c452b8a561db2884c08b01ad441e1858112a20b070c1198020a1d301348745103866607ba880c6a108a7108c2294915810a036242cc859121e245287fc2ed077d43f61d883bd04e543ee0208114a1f307043578670a1ef037440e50f581de15dc29950e588de4392879c6af00be07f2878c287158d43be8778ae90eea2b7a877c7770ef22d0242ac07710aa249c40f487d922e21f2876c0dd11fd232e47688ca90f3249443c50e5a1ba439403b50eba1b2231a874c42308a6439e03b88a721cb249440e50e384620aca870c4e11625234649088d0a1bf126c01b8440a1bb108c0de885d114e07bc3cd8454a1b71264367491f8d461b42409c813123d113e211844ea1b3249445350d78376073a86ac05d00f51d8e3b185f885fb0bf433c802f03a1434e3c587e8a1a303a408a40c1895617fc25d40bd817a004406050cf8c721eb43f750cd82d20fd40908194a19705a41fb80c7032d43263c387810ce1431e1ff86350fde1aac1ed861509831fac37090be897b12f42eb84c0a18b15ac861d0651095430630f87eaa17f1fa43f587610d1219c208bc1170026046a041c1bf006a1a4418c81e08103020c0078080a17b010421e480d801a203440550bb8dce12ca85cc06b217120e64908838a173163c83950b78d0a10ea85ac679039d15460e0835103fd15162a285510bf142ce31f81b4a163070435481fca15f1e8c32b86c6a15b066c0a0801d01ad42ae0db8617035d42a617a83bea14f186426d50a585da0d82851c0412143155408c509f81d2051284ec1bf0086008284dc5290bf142662419088a12f1a2c26a8442a12b16142fc509388fe118a848c693008610fa847c92710a942360cd80daa1170be41c94489891242263538462a10f15fc2438464853f03ac1df409782e6025a14cc29f05320efa842c90f11bd052600e8148a0eb0fec2104847a0ea211a841c4e921032054426507f8d6a118a83ec6b303fd41ee0e08200a0f303b409f507781d204fa83ac93111dd41ce3588466a0e31ad4233506f83821ad4100482b922e20aa45fc931117d22163b0878e90332064442506d922e24ca835c61507c21faa834c6b503fd235649888d4a0cf20f44784815902a230a435c92b10d5236e47b88daa0cb204c46c506391b623dc44750619106248441f505f82de05cc06b46d99026222c1a046d78dae197c36c492d902e24b282ec1c3038a0efa82dc23104f1416625885f8a0af228441ec92b107922064958880929f253c01050558a4a15aa829c2ed20a308c41ee83bea09f059c307817aa09b2c4c0638a749037206c46a856a98770fbc1f68c3aa0970b941a050498d1e1102823c85301bb249442e40db81b6005c06e48a39032228a43ac91110e921c64988870a08b03a401050438a52155a494c92b1251410644f903f9262211a427c8f7109d2ee61ee8274908718a43158bb8902f205c421503d95720284594503b82d218ac1f88194997332e466284f719a132e627e85031971) (ReplayFast.packedGroup 6 0x19ee7cb8045001e19ec0348f7902ae3c1c3508211037a158c03b919b10463ec4476858110ca153448a90d10b960cbc0d48142a3df053c79f44918d4e124423151ed838241a28e6c7a3239a219a8f3c03700fd45360aa8fa8866f0cdc70e8fab093a0202418c14f23cd20be455891710620322405c6a100b206f42118087050e4534408880f10162274476892711622194417845503e204b4064491b915e23b448d87b10f4547ae3308730a3d31a9436851e79e0e47960198078a3c71b443928670a3c300c403c487983da0b3443c885ca3bf00c403d51dd893a470a0a4c14901a9476e19881eea38f13642215191807a464219ac6590cae19542b29155066a22bc8e387a2a3b316041aa8142a3af0a6c1df51d586aa0e5a8e9c31506160efa8e8c611033e194a881c1bd22050d261a4834f22f1473e34286d0a39706040d751438d4e450a8dac64d0a9217428a1c48d2285035e0cd80d6a1630a8485851b38cd600828d5c4230676455448a9167a2ce22ba8cfc681007a120c8c8c4d9087d135e26b84c90bf11e76342879ca2d7160c2fc467ba2e23e5a19cc181007202e219bcfab066e47148cf8fb1067246447bc820d1f1208447cb804b0caa3e7c33d8755239608347c482111f2e19ec3aa879f89321b5a33dcfb1009619cc32b86551f5a19ec7d7879f0cd246ac7d491930aba22bc476891b23660cbc8b551b39f521ee43d151ab8932152c3ca90b70f1e0f84860479f8daa12647d487b90f3d467e19c91911ef208347c486730d4a1d443685191867219cc35486d523223e5c2a88f3f093246ea8cdc04b066607bc42e8925103a46cc03b50dd898e17e2659c04d23252dd63b283be86731a8c19c867323550ce684c8fad0cf63ebc33986551ada3e7c026919b0cd21aa43528f791f62467c2b184990a960ce403b8441216e1e3c3ca8f07103a00f430f83e1124a062c86e8b75020232ca8cdc04d1f5a19ec7d786590caa46d47d491a5104a227445891931f621d848cd51a580ee05740a981590046455c7cb8f3f1e0e060418d8796a337196432a88251046227447688b110ca11548d285590abe466c7bc51b5809a158c24c854b00ee209444e88b108aa15642e643379f5646d419b479fa326157445788ed12361e7a8e6c89d123946be35191aea3973ea48c988af11da21948b581bd065e07c413f841f05bd23ee49388fb0cb947260a58f3ea38f23b448d51b5a13246d28e2c6a70906470e34286d4a323088c8c851b98082446a8dacf9f236a3e5c35191b8a383155418d8794a37346e47bc820d1f121a848df8fa922d60134197815302b23cfc7838355083e3ec41cc91930aba0c6c4578faf11da1ed43af891b0f45022e04580d8a37f1a148dec4990da946e635485511e7e46e48ddc1531f5146e60a58f07236f15343428338a36b08441118f79232346447c443379f56426419b51b18d021b42881c69f220546a6370871e8f3b120c367458d86a607fa19bc3371f5646c42c68f788db71b84398458d9f3e1a0436d802322ae158c7d4919f09b210fc0a9858d1e7d1b6e35081bd009a108c03b881f104a208c493889d11da23ec458886508aa24540f6827f23523ec43ce865d0db61d243518730a3531a840de81ed04fe46a28d9c563126946c67d586a9066e46be34091ab8e921b428d4c6a5234a19b48d0c7490e61466e3d7835d1e7d0cde7d59099066d35ae41e8848926b05747d44827837a1a7c19d81ee866f3eb47d58f9f084601348cd856300ee2094411889d11da22c44328827065e24547bc83371f2e0d4c1a88fb122aa3cfa19bcfab066e45c219cc04106710cde026856300ee208c4768865104e0cbc48a8f79066e35ac8d74915837a1a840f74827866e01342b18077104623b44328825113a22c440f89271016108c4138f3f22aa3ec48d08f79037a1a848d581ef08aa07b47c4812b04fe0a1c00689151dad209e8d48f97104e24d47bc91ad8d521542413c82311da21946b585811ef2050c0de86a1235607b47c48287235902264138088a35346a48d7c7bb1f6146a63528581081f1ebc3b087c51f5d0cde026856300ee209444e88b108460cdc7bc91a91f621a748aa84551e7e156435485511f2e055c783912123223e242a685cb0356103c58651a9866e3de46b58f3f23420d4c0a88f96a3431aa46b7c1c103fd35ae35481c106ba07fa19bc04d0ac601dc41188ed10ca209444e88b1084606f435083371f6245540f78f3f065e24d22b1c023004e158a49ac6a10846209444e88b108aa15640a188c3881618f43f743378d4206f402691a91e7e1b74411833711da0cbc43281ee8dbb01dc0a580230ac73c1c2a686850673126422043378d4a1a840de84231ade35ac40f8825104646848d58927113a23b43998f8911f6244c458893510ca440422a91a503de07b42b1875d0ec20cdc19c8287050219747d786dd09da230c3ed89110efa201c44c83c3075146a635081bd009a108c2c091a906aa050c0a280e101d23c1c013807721d2207c411892711da202c432800d03da03148d6c19b1dad46a635081bd009a3e5c8d4832f03de2174492881d00ee055c01191571e0e06042a690d0a3533e5c2c08157028a03a4783519b9f522a7c3e78f9723523de4354919aa3533ea47cf919f23321f3c7cb8355235245ac7c451ab8d4a1d448d051a98f9e)) (q (ReplayFast.packedGroup 6 0x23b44928907103a465c8d28faea32f19dc3e3912c97e7000470e800708fa089c5f992272402054c79f806b23a23de434d919710ce227448481591e0e03a484f83551f621ef4851c6c70cee3ebc18d90a2a3a307049105197a42a2fe25fbd1971c392fce0008e1d000e167435b8f9f094e489c000822708fa2fd42ae8fb10abe3cfc1aa859d028616a42d28bf723a22fca914c55f08a9489e70e9197000d4896197833b23da3de25fcc6ad08cd001e0038fa91c3a00041138bf90afa3ec49098a9e97f338745fc8469000e3ea49028f0702963cfc911c06b08c14856000806d00ce3de490f8ed697f338747d4800717f23c1c0ab8f970002089c0a58f3f09024852900c04b244607047bc48d98bc6236449088e497f3001c7d48e1d0002089c900857d1f62484c2408bf8a4271edc00052019f5248047cb80071c3a000411392131e7e01ac074814506aa3ec424085cd17f2153c3d98faea42701248388f790d5a0004113922500ee000434d882311da219490b9212a44b455c8c1848108c5488e02580491ef23cfc910c35120d1487e34d8934a43b023c2fc521b8f9a000290bc06708cd001e0038fa8a42724d476b52078e861b22003ce1d1f3e013400084750d32108c11380071ef248047cb92070ab2115445788a711da24944328907103a2454197839524263cfc2c08fb124323ebc18d9211a4223c1a909c00108ea052c783831b1f5e483e33b87c12259481e9008f97000e3de47cf80011c3a11d434c8227240e3cfc9098f07004e485c7d8920f0e861edc36452198cee1ecc896520f809a000423a920ea42f01340008699044e47648ea819b081a3b5c143874310f14856000917717f1484e9038f3f24023e5c0038f791f3e3874026800108ea1a6411380e90a9a01042e590d102320c6c7d7867724263ec43d9912d11fe249442e8915126a0cbc76b80630289484e0d491d8a40f48047cb80071ef23e7c70e804d000211d434c822723563ec40a58f0723823ebc33b87430f821b1460588ff024a249442e913ca2f745ec8e0c7610d1e4702900ce1d0002089c004c7cd153d001e0e080091f2e001c79f858d80d20d44100c6af03fd001e0008f9f0d32108c70e8475009a001c2ac8455114e249440e88af11da241c0048f970382089c0a58f072402170c020807722ae460c0c0811b06363ebc33b912d0f663ec40c3c6b30b19001e0048f971f3e387400381871e7d001e0048f971f3e3874026800108ea089c0a58f070a9a0104003400983823e7c70e804d000211d434c8423044e08042ac8455114e24940a88157103a3cfc78380690012170c8dad195105b455c03b42019c3a054479f806902ae3c1c2a6804121a244840d485ca830f01341a88069038235b40a28143003a004c07480ed031a3c1c909881d033a066c4928ed7105a1abc100827f055203241df808708363a3c1c9818720a202da12fc25f077d0026074804d1ada46d400492070046455c0478020a42701340008475044e48460138076a41f089c906c907241723b44118076a0e301b4838400780021a6421182b50b961934324874324163ec48aa87b7115e001c364520b80021adc6b686b306a61ebc89d86630ece3ebc22185f90f82131c7d6875b0fca48263ed8ce2a40300047cf84750d32108c11392050ab2115445788ed120e482401191570a9a42f422084d90ce648047d6520980023e7c34c842308ea156422a88a7124a20741138076a40f000434c842308ea089c902855921ce1152902c54d0b994476412911d0d89480e88e8824a4031ce4362516b8b1245aa43fc823059223b443f514380d6450a8ffc06b0b1e11928fec555088147ee0368462a3f31d4436951f7881a06ba8fac46901013eae492882c80033eac3518fab000211a48e151f381be09fc16451c9a3923c1a43cc1bd10f1473e2a585cca34f066c0a0491b8022035a449c93111260ea236ecf3f0ac73e5c19bc1511c3900067d583370002019c76b80611c3a01ac79f806d1ef201142b1467b883e0b822b1d1bb091a158c7c487510dad158e24686a7041a1b7441188ed10ca24d434f91391f610d3e353879c80030cdc0228fab1f3e108c33d800100ba017c79f8f790d42158c1968fa90abe115445788ed10ca06f420f8397065e0d3a2b1c05f1ef2016c76b8f89050e011402e8f3f0d4206f4211832d1f52157c22a88af11da21940f8833b1f621a948ee429b853a0efa000cfab1c3a0cdc33d891b1ef23e7c350829b00023e2435191a68003018c76b8045041a24d442e8925103a01dc2b180011f51469e3a891ce926b06f410691a68537387479f81531f5219ec0a58f070ac6246c0378f9f1ef21a840de8423008a47c41068f89083e0e641cb830b065e0a6c22a88af11da21941a7c1f104fe24d214dc67b083e0e5c1cc8f9f1ada15947d8834f053547c603b86a108462094411889d11da22c44328455024a24528a6c1bd065e0d241c681f104fe0b6214dc93501a60a6c0d783df077d24d63a882de923738740348f3f237601a479f867b0d523e7c022801b02963c1c8b78935229a3ebc211832f06a63ec434e91550ebe246a8a6cd6d072a0e5c0fd830b062a0fec15483be926b1aa42ac85651f620d4c3d781fb0cc61cac368467b8cf63e5c02e8f3f065a453233dcf971f3e387433d8934a337060408a84290171) (ReplayFast.packedGroup 6 0xefa7d6c03700f13a3e10792069c3b016c03c801101b12fde87686c497eb00dc24d90d491bf017446f459990ba229c0f781ed08aa0cbc14385590b3124ce1a891ee9213001c46fc145002601e2416c6ab0dc219c2403d0ed0d8d16360e0835d20f9067602e90ac823720344544007800238740ce82291f2e001c02692011f3d001e70e8001033a08a47cb80071f1235b410a8f79023601b435a81ff0832474479f814b1e0e0c541cc411b800238740ce82151ef207041148f970b1a387479f91bb000238740ce82151ef220b40328ed7001e006479f88071e0e3e7c23a8699084608a47cb80071f1235b48b78faf0cee01cc20f88df1f6245543d988a9115e249c4768829120e15343608119022a046c399830b02ea060414c82db1d1e08f404380a291bf0d4c1cb48cf83820d4c35981fa905b3cfc70e91bb000238740ce82151ef235b40038f8904523e5c4038f070a9a010408d86af03ff07040ff81fd068e0a6208dc3150306046a403c14b1c39061e0e08186833b3874000819d08fa3ea423a8f9f08d2001c7c488070a9a010422086650cbe1a3c7d7845f0ab215f42bf8fb11e7e1a5c91287b30ebe1e8c48c890f10c644f47bc806d231d201e70e8001033a11f47d484751f3e11a440388238afe488a232c6ad08c9201e8e48e1c8aef1ac489c43339256233a0cece1d12663de4025800112663de434d8909100e06742ac83331f52001c7c48e1d242a422c7838bf71e7e16142c58577120a241c48788ed11be208c20f882d232a060429a81b90c7e16fa499c909100e0ccc7d491991c392426403819d0ab20ccc7d48e1d00021adc7cf84a708461a640268455115e23b4483919702b23ebc7838909225a19cc02091fc9213056478380010f7a47047d84577808200046b686c70aee19cc33b8fad1f5e15542a1c443212e43720cece1d0002201c4999069033a3ec434b854301d22fd403591d1213e3de419781bd009607bc433889d1212428a5fac001033a3ec41998fa90d6e3e7c253855d17e9150e70e8333230a3ea20ced0691266201c0038f891c3a35b41aa908b1e0e03a484f8143002e003c022806b00d206747cf8f790a8620b40c0910722f202da845c3331f52056470e506997ee3cfa605d05708212fde1998fa902a63872499c333242a3ea248ec4232451244e35983532275201e1998bf71f511efe3b185f90dbb03bc29945498aa644a22a1c1bd00021a644128823113a23b448488650aee1b240f68fad0e6609fc2a14333800e3e2470e80011ada0ccc2a485590af215f42bf8fb11e7e01240a88f970dba48949108f79038201b435a906903fa0d1c1a582a102960a640d28f070832060c0d746dd80021524199857d22c9163e34b90ae8a930ccc70e86dd24020ccc70e85490f7e48422a4c333100e3cfc0358001104a208c2a4889d11da3de44848865037a1a6c0f7832f028a004c2c78fb124261b1c24086730cee461c7d748079c3a0ccc0a58f070f7f120490245498a920cca36ec3330dba1ab4199806b066d1e8635a84648b1f1ac424091fe8ac706f40f7454980da103e35a83378902119219ac1bd0d36476a199ce1d00023e7c2118699009a0ccc2ac8455115e229c4768925120e207419b912d0cee3ebc2a5833510590cde0008333066e16048b243378002103c8b243339f3e0cdc79f83331c3a01344168077004e15247834335807a163a199c3331ef206f47cf83371e7e0cd47d88e1d009a000434c882510462274476890910ca48640f78faf065e158c0a1863708161fba199cf9f06660cdc79f877d80d21abc2a845638a96172a19bc3351f623e7c00085650f6e302a19acf9f0666387402680010d32001c7c4833506aa1aac19b87af227619b43ae8faf0cee44b448088ff1206249c49289171226217449991111ef206f40f6827f0e621ccc3a68fad0fb6201c3be840d21150cd67cf83331c3a013400086990846001c7c48f3f066a3de4207814b1e0e47047d78677225a23fc492885d114e45cc89e440f9f3e0ccc79f8e1d0002052c8bd8f06866f45d400043359ada07041a986b30f5e07ec3b4829908320e5a199ce1d009a00047cb83351ef20cdc79f840f0b0215647d887bf06664882207c3351ef23e5c70e804d0ac6208c20788ed1f62219488145639f2e0cdc79f8e1d02ae3c1c026882d0a9315348ca440f837a000434c882510462274476890910ca07bc0f6832f04fe103c2bb86c91f5a1ccc2a1c6ab0db5103e355840e866b3e5c70e804d00021a6421185430ab2115445788a711da2494483881d0a923ec43df9219225a3ebc19a8f3f0a96055c8da8f068a9338742a18f970b0245c22a1cf971c3a01340038f89000235b42b18f3f00d244447d887bf0f42227441281571e0e03a48909153028a100c1ab882d007245e40c09195016e15242a1921c8f430704000869912122474151912d03f2195c19787a0a2230a8c5f9c06903820d74888458f80021a6489685770ce6471c7d640079c3a0004113800708fa2fcc2ac91a51f3e489c90091991ef21a6c0a98f3f00d6163c7d887bd229605647839221065e41dc0c6819b1dae45240018076a4431a6c0de81ef10ce2274857c909123a42ba8a5c0010d36089c4128823113a23b4484914b0d8d46668e89198a42b1f2c00051a5800211f411384230d32013422a88af114e))) (q (q (ReplayFast.packedGroup 6 0xdc234800100f2017447d84e11f2a3cf410991aa91f70204402803700f2017400088fb1f2a226c79d49358cea1cdc36048fba2f611a410988fb11fe46b419891a491f7014406e90d9066a433c79e489b8abe2cba402c48501011f7e0aa8f428fbb014449a46df8c2217e22adc49b1f150bae1978455084634a469691930ab63b84355913b1dbe19dc32288050fb61f7c3ee889b07521b7c17588faa2e3440c3a280dd22e146d60c08116a357013c19a886501ba22bc47f90cf23563e828d6c46909363d048d5c7d123214696028856301ba23fc8c851678ac6459c22a51998a9a11028cbc7410d89436e79e84e121b546463a086caa31f3e2c0a78f02a30f0a1c0f6518587560da28bec685087d45ee34d86a11f4524c61438930a2ef1a9436a50db9e6e014479e8f431e72083c86d517585de03ca8b9c05f00f917b62f68652924f249c7cd8f75041e3e127d3c55f0ac23e9a8b8c8ff0d971b2c32a86c88237046c229516f837a0cc419a821303de217c32c880ca2db038c01580871019412633b81ee996f3e647d982131ef5321e2aa9048975f2ebc65b812d190d459631e81a4a2ab18d432940978962025a8a9cd690bf1452e2b1880f10c945263a486d2a28f014c86788ab228a032c0678087050e3a2a89ccfa31eee083c7c35129811e132485d5111a1ca428a883c69908a5440e02882870d3607b2465c8cb120d440634c874508a64396875850ca1bb138414380870d4224c286dc6a1050e24ae49590a2a16b1a2c21f4e8f8056203249ad0cf0d420a1c4954931819a451c0f6492b9162219c0f64927924a3e341058f7c924b084c1128f7292430a8c48cc6af03f9245e197814292231a7c872490f8d363a3a486c05b00f1242e238919691fb011c90f48f7809624d247ac059235523b6211915491d706ec85a40c189ee0302452c68521b505ee0b3817a832305a40c8419782d2065a3f0c7d50fc107360dd81cc83a706ec0e941cb8376072a0e8c1bb03a105f60b3817c82ff059c0bf417782ce05da0bcc16702f106660b48198832b05a40ca419382d2064a0f8c1bd03e107a60de81e888ab108c22a41ed837a07b20f5c1bd03d511462118450912322944484851914a2142422c8a51089226e47b889a917723dc47a489d91ee22ea408c89d1021209644e8824901f23b440748af91da22ba473c91111cd22e648888b891072484441489992562262404c92b101102264958088916b24ac45a48e192622382443c931110d23a648789189193245c4644829924e20a2006c92500191b7e48686de91cf242c36f465d91fa19722f1c8eb0bc5239647285e291c7239c2f148e191c2178a44dc8e90bc5226647185e28753226c1d44897912e0ea244ac8990751202644a83a8801b2024006480f901e0032408c8110019433e350805909c2114a865c6ad08bd42c602e91e0922b016448a4cb388e632ca0e7c67d039d428e02c9100a10f18c486542fd843e0bf22a8c0690aa141be035908681e705c4079423b838608ea0fec1c103f907ee0e081fa831705b40c541e3837e078a0f0c1bf03c107760df81dc83bf06fc0ef41f9838207e217bc1c505ed076e0df81da834b05bc0d2458d80d216327d4c6b123fd3e7e03491ac9f2f01948584f07880a433a48dc06d20dd20c602980591d9d001e268843e80033c1c7cf8001000e20c402e805312353cfe29485909daf0be43cb491b9dae246c03c4f07800e1214851480786aa44ea0f7c69b037a201c0f7427d86220efa13bc277075e09f2418c0071e0e017c4188fa91e7e3e5c0004f3f800e20c47d48f0700be3cfc02b8f9f1f2f1ad424784629063001c783805f10623cfa7bcc48508c53c1e79f8f791f2e3ea40a78f0700aa00040038033215b018403c4f97800e01547cb4fb1803a02da7cbc001091e02026b6c061114f1ab423143678d2e201c8ae4201891e15f41b340018402000485688a71f2e000410091771ad93ebe370871a9adb3cfc6b68f07000e053c8578fa89f1306340db4d6d840248547d482012436001c7cb8033000245f403c48a7a436080600382011e7e166602e8fac840300047cf90dd1f5211c434c8423000e157c0a7815508aa3c1c7cb88af006623b403c89070032080436086771f5e15548b64201a1ba3ea40a78f070b3200047cf8699084611c42af8455115e23b443281551f2e107c10081bd1ada1ccc16f827f03e20cbc1c7830b054a229a2ccc0011f3e43747d4847104021a647c4910321ba3ea410080011f12083c7d88f3f1f3e11c40de869908461662881c92511fe3a3a7d8c0011f3e43747d484710402053c0aa885d23563c1c7cb86771f6247047d750f38d164642453c2df20a20b8242ec1bd0d32108c89688ff124a2174453917303dd43b602e8078a1bb001c857c49b0101414e2009052a14702040034bf5893601ea100c0071ef2017c100846923cd08067bc8201000e3c1c499c0331213017c03c4201800e3de402f81c100023e7c34c8bf5121222bc476890721463ea44998200a1473de400090af0d82070400380010e863e2415190f29213001c8518fb100be00047cf8699084611548aa85591e7e0d4448450af800e000433b915f1f5d2fd67cb815b1f52053479f8bf5000d42b63e58fa8a147017c0c34867913a219a19ac2130669422e25884daa0fb100c1cb5069868e) (ReplayFast.packedGroup 6 0x17c02d90231fd2437477b4f3d800a40040278037093601fc02f8fe90406083c7e090370d0e3cee35186d49e6f00b412190d69e0b013c33b915f20713c0646888e49dc31a440f04edf80be479a76ec65f08c53b0e1ee905a9a5b1a1c0ef4879a11e2404362482f89c24402027c03721da013a2cbc051050e1a6c43c426d84da076a027c597204601840278d2c901713448164597901640cc2228597010220bc24b902c905f3dc42af80e11ded202e0278ebf0062243226fc55f08d61152027cf712066013c77b84df00b63b0a26fc4df090a408a26fd0331ee2013c77b84450abe165c54c849d206e016c0029001041e24d47f4404f9ee240cc043808108d2202c0c684df23ca013c002900100c2017c8118fe90abe1a84143882f08a9137e26f8f709db31aa434389339ade07f40f0905303bd202e0408469000a40047b89033090a408c2cb855f02aa29f4808814f023e3cd476c880b12663fa276cc033005a3f0418b869303c13b5608f800c9d8701ec01984df829e3cd2002c00509be3fa2250c4a10101333e7f4805f23c107c634981de800b07c481b800500ba3b0a419c26303bd00160028f70892301842484005800a3cd4857814f206507c68579033000a3cd40f882091f8200d4876814f1ee107c6857903323ea3b5477b8051000a3cd40f88fc1006a20cc80887d10d26077c1318ebf010e00ac8768f7101c645ba419ced51dee001479a91f5215e07c47e08035206601446e9808320721f1c33b81ef065e1a4c0ef81e104c2095418483bf08260e5a0f8c69b20660144017867903e20bf44759011047a463447f80dd03da09fc20f82d883e31a6c8478901231900160408005093640ca002c033000a43b47b84005806600148569022825f09ec16c4005806624247f486a11db2020423489031162219c20f859d023a11142cb855f1daa3bdc0278005025e07c413f82df0a2e1d44816903709c21f2c6674005806624247f486a11db2020423489031162219c4568833115220a420f855f1daa3bdc0db81b9031a05d40c08ebf000a04be1978396800b021c027812f03e2001413f82d9047a028a76cc15520213b5602d8fac9d8700dc24e807c9d1f007408c4e81854e022a696d1e11d7d336e34d821503d924d61578918923b0be408b490380ae247247dc7470a15231e2af8f3a90630bb419146c98b522d1a2bdc2f50a55156e2b087a2817702ec26fc05f1f5913768758452866b15542214285877e033e374808d811a08ea05dc0cf0102231c0678ecf0002020405d84851daa20c47688285093a3b6a175c5bb19b50a162348747066a137426f87cb041e1a840de86c9120223fc48180dd21b241b42b181ed05020a1417543358c8a4442067c081019e3b7400080bb019e3dcc2bd808108d212747be805309c21a643a2845311562324322850c819f020424e80ce81c3138459740cf810211a42bd8001219e22c443388ab228a1a8402984e1088a02ec0708287019e07c4696812121b5038605d80810ab602ec04084690af6000486788b110ce3e34029844501c2436c19a8f850b3a23ec3de87c71f263e448e0918e91f700dc2af8469219e436447f88ad210a1a8427089351f1e1a2c3228cb70b7e12d447d40e1a19e22a40de805309c2108c02e90b1228e3a2c0c680872242050478180e11d1d34b669680ce8af7020476c8001010202ec242849d0af5336e2d48cda8af711a47d1857b0f963a02696c18d122e07c22bdd1391f0e45c47d140bb810202ec2bd88c7010212743e58eda8af7020424e80bb01023b0c2bd8d2d1dbb126c7bd4d2d9efa16743de87c71a5a3e0c7c0841f23824754780814f1e6d15ee040857b1dba126c7d94edd88d2000486788b110ce1a840298edd083e0e5c1cc832f03e209fc16f82d907ba00dc24d80791ae2006c3a687c10f6e3edc7dc87610d1e4534355827b0dd219c276ec4690b32433c458886700a63b7419a849b1f313b763e68f3a8af70004270803721da1f2c2bd4ed9890a3dda761c08101763a0404087cb090a3e8a696cf7d1a5a3dea740c49b090a3e82696c7d11ee902ee040849d017532de85190eb0a11232e3a8891e84d31a0c8f440bb810209a405d88c789363b623efc405077d02ee1348805010202ec00042a582ea033631f81b0817711a401b849b1ef63ecc7d0917b00a2138486782a51156436420f8079228a23fc00b89351f6a02ec7488087019a09fc3a682de854b3dec86790d911fe3ecc65b919084d320140408469000200dc1528ecf1db63b548bd883121da3b0c2af84551162436443388ff126a3b7419a8ed3083e34ac000874104d10a96402803700020a947bb84e121da3cdc44d8f76854b201401b800122f61f7c1528fa309c201e402e857b91363d0a152c0370102000403c8017003201742bd84e11e7a35a420f8469029e231c322874104d23e9449a84b7119509a63a68b4505be0b840928fa704620a94134912315f134a630a87e4918f3a348cd8f048af7107c0288469000215ec86788ab1162451446488670c8a1434399873705be09fc06680cf03e2021c0908e8101763d122bdc41f08d2000479e8645029e3c142bd919b1d1915ee0008087165e0144092812301963eac8a288c710c214342bd81f09197232c28748fb8a6a110a3efc03711f63e6c03c805d0fbd23ee04088050b3a)) (q (ReplayFast.packedGroup 6 0x207486c881f084643a422a84e5018a203407180e701ca0d04831856a90ff001443f8e6aa0db0014735847b08ea40b4811887f8d5a41bc7dc41ff800a39ac013804f1fd23bdc02386a303fe3f0410390a320461a8443f9001230e21948a880771f6f11bc8168fad8e9e44da43fc0051cd6428c811804f1fd207fc7e082070d46009c77b80471f5a01dc7db8751103a436406e804f1fd2001473581ff1f82081c3518ef7008e0d3c81186a1219e07b4816827f0e62198489c41ff8d0e07fc465900083ff1a1c35180051cd6009c0278fe91dee011c10690a320461a8447b86d510ca11a4905404f800a39ac027903703fe40447cf8f7104da013c81b81ff20223e7c43f4fa7807e463a43fcf71000a39ac8db91d083ff013c7d39036809f013c0ff887e92671a4c021893290ff001473590010fbf089c3a18a9c88a3235c2b34413807a10f21b1c48123310d5e3a186ca868f162c233431d8cf23cda17fc6930086110a0edc08f2175013e3998ef703fe4004357804f206e1d3c81681db0e5607f2156c243150d076e7d390111f3e3dc40028e6b008e003c036902309c2076c10c82a988263f020edc0051cd611bc8c88077103a208486c88c908a214342ac855f0c7e40cc24c85ce809f1ccc0028e6b0d5e011c113804f055207f413f81db1f8200a433c8f832046118c2348077103e20848a8908f10fa241c0e882cd06fe1b2a0edc0051cd6076c01f911083b71abc0fe82ad1ade0dac0028e6b03b60eb41b181571e6a060c18e879685530014735806922e5076e35780051cd6374c15682a9077e05447b8806906ae35ba027c0051cd6089c39986af008e374c808804f03f647b46b782ad0552408c00c800f00d23e0c7b88fc10fbe0efc18482f70cc60782027d011000a39ac11387330d5e011c6e9835106960d1c7b882ff04fe0aa40f983bf009e41b401180051cd6089c33c8f832046118c23481da809f40440028e6b044e011c3ef902308c611a40278fc1005219e40edc077103e2084847887d03a20b3417c840d0731013e0028e6b009e0c4c75f81db240a08f443f47df800a39ac0238f831f82013c1898ebf03b608f43ef4f838d3211d47c142ff86a23dc41a3834b0d5e0014735804703fa005c007806d204611d434c82ff1f823e0e0148ccf8cf247ba17fcdd305fe08f43ef8ebf009e471a3efc699000a39ac23a8025010e4814874881f103a4544270882921b2241c81680a712061b1425a90330ce6124c21f42ff83b6077c189866104760efa0ffc6af000a39ac6e982a303fe07f40fd8017001e0bfc3a89037045208848088fc106960d1c7c183bf04aa153e374823a85ff0a8c35791eb05461abc0fe800f03f600147358dd3123e40dc114822120223f041a58347199d0b6e17687de83ff0a8c35781ff206e1d4416d891e85fb3dc400281511cd50b6e3a891ea83ff1abc77b80051cd60b6c0ff846908ea47ec81141ff800a39ac02392051d7e07fc7e0802900ed07fe15186af000a39ac6e9803b03fa07fc034917320210b6e15186af000a39ac77b80471ba6207486c82db1f8207f40fd800f00da408c23a869908a6138481687530e62101433086e903be078413090fe85b70a8c0028e6b0d5e19e4014881f211e074417c82db20220bfc81c82fd1e6a153c811891b00da3c1c233454fa2a2241c0028e6b08ea1a6489686c50fa21ccc81987310a9e106633686610f290b6e40f908f000a39ac01488eb047a19e48a8890705461abc6e981fd03f601b41a58347204611d434c86c50e661cc416d86e908320efa902c025008e01da207c57f081d480601f83211dc147fe18c81e0a3fb010c22051f58092009490651efa23a01da2bcc5790ae617e28edc4c30bf147460a99032a2030014735814b220147260ae9010a38f096c1df400788fe001a8ddc18101d246b618b8112a357153485e51a58d0a1254003519b8082321a003c03d000d3b660028e6b08f23b628c8c0051cd6008c01480271f823cd48c7c687229b0c5c0f042ff85fe45327d3c0051cd605747d3517382a23dc28b8c06b211145be0ab9010a29b19fc0e8514781ba43640f6890304fe42347b851398eb244c624a86d2a2470bb41b1511182ae3cd27d3c1571f4d44060cd8f70a1bb01dc87b81eca1b70564819449f893e1b5a858c6a7091a1b52851c0051cd6052c0ac8f71228640ca836c0431f813ee60a58f709f6f11a40028e6b0dae47143ac902308de40b27d6c0051cd611bc8168759226d3e9e79a8ed9a36e40ca209c0051cd6374c34381e103be0f747d08f711db23fa4108820d2022400412a84129db301a476c44139f423dc46e98309077e104c1a683969f43001473581510296404418b8f349f07098418981da9e7b120c21f4f058d6a07f2667c1e103be0c4c12a83be97eb18fc0dc429982422bc2136c14b1e6907fe027826303be44c432f8661061207fc14c801703f608ec1a583be809f0c4c1364005809e02045fa8f05000a40042529037041e333a782c04f17ea3c148118061091e477a782cbf50062013c78286990d4240dc7f484a522e53c160278f05065a40da782c04f000a40047828f8300be016c7f48ef72206037447f8f451e793e0e5fa803100f6126c0274f458e8a11b43624bf5809e2fd479ec4a120592fd675f804f1e7a3d1401b8bf49e8b0014800804500c2) (ReplayFast.packedGroup 6 0x9cc34681e09ee314a42c9433f83ce0cfa79ac4ab09d93bde43a888c9db31c3c3f54ec3a10213b275fc6b108bd247648e84ec9cd703fc0bd4dd586560ee413a4dd1a2d21aac8ce4cb791a214e2657c1250681094e17d8252995b0f2430280a1190f041c0bf493590aa05fa48ed0810331225625f885591722102405c4b30bf1142e41e8836864332bc35f8cd08627018c82242b18d4207b2136c8551e6d03ae07582f68337153c1df414980c60522077c6790052207c40e908f01ba23ac0e88cdb079208b404540e58052215418e408b8d36012c66d880b0ac5001619080e5018600147358dd11baa13947f4804b01de3f04014819b04da019c03b881f103a423c06e83130562022c75f850b206e1a6c33c88eb19b6158c0e882490482202e17283f305261f2643a88948a170394136834d8906068a158c19b000a39ac07284e51fd2012c19080ef1f8200a403b881f211e09b40d1834d1d7e0c74158434d86260394136806701150c4e0cd80051cd603942728fe900960c840778fc1005201dc40e80dd04da068c13f8cdb0563120c81b426d8562408c189826d01ca13947f486a10336001473580ef1f8200a40258321018637446ea8077103e207484780dd21ae074448a81ed07920b941f9822d101221cc14982bb1f06126481b42b1a066408c07284e51fd21a840cd80051cd603bc1588fc0862709b40778fc10cf240dc24c903301ca13947f486a10336001473582b18052012c1908077228e2072154c6350fdd09b60cd83211521066e07280051cd611a40d1902308ea066c81b41a380ce229a0cdc6a3000a3edc73540ef800a39ac28580ef08d2229c811847508de40dc81686a30d0e1b4a077c50b01de408c453848103363cd40028e6b007e40cc34981e1062e47220cdc50b01de408c3568467000a39ac0ac90330afe3ee2077c50b01ca374c3e490370d0e0aa4077819b1ee209b418483130086077c88283bf03460d3409f426d8f9240dc343880a83370014735819b04d903be15480051cd6066c79a87c9206e1a1c35180e50a1606fc6e9801303c20c2418c83131f720074077876d0ce21ba41df82b10346037a154c0051cd6066c8b78f3483371f2481b850b01ca13947f4803f231e0aa407486a1000a39ac025832101ca066c8d390770ab20cbc8b347c98a16001473580e509ca3fa40258321123a404415481571e6a48040cd907720720cbc3e49048923b039443483171e6a440434980e50a16010c0ef80db22120a9c76148698d26202e02181e08a17001473580e509ca3fa40258321001e019c03190231ee2142c81b847502963e8479a81e1240219cc81c87c110b9151e40a88e28a1703940318f71001e1a1c7d081e0864303940028e6b09ca3fa410383211f8113960328934864300147358215041a40dc80082fd8d0e232a154c2fd20210396072804f1fd200147358ef7008e37446ea804105523afc2728321206646dc2a690370a163f04014828b00ee11a423d880b21790a2e33c80290d36011c40f881d211e037447581d111fa336c2b182e507920a24145889310d20942285c04f1fd2039402084e5064240cc8db90370a9a0aa475f8ef70d260bfc1b18441096a13448118469205a433c27088ab11921d0428544e581ca013c7f480051cd6081c10882151f8240448c7903686430aa475f80e509ca40dc8d2902d1db20c82272c0051cd611f4190c32105523afc0728041000a39ac77b804700ee054c0ae80291ee240448dd8fc08643013c7f480051cd63bdc023881d22a20374483891d206e1a6c23e85470ac613941909010923b207486c82a91d7e03940278fe91dee001473591a5205a3b6486790230906422403581531ee1151e8a88907009e3fa40028e6b0d3611f48c642a981ca01040278fe91dee001473582a9206e085434d8547190e40e433b891d206611f43e3920524061b1a48ec2a9206e03940208547190e40e433b804f1fd21a6c0028e6b042a3bdc0438025008e1534220843d0cbe198434984b51f82247440f885f00ee07b447b847b04fe400481687530e6124760028e6b004a20a484780a503a205d448e4547809e3fa40028e6b055240dc10a8ef708d2481440e90d90a8e40cc2498481205a433c8114547809e3fa40028e6b055240dc34d8ef7042a11a4902881d01ba011c2b19151120e0c842a390108643013c7f4869b000a39ac10a80e500820cc43e88f710d8e03a433c86771f8240e419090a08a8f013c7f480051cd63bdc15490370d3608549029151120e13948c642a99dee0014735802501ca01040278fe9236e40cc83690230d4211cc2a38495205a138487482070551151e07286850d4602640208441087e154c2a384db0da71d3c36945478d0a0394020843f096a11042a391b720660014735906d204611cc77b804f1fd217bc2618591205a138465b85a9195941b634280e5236e1a8c02084830882151c83685ef2112117c0358594a0db03943428041090611042a98f3d0d4602646e984db0a921d3c22f86330a3d21fe01d81de81cb3cd40028e6b01ca45ba0ffc687123d03960028e6b1e6a436c2ce81ff206e013c7f4869b000a39ac10a836b004e06f477b804720da01dc40e915101ba241c66d856305160394811887f205a465c272c6730cf219dc7e09039008647fa073c69323f90396013804700ee)))) (q (q (q (ReplayFast.packedGroup 6 0x207c40e908f21b2435c0e5831d0cfe0be46e48dcf090612646d88dc319661e543b08dd2891311a403b8159009a370c2408db081af26f401b80d681bf1d3c28d40d781ae26f406f8489004633f44528bcd114e33e4919867d008233b45af908f12022f4467f873904361a6423886c49837021c0534bcd937a037c24480d7114a11a4919867d092a11fc67f8cf90e72086c34c8879039d229667e824707620ef413c85f70be217ac26d8cfb096e194c3228c2a81af0ec41de8279137a037c24482470bee17ac01b80d709b648d467d40d7937a037c01b8489048e008c91981bb0082124c6768b5f0926229c67c842301ae417c67580871149035e0b9805300ae33ac06b8cee8f3f086c3cf8cfe96bf19f40e38247039e074c913821b06021abc67f914f1a05229660d8cec8e7f05b40b786cf8ca206c2244c03719d1077634186ce81bf037c0ee8d150d5a48b484980df1a2e1cfc4de802302da05bc90f8d0d0cfa0864244885710fa47dc16741dd81be26f40118c331a3a1a8c0ee8b5f08de11cc68b8d190e9e22925afc023009a01dc40f908f245a343433e848883bb34744de801507620ef413c820d0432088c6878d0d03ba07f4343866d23c5122690f90d71a19037e4de802301be12245af8bcd1866367682f8d389867013439c8675044e11d434c91ee979b013421182470046021c5e68043008235cc6a581bb0432073c60dc85310ae003441580f701452f3639c8675044e11d434c911d24092d7e36982471b5e1ce41138b5f10be21ec164827f008235148988d33220635fc0a581570d5e41ec6ab83511b392d7e2fb81710be217ac2fa8173211e073c84e91528da71ab4849448981be091c4de83b1077a09e42fb85eb09b648ec25b8db900861ce4113800103760c74429885710fa0b2413f91311a6a011c60d434d88d211ec0d18dae81bf091c4de802307620ef413c85f702da17ac1dd8bcd038e06ec33e82191e6e214c36980df09b60d34211804d04da11bc6de80410656351c1808b5f1832027407b800c869b17dc2f584db043219f479b88571056214c0dd824700460ec41de8279069a11a42448c1b804605b45568a4d128612dc04e8041001a03dc6a344898016011c05384b71f590d3610c867d1e6e216c8a888571056091c13692050016029c25b8d35069a36a206fcbcd043219f479b885b22a226f4011817302de122460d826d240a01340258d3301be35fa60dc74f0bd60ec436987ed0d46091c1de8279183611cc3cf8c331b891e7e3a7879e98671cf43ed8c3298370ec412383bd04f222946d981c7076217ac1dd85f51b5601041958d450aae0c0429b8c1a8da7086433e8f3710ae20ac351824700461a0c91b80a7001609b423486d32477091c1d883bd04f217dc2f584db155948de10c867d004612dc020923708d21254241826d009a36a291bc4b7096a42dc2a58bd11a8e05646db4fad9a6a068c6d44bd18d463eb25e6d237048e01c41d883bd04f217dc2f5922d244e1cf45e8874f09b6000425b8bcca46f091c1d883bd04f248dc1118a86a47305cc0b780df855e037a91bc24702e205cc84e8d671f3e353c91b874f093e054c6b8523787620ef413c85f70bd6136c0009235896e2ab20eec3bb0bea343468e8d130d0e1aa40c3867103ba1db2919c043006e33c2918c351228148861a8813ea43f488490f8d1ea443090c1238d74a26305cc0b780de937b0ec41de82790bee05c42f581732442365c688922d1aca092c4de84db004207046bc866b0cca26a41048d950e9e44c24decd65049605c40b989bd096e364401081c10cca35e421f849719ea081c4d4522d82e205cc84e522b82e205cc9165221a44205c40b9922b048a091c9168d0ca45f43dc03b522d837e00824dec17102e626f4010522b87620ef413c817102e625040105229a44a1274913d2270406086467952279ac608346785225a44a086c1078d62a44b35cc1018d84a4430ec41de8279244205c40b98d1f1b0e00840df8d750486080c4d4522182e205cc0e08020a43f091468641938246064a869c61b07c2434a90ec6b500da24ca0eec31903b9486e050817c8dfb1bf43848670a42313dc2ff80a102fa215490852198dce17e290ac6031cd5484e0998139004148462ff90a2a41b1c1c37d8670a4171e0c3c48670a40f19a432f8794a4071a3c8cd8441016302c40c552018e9646a28fec6e3096547ee1f387e8a3a314942d2853ca393076c2fc50db8c46436a8ccc3c5057246628e3ce231f7608547bf51bb8bc214ea8cec6390fdd46661168250a32f149447051918c2a1faa079c52f01e5463e1ed87eaa31b01940fc5173814209428b7cfa90f420d821c1c3c903920e0c18351678d1a077a48ec3f70c6212ac063891ca28f1d9c29940eb8ed203aa880c877052524b64048889067921de427887682ff4404496817e902f21bc40b817ea26f1a4434687eca22308b415d8250a2031be430587e0a1b70f9c3f550a3895612fa850c5250b4615aa836c6892351412638586ff0ce1411619781e706f23fa47e950398c2a0f9431a84050fd61fbc3818fc0a0030f94800503785da0c9a2f7c5ef09b540ce345844090332064469502d8be6136a811c88b1095404671982271f95400630a8ed89fd31abc0fd4fc18d5642fa7dcc2071f913ede42288d2833318c406381989f43) (ReplayFast.packedGroup 6 0x427413983568093002c370804908d2022c1de817107620eec2fa81730d16427413987df19d233c467d8243005a086c18e846d08ee215c67c8cfd10561ab40d1846519d615f460d8941096a19c421d87210f021db23efc3b1077a05cc0b88049213a09cc234808b02de11f4113847b08ea36dc68b9157000236a40dd8243063a068c23288531a6a15fc4a18a6b010e011c76a8d5889130c045e3436781422a8a1abc68b091107be2a5843a80930d9c04587df01160d9c11381ef0e6624dc4898025009248b41ab8699114a43a400084e120be34aa1abc2270bee17c42f585f522a6039402580471afe1394699404986ce022c0f7891302e205cc0248867044e039402580471b0648e469b4049811607bc1b3804912250cde336872080931ccc113817102e61ab40249151120e1b2c84e87b706ae15f419b4049804a481403b804b009227746a892391a49244e39982271a32244c4ca8d0d0cf200a44bd9151120e1b1434b848106ae15f4232497b80ee01244bd4995844e244c0b88173037e008401f8d09029625ee4ee8d0a922705c40b9909d122524de3a5800a9227343468a88a5809a3e0a433d09d1ae1217615c8aaa8da717c41db87ee8cfb086c18e436783de33f4674808b00160ef40b883b102e642741398cf1048619e410d831d211e240437083670cfa1ccc36286970d321a6c3e087cd1a0a33e46798d0319ee15f4489467d8d1605c40b9871f099e33ec3a28c27138a10b401041ef811605c40b981ef19d24274678821b063a423c48087cb06cf05cc0b8909d19e2086c33c86cb225a1d1467c86d319f507be3e5808b044e002c1de8171076205b40b9909d04e607bc686867900520d9c480908f03a20be40a981591a1634242c7c0410f2d0d9e0b98171213a343433c86cb225a1d1468a86d31a2d07be1138367063a423c0f7436782e605c484e868b044e0d9c8a889070d961d140008489899e48021b3c02502e205bc03b815d02a6012c6b38d4f2442358a1abc2271a4235dc072804b008e362c91c8d3e86a31abc3558d8a83df24041ab41eb8dc243e2045c08b076205b41db816f084206ba06bc2091ac9022e04580d71b2a002c0b8816f06ce050409f832f06a20d546bc8d9b03d626f433e8b5f0f7a07bc02588a483d7366c3de869b0ab205c40b9816f179600840df8d650cf208240f7858f00a2219c69891a303d50d9e0b8817309120d9c01081c11af10d9e6a9805501ae365434d800b011612245e58d11077a05c41d88173213a00841398d65005a19e410483671b3624dc0a9814f19ea350c24291c11b1e36643e3885c926f01540de816d02de24dc4bd89bb132a026c08f812122952f2e23484771b221a2c10044898912022a4dec47d11490d9e3de83668cfb082410a8d65006a33d2244cd53091200cc0a78d428913354c0a98cf48117035c6ca808b0cfa1224452c03719e912261108229042a35946c68d79007e350c0b79231091119f606b8d95011626f46c9800b077a0ec42f588a508d200dc67a847b08ea36446c780430082133c1398d430876152c33e86670fd21c824eec17102de15fc0a048a5811600dc06b8d9501162d7c4de80231b2633d44ee88a500ed2d7e33c80431ac9229640f908f16be366c4528023008601046b28d4303a20be418091151b31229684780230086359445281d096bf454448386970f6e1b1a4eec04d009601246c78d79081e354a4dec68b00150b3e11482211b1a45346b2408b9b26022c39f8d9284931a2c2498201899e10fa045c0d71b2a3394688817102ca05cc6c88021037e07043328d651af200b433c869b04120b3c10086c5120223fc483908f01ba454486b81d10492090445290df19ea481404548a58a9a152c6a183011b3108060df8d650cca0ec41dd846908f611b42208cf51b1e15342a582011a860cac6cc8d9b06021ecc4ee42cf81ae36543a08d9081af05c40b980d700420b3c67a80d703ba4772167c1bf1aca07046bc8207127d07760b881732365072e333872081af002c34081cb09323cea005c9bd01ae010c01b8d6519ea072c0058221040e36546bc868509321aa436a400b87620ef413c89bd01ae365c68881cb00863594125803719ea008c0e7885710b620ac8a881dd1b2a0b3c6c884b708f6029c0058076859f124c167467da0de1222167cd9519ea19f423a82cf1b1d19f66b2824b179507760218d651b2e34440e7885301ba01046a1803719ea0ec41de827902de229433e81dd1b1e1aa46bc891502960cbc8a08d52914b12646888d971aca092c6a183b1077a09e42fb85eb0776136c6c890b7096e152c6cc832b060230620eec4991aca365c1258d43076217ac1dd874f03ba1fb46cc832b06021f6c60e467da28612260a58d52839700dc67a80411a8605646c940d7937a035c0e54487a0be34ea218c73f1b750b3e24388a68397347c0118043006e010490f8d751a02353410c8431039605646e1814b1aba0b3c6e488eb10a603740b8816f02ae45040a08da5065e15fc1a88db1122a361a167c023029635740b6816f228636c4026807708de055c6dd91411b4a0cbc7cf86511b0e06cc48a840d0dae2184399887d059d072e10c881f211e435c0e586730cfe0be46e784890a3705646e144898762152c21d90c10f2510c601b8d01008635d410c80411a9a008c21984310912)) (q (ReplayFast.packedGroup 6 0x81c23d869b199d21ee270873890af361c10a8dc8869b11bc1a6485380b6417a417cd3908da34ca3cfc06d1e091ce652d8aaf01422c7a244d03d14c91196236882e859705c40b6917e853305b40b781ae839f073c6bc82271b09073e10682151b29046e08d80a283671fcc550411b8be217ac32990af005601243a4816d02de47dc2f585f10ca61ccc31f816d149601140078171151e046c545811301fe350c6a38d231a9611ec2cb882f1a8201b46a2411b87620edc210816f14d20e34546812102de29a42f883b70e561fbc5448a9523b2031c69240a382da05bc0d8402b8092003c67a802b19d6019405183b1077a046c13c81b31a0233a4123806719f233cc0318cef02de2e046968cf1039e214c06e8121122906ce6969226823746bc05140e18d021a8c8a440a3809200ac6758ce9014609fc07040a399d633d467f806519e6083c022806719f21a840f6886110fa028c680800f0366038e3a182c881c305bc06d402b99d233d4024800f077a0edc061802b19f201b467982b3050e038c67f820f2206218443e80a31a0206cc07082c881c733d4024802b19f201b403583b701860ef41598cf3050e0b2c6778ce9001e0ec408d81b30d02038c14c8272859733bc67983b7077633dc1af820b06622f4a14cd0b11f4e33f40a78cec81c734b4071411b99ea01240158cf900da33cc14383b701860ef41598ce9001e0ec413c8d011a5a091c071d2271789038639986ad0db5028e1238739059100ae67a80a301c233f467483bd076205bc015827319e2090c071879f1702031c5e740e399d233d4678824307620ef41398cfb09c22aba015c90f009201a467780e119fa108c6748087008a0b2c67f8699126233b4071802b053233ec270846d12ae046a14cc0e1053233f2165c049001e0ef41d88d2d235e09e214ccce919ea012400783bd076205b41dd8249092646048c482791a0233b4681824703e233c4195879f0911028e0708cfd0e7e028a0d9c23d10ad028e024890f014607cc0348cef02de33ec270829914f1028e23280e119fa19440b7816d03661034024890f084633a40438cf5008a0ef41d886af126233b45af874b059609e4680887b048e26cc0514b5f99d233d41de83b10db609e46808247182a1ce424f8cfe926305b48c042cb8e661d2c16582471a01243e0708cfd018633d41de83b719e60acc143890e814720a4015880d01ee028c052823d048e090c25a8d0119e21a34900490f82da05bc0d8865108cb33ec0fbc4e1158d03862ce8445009217c42fa890f19e601a467785930abe07dc0708cfa83ef01244878cf300d233bc2af859d0be217d4222859319d233d41de83b102de07dc13f846504f234041238b8f018e30b2232c6af08c907de024890f19e601a4677859d0be217d42228593126207dc2af8ce919ea0ef41d882791a02091c55941f783ee0d5a42bc24322ce33c20fbc3bd0e961b8402481f70036003c1d885eb04e61a340f084cf10ae1c6a498c04900d233bc2af859d0be217d422285931595243e2ce80c319ea012400783bd076e17ac2fa81e5050e0acc4879227041e082c67f8cf70d0e3e9c0f08ced0632340c2ab85371591243e22280c30092079403783b7077a0acc67a82870d4233a40438045230e24c443280dd09c222bc47f8cfb16be11548c985591a0a1aac5e38cff1216340c4038cf70f9a243a5e3c6ab0e9e125436d8c4d0e7a34025afc47117a233fa367cd0b02da05bc0a986cf1a3128160b8816d004e219c8d68d08840307b4045c27f01b5012600580490402022a4ddd04d158526d6332802084031a2c01b84970401022e024808b03822712045d05f01150c762fb85f10bd617d468a824322a5022e1d883bd245a09cc024808b13760c744da8243128227124eecd39050e36124dacd63050e34aa18ec08b13760edc1de82b3063a0ec491682730092277433589b504863de46b449dd809227160b88173006e00824ddc3b7077a0acc916808b1a1e341c686820312f70a1c544431d863a022c1de83b720be0acc4bd8d0f1a0e1384878497b877a417c1d8922d04e60c74024808b00160edc1de82b312f605c40b98037004227744dd89c5140927762f8816d0bd605bc24d86530361271612184e11a5525ee0b88173006e0774010866f234225ea4dbcb1114ae0284555497b87620eec234846d08d640cc6b98dc10a9615341218dcb1a960cac18089b6881f00d4915431da0be360468b804901160ef40b883b1076e05cc1598d35050e2514010803504e600041218aa2855b42fc38d404981160c7402482ad081e46bc005440f82e205cc68e840f048625ea207cd1d19fe36e46d7817102e6103c4bdd09d1ae5103e207804d08de009410c8077103e20a460d8d9c881f0134237802502e205cc0b7909d1ae60864121807704da208432a887d21d2138427c91f31a710ab602482ad213233fc0b98171038200840208d4b0296356c207897a937b052c6ad499582da05bc0d942ada132012404583bd02e20ec40b98d1d19fe3614106909d04e60ab46b9497b82b2370249bc2231b4507be24981ee9227244c15f8aa905762c2a15fc2b9057e2ada489caa3159e0b14560486780520094686431d80160c741ab4857a4161fa23efc04d21ce32ca232c74b0db50c761d883bd245a09ca024c00b077a05c41d881730092) (ReplayFast.packedGroup 6 0x19442ab404f80f6003c0058dbb234a1a1402783bd0762365c13c82191a5a35d207dc16f02da456203dc11f1a0203ec03d411f82e605c407d811f1b92253c23a88a71b6103ee0f48d1f02e605c484e8d75023e37240b68037008234046a68221051610dc82f8d3b01f611f417e8dc286630294415882085fb002c21840fb808e021c01681bb240a254452b8b15103e03ec406428b82e605c484e811f1b9200dc68083bd03d20ec413d8d1f02da229c6d88475136d08fe180820194a22a940508ada83df1a3c0f741e98016061c6dd41dda08e435a0c3c03d09a2442a09fc3bd076205b40b980b9017a00ec13a412b8eb2127a08fc00b1b76047c8d28048823f002c6dd8685009f1a8c89c400b8016020408f400b827e34ec0058db109c217c408f804f1aea17d424e849b1b92370c09589c500be01746c38d5d0b2608240b2c55f17fd04ae09f8d3b001636c427089588017002c68f803d023e121403081dd08c5047e0c38d01023e11ec23c8dc91b861a9c8df411f8016347c01e81870542361c680811f025604fc69d8047009e35d40148ce702ca01dc14589311b91061e095813f1a7634040278d75005236c4270846f030e36940f490e9040e08846c38dc90d52154434291bd05f907a6350869d1b0e374c15188ce830f34046d8846f027e34ec270812b009e35d4014821d21d21a840c38d868257340409581730016347c01e816d077a013c1d88275017e12d46ba8d97043204fc69d80470052339c0b283b700ee207c40e8821211e037443e88c9040236c43a3850f0542361c1599103230e0a1c6e4865503d20b34164848303a20b941e283ed047e2d8c4498603107605f2150c17102e6070403680208403013c6ba80291b2e086409f8d3b008e01dc41088c902e6002c68f803d02da0ef41d88275017e12d427088fa823f013c6ba8207044208746c38dc9023e369209fc13f1b2e05bc0a4c2a701b504fe027800b1a3e0ef41d882b5024f09d406ac16d02e600f405b404f82e205cc84e800b1a3e00ec0b68173009e357409f8200809f03546d8804f1b0e002c68f83bd076e049c69d84e10292365c15990f0829300ec0b681730291049e0058d1f007605b40b981270403365c0a4c263016d049e02d8d01009e361c06a8db10d420114093800b1a3e05bc1068149103a03741004149808a01dc01381531a9a460c6e1413f81aa36c4093804f1b0e018c02e8d3b1a0208343ee40d580d635740338d3b00c23404093804f1b0e002c68f83bd076e03541318d9705660a1c1068bd50902054c6e14127824e3404095c47b08f2255c6e48dc31aba03be8db80ee824f48b40308db108da11ac6e4832d1b85013e0278d0100be103a027c04f02e205cc2378db100da4272027c00b1a3e00ec916806500be01b40348d3b1a0236c427080d504c6365c027868703c21aa40938da504462a52093c6871aba36c42f885eb0bea3e9c18c91bd1a9a373c2ab8dc30b26157c29b8cc881df052c6a6404f9a023724113804e81ab00ec0f8404f9b62372434c8d0109c2002c68f84f317e243a4253802723063532005c099009e34ec09f80d50016361a06ac1271a02079406a804f1a7603bc10888571b4a3e9c6a6812b00c6052c6ae412b809e121a077c0d5024e34040278d3b09e605c40b9909d004a012c03b881d21b2037440f81bd0bee17ac04c84db02da05bc03380631b62357421186a1122a1154096812b170a2d5c04e880c81ab049c6808025009e339c0b28d750292372423d822101aa361c025807701ca03ba06ac04f1a760264005c17302de019400582a101a905260278d3b013205246c38f9700ca01220a4cd75027e0ef404c83b104f6049c6808207029104fe0938d01013204fa0a4c1271a02012c012804f1a7613cc2fb85eb0132136c0b68077103a037486c89b702de120c24c8db11b861a8448a84df08aa07b41978d5d0ab209fc0a44127809e214c69d404f89e617dc2f5809909b6013c680812709c236c40308037138a1214332843e824f013c68084f30bee17ac04c84db077a0ec40b685f10bea049c030805d1b62357439c827b2122126c2c9889b1b85049e0278d0109e617dc2f5809909b602641de8171076205b40b989c5213a25fc504827b014226fa027c4f30bee17ac04c84db077a0ec40b68127009e012413c806d10f636c217ecdc302a63572027c04f1b4a049c0c3c92100d205446ae404f824e009404380990546013c3cf84231b61047e7cf86a90be217d4036818708c6119c2468594809f011c06185f10bea05bc09f86af054615443cf88cf1aba166c6d8804f09c223b42b288b1176e286c08f8810824f361c17e8099027e481487b8126827f13cc2fb85eb09b611bc23d8db11b921a1479e800f1262002a093c087008e361c09f8d5d004a481440e90d9024e433c1438db11b2e1ab4198913d0f3a3722198c02509e617dc2f5809909b60cc46d289311b9226cc6ba8741121d26ce2f585f52122010c34982ff090247fc0f083170aad24c6356879d8ea21e7209fcd87008e24c44ab9205103a43648678db1136603742b1832f027d26ce34d869f1b92374c2418fa892af11bc23d84791b6237248a18dc2827f207486c817102de433c6d8806b027d24c66c382fd90ae08341038d9705fa35d2093c1bd1f5603740f681e90192196c093800c921f))) (q (q (ReplayFast.packedGroup 6 0x357c092913c814f36bc68a8d7f1aae36a4012847b00ee20748a880dd120e45743658db50f821d846d9400d83d200340538daf1a66363c03f8d1500160324902881d01ba440c6bf882110fa1a34024800f0dc21abc0718d8f00fe002c6d4874502362a72064c47b059e36a2053c00d03d20124022800f00fe029c23a8699019201a4072802500ee43a440e882122a2436443e8907030e01140348d2511da34fc698869900161a3403f86e1025243e424f8f44830f0124034800b0d1a003c03f84e10252354c6ac86e10d5e038e3a5873104fe077c11e80e282531a6402281e500161a3400d83b10bd623b44818351030e04a46e386e10e96133c156418783ca0d4403f800b1b7e1b848b0920f1b7904a600782490015039634c847500fe002c6838d0b01ca207486c84531206138468c82491a2d0396685849302a2344a064c69908ea0124022800f00fe002c1de83b7056603240128d111a0e343c47e87dd10ca345c45786e10e96092422a811f1a32157469040c980e20124037869908ea011403f816f00ee207406e90d908aa156406480e51a5d032623a86990092011403f8077103a436422a855901ba0edc1de82b300e201bc0b780c91af2039648b891481931a6403f847521d2138400585f1076e440c6c086e10e96061a053c049008a003c03f800b1b2a347469c80250a6e01dc40e80dd014e356c0348d850d4223da053c00b1b2a34e468e8049001a07a4038811d00de1abc053827f0db61d2c25240a78016003c29b86af008a1a3400d80a7047a077a053c00b0dc2021c012807f076217ac03b881f103a208441490d910fa029c47682c9096a373439982ac801b07a4024804500fe002c1de83b702de43f4433851f00ee207c40e908f21b2155421184d304fe0acc0f98069001a36546b98d1d1a72356c0dd826d0486021c4068655170204a422a400d88460124022807f10ce01dc40e8fab21b243f434c845501ca34ac6868d4f010e0324094812d135a0032072c049008a01fc03b881d21b21a6422a84231f56207c0dd80e51a6234446a98087101a04a406440e580fe229400580e50e8a0d5c68b45559b5e363c18e88eb1ad1147e87e8049001e147c23a85378a3611bc6dc451f9b5e11ec1ab8da88a3711d423982491b81134e25290fd06ae002a252c07f001605bc54a8a691512046c0638a9d1a6234e43a28d34893f19dc3b08d3c892701dc9028a04859f11a4267909083d30edc0248067077a01b4159807f00161b8435687310e96046a03fc00b03d246bc03f84930d1a035c024800f091a078418b81cf00d20b3c11389bd1a950b3e8d7807f039e124c06b804900d20b3a249c4931b2a08846b24493844e08646b9407fa35e01fc0158cf519fe035c10d8cf0859f46bc6a98d950442359434680d70092003c167814b1a8512362468229044e3632246c9371b29035e01d80d688ff489c6bc8d65040e33d2207c06b0b2107a6207800a825707a4095847e83d333dc0f48cfe881f103c02180ee85170a2c67f8cf3042633da207c0fb00fe121c2468cf703d2103c67f448d80fe03ec243848d081e11fa246c07f01f6121c095840f8eaa103a243c48719e233cc1028cf68863010416542fd88620bf467f440f8d5e0a8c36d428b8516103a243c487043a08446b144879af6081c6b3447f9b4608846b3412b845204aa218c4311b0a081c6b94431842a08846b1440f9b4608546bd42fd99e60824678428b845208446c241e9843e08a4678412b99fe08746b940d78d1a09c40ef407f80fe05b42f885eb02de02040d884a3094a194a03fc03700fe07a46d1812b01ae35cc10289091b0904ae03f8da3025636541058d8483d301fc0f4812b051635e41098d8c851708941078d7a8257017c09541e980fe035c0f4821f041224246bd41e99ace084c4848d62836b134c885412ba3c2012206bc03501dd01fe03f8031001e0a6420f8048810705c40b989b480ff03ec04180d700fe27140e0812a81af017c8d7922501ad04ae24e922901af365406b8d7881070ef42f883b70d1a020c0f080ef03be0c5c138804900b6017c15986e102561c440c3c11f0fdd04ae2f585f521220bfc24d8556823f1aac39840ef84ca459a03dc69123fd013e13f81b48017002c6dd8187001636ec02784971a02124c6e1807b02b2353203dc07b1aea010c0058dbb009e125c68084931b8605c40b6815d02260c5c6d2407b80f63534020800b1b76013c24b8d01004a01ec6a684951b92088433c847f1b62124c6e1846902da03bc6e7890b120247d48478d5d1dae0742077c07b1a9a05c40b68555022901ee0058dbb009e125c68084930a35013e03d804f023e34ec033805b00c603ba08fc1e91b0e013c03d800f001636ec1de83b1076e0eec061811f1aba01740358d011b6211d42398dc91b8646948db91891a9a373c1458d7504f60cac180812b1b2e0acc143921f18250a2e8d283bd076207c40958278823f0a2c08f4187830e347a145c28b001636ec3a9851f02a619446e1428b818607a46c383bd076e365c159820d12f507a6027807b00da017c03480ef9b6234046ae847508e637240778dc2809f013c54841b581ba07b2027c04f023f0204680404f823e013c6e4411f80f6003c0058dbb02da17ac2fa816f044208a41138d751b4a365c34981e123fe107c2208317036a) (ReplayFast.packedGroup 6 0x1db6178876c91370f74828905d05e219c243ed08707ee440243dc62103151cfe3d5873e90df003c01b8467094d219e25784b1047503562f585f701aa136a432c3ef07da30fa430c2f1077d215e331865f0f5d0c261ee830890a7075c13b4833a0821042417c03d088520b600e814490571d9c338481f80be07e240ec3a7051d2046048823a901b047c46147df846a1cc23eec1d504ed0c2613a8309077d1f5e3fa87f919b91e86088818a8f3b1cbc338473f8f4e19c239cc3e3016a09e2394c403077d1c9601d88328e3304b431781948d9f0f7408880b503151a561dc827a8cab09dc13d823105bd17d644e886e8b2f1c943948670859f187416745658bae46ea2aac3cf242114de23987de8a3f083c2cb42c98d1e0b2211ec6270479064e31781928a370f2c73544df80ae137a269c2211149129603191a6893f01448c3416b8fae239a044c16b0111124e10f8924891f0f3c19a41f787a607da158c05905610d1e356834686c701041b144458d0e07821abc20f2205046e347811a83e3010c0f8435187b646421a6c62323f50d1603687a086870ffc41687ee866b183490d431d8c1a302c90d4319a12243cc13942cf81ae1a340f0810f03150b36303810107a605ea0a3c635028d0b2e30985150ca50b2621d862124050ab6090903a84db43140ca42498c5e048c0ca423d8b3e41520fbc60f02f90196032911283db1c6486041e98c7e06da0dec6310fde0fac7618196836b102c8b24187898e13542fc4165868a0e841a141298096336a08dc04106690386070811b044e0854771411b9dd6083477340e19bde37c41078df48193048c0928ba0814f05c40b980c8809f003c231404597ee07b2006c00b001a013c015811b008a467c67c4045809e00340708cfb014e33ac0228cfd19ea00ac03f81710be217d40b9844509c211ac3ee8cf3038200f4010806919de164c0b2411b809e003407080450056002c08d84a721e5046e006804f01c233ec67f8cf50e8a029c675802b00fe002c0b6817302360a8467982872206218426c887d017e08f4164411b807a00aa070c00d009e002c015803d0369029e006804f0056002c053800f036a003402780a700ce33e40228cfd00c633bc2af85f10bea164c03f85eb19f6194c3228c08814f003402780a70055013e07080490252013a070c04500fe17c42fa806100be016c02e8593076e0ef4159816f151229a454c81230117354c6a882871a490116045804500c2123c0f44045808a022e006808b0235011604581e90e7e04a4070808b00fe002c02f805b030e01146bf8da91a66440c143874510c221f4164868b21e608f40ef831c808b01fc04580e10e7e017c02d805d0036002c0b780451a6a34bc692846d11ea34fc37086ab0d16457c3388d3d0f4a1e9c3e08bae808b022c070873f030e0edc02f83bd00b60acc02e804502de26ec211807f001611b46c08d590d16437c87981bd2206153468b885f22da351a0c3c05b1b1e3644698846d21c1038639f80e11b5e003467f8d95011601fc1de83b71b7207a402f805b030e20bc15989dd03ed07a68ef80488117126c045418780be016c6c287dd1a7104a600780310091039602c80e481170034005808b0055038624c80e08237002c879802a801b002c8d7800c81c3038400540e58d4224aa071c10502022942064c1bf00760082053c16f2211013e027800a801b0034005808b807a013e26c910a801b07a4024800f0016038c006851f0a3603246d7400d801a029c00586e10092018c03281e9008a01fc027808b1a2a35fc6ab802500ee207406e8cdb22ba09fc08f8db4811701fc024804503d20034032806300161b8405380e3009e003c367807f02de009403b881d01ba43640728d510116336a072c69900161b84476890301ca336c13f811f0492371a072c00b0492360a027cdaf1a3a36146ad80250d4223d403b8dcd103a013c08f40e3814e002c3708049001a018c03281e900fe046c09480e31b5e36146ad88f5023e3732071c1e9001a046c0248063008a003c03f80e310ca45444578077004a009c68a8d0b1a120b2c34c89031a31038e03f81e9001a029c08d812900161b84024806300ca1b6c08f80e31afe355c8ae8db481c70124006806300ca0114007807f01c603940128077103a43640c387451b02356447a8dbe830f354c4768d9a82530124032804504fe04a46d78d7f1b52061c66d4129809201140948d1d1b0a009435090dc825301240228129030e336c6bc87451539061e024804502da05bc430886510fa454403b80251a2206bc3a2840d059904a668b8d81004a48bc66d411b869a36e423a8da8814f002c3708049001a018c03281e9008a003c08d80a70092006c005868b0ce1046e005874b0e6601fc35580e51b5e34546bf8d571b5236d4012847b245e4572072c07f0016038c01280e50a6e36146ad88f51b99039634a8475114a01dc40e915121b2241c36586c50cee03946a88d5912223582072c69511da240c6bb8dc71bae05442a58da70632481a071cd1d1a16343c690847511e9029e024800d00c6003c05380251a1605445028d12814f01fc024804503d2003403280630e66002c3a580a7001e038c29b8d8523e2356a071c7330092018c032804500fe17c41db84750d3201dc40e915101ba436448384550d8a1fbc33b87611b12)) (q (ReplayFast.packedGroup 6 0x36c664b8c21091e2dc26d4c83d091d369e809902508ea395a6d2c3dd1ba9368e345843a905f1a2c4174d9d87660eac1954847908e06525e8cd9d1b4a368c104822117a136966ce822904262f426d1ce19042a3dd26cecd9d1b46081410e8bd09b473f4c1038e469b3b3e6c7be82111c41366e6cd8d9d041208847164d9d9c3e08547bd4d9b9f6639741038fdc9b331a3c3c74d8b9b1629ca4dac9b51f863f241148e26936b26d471e82131c6926d610a82111fdd00e63438683221e09dc13a80391369365e343917697932b1415c8aac857b0af45e44d938c0217fc64c4d85a07e43326bcc5b116712f265608d791b0a2f226c7c6690cbe1e3a6c6c5bb0b662eea6c5ca6b057229b26c4cea504963e2a158c20f0561327e2dd85b3193d361e1f9833e9b0b0adc5474d83864e1d8447ecc2711f933562d485bb0b66335215ec2bd15460b045444d818b662c526bfc6270acd35ee1bd8aea905b005c41642bd85720af45434d79856e2aa2144c3f702d20a22645c40b19150cd605086f5066935de1fb8248851f0adc1474d6382de358c0d24d75869a41b486d428f845a0a3a684c5eb1a1201fa6b9c61b21921fa21cec15f106a20dc443883d06820e744de4d718b5e048c6168248867b1de469c4289a07e221c449819105120cf26b4c623217d350e1fa8d429acf359c77787cb1dd9359e3e7911e9ac7355c1df419b803a0bcc0cd4ca1881605b41f38ca09aaf0d6c6ab4cf59dc2078434687e697ef00445fb482b905617e250dca1b045233d26b0ced31dde088450d4c8b82de322a6afcf8b0f963e326aec3db123e1a0c34087e69ab71aec7cd4d5781da354e3b482f699db0fd46764c8787961824643481d83ce0de440e833e81a70f8c0694d51a1da3ce26a7c2091cb100ce8f28033003204626a6c2e51a71352e01f82729a8f0904181428185020cf26a2c10523a1350e425888b10b1350611683c910111ce6388873890b30b941b788589a7f22041824d3d86de0c121b0c0111d1d0bee057818a849f21ac40482fb049d0a36424884d101221d41718361051934ee3b2879c8e3709cc370868d0e3534e61e58d1319e134de04984b29a5f102c0b7905d1a5e1faa69ac01d00320362699c36f068134c63bc91d09a5f1c0c1864d2d907a146a695d0610a35071e1df81c705c634961e580ff19df33bc28d4d238072044a690c01d002602e248bc765122d07b61f281ec9a3f415c6784d1787fa34561ca84209a27041c6754d0f8e1a1f92686c12302bd342e00f8015016d3426376918e991741746454d0787b61fa2682c10718571de41824bf7801e0362492c40317ed0cd688889250669245e30d879485bb30ac41f42a7854e0b722a7c2ab0a9d0a4e1d0811d122e0a4a14ac68d052934061108fee852b00d40f04291852a0e8c1484cf78d0e09da67ac21d1db533ce307851a99e30f2c304810702f51c661fa871899df20fc441830299db04b4317834120460652675d061060933a6009801900f124be30783d3125e07da673c01f002a02e23cec72d0f39339671c87411c79337e868813690ff060443f4cdd87c21e2c30d87ec99b7450486a429b82de0a6a11bc72b05c102ae11b80ab012d2ef61f68410913b227409281211779333e33686670f5d248e448892299930f7c3d0811110fd04de1918c2703bd04c609b8131004132be1ea9074994b0acc498c6af1add1f5e3eb89311949328e30c909a8a9f02442a74ca1a0ba188c86d86e10619322e30f90c10e020c32058c62107be02c2626d1e523c2062a61fc79b195d30ce29785f8985b212c615c83902bd21fe613887f0645309e1918691064d1ca61768728983b08b443e4c1b8b6e0e2c7764b818c5e16945c04c19909e0ea260ac867077d304e492825086c307941b04c0986e61042126c22d04992ffe1c58e7297ef18ec09d81a48ad71e6c29285a3025a15aa5f8c92504992f5610f8fc8925f21144974bd387fe10825e8ce291c2a087c7174bcf8f362f2e292826d8c5e09b2285c50b02c526f63048bca8063478401889bc978b2f147c68fb91c792f165e2821504423dca5e6c609078e2f2e080817a978f016c02f82b2861b3f04461425f87ba188c1a690db06360c3412f818a978b385c1048e26976f0fec1688420975f0f743c487150fcd2e7e35486d0971f088c113820d1fa52e161e9904e970314941364b638dc20c22246c48d19fe33d41128cf696bf0bb41af492f925e1f825abc51322191b3e30e86ce943737b46f9821f1be9281630782cd02022812504c5330bf128167db91d093bb221c41d49c59bf21f6c6fb49bf866620da4dec01701711b1e23486c69137102444d49b7880e41424abc5a520a9216609083408f4318743d047d78fae255a3bfc8590efd0bbe1778324936b0ee419549b387c2253a4d6c09902ed1a561ee86950645226e397872d113525fe388827692f71c3c86d495799c21ffc66f494f8e1a430249bc4470b563fca2f7c5e50bdd21ee11a83be81a702d443d40d181a60342498cca10fe2328a058c10d016124ae8cc892590da210248bc0c30369243e1ee870b03ae09ea0c4c189016a4722485c06903f923f63c7832691f70424086802091ef18c486648f583e20c8a476c6e104e923ae32f91ea8fbf1f7c1df48e787720ebc19240d181a20082452c4cf094d22766458123173d) (q (ReplayFast.packedGroup 6 0x3b62741ccf11f6e14f273dce73024630b273cc4f9214539d6387918e9ce30f6c5e94e6f87ce062a6f5c3d51bd533b617283710f3633b2736cf911f0208347124deb85da0e341934ddd85da0e341fc835e9bb71be42aa4dd982023e5a68ec61522a9346610d82031fb930d63198592984b3fdc7c3824b1d45308e1fd90e296c31854319865296bb090c75b4b5b8c7217e2548c3d517a524d630f87e8920720fc468853a90f318d416547598d561d3436d464b8eb21b5a1a5c34b20d1134e32f86670e3d127e08280ff16b90d5e5ee810116b50b0672e8e1f043638ea158c6151a0d0a8602182a1243907be3e08735241100d601a90ac80a7014c2709106839b149478091d0834700fc8a6405181ce144417f40458a2a1d3c05e849f008a134c6f34045893e145405e874b0ea6145c3998a91039a00ac02280511bb2068c0f740519bd219d402881ef9bc611c43288de480a31ab4453907f08be005c6ee90bb050e0ac481e87cb1bc9011624f8515017a1d2c0e68de90cea2a4428b8733008a378c0d1907f1bb201446ee4045893e145405e874b039a37a433a8a910e661a640228dd900a2014c6ee81ef0ca237943e586c111fe436422a8903232615646ed8deb06ba050a0f7c49f0a2a02f4548851703562bfc1608aaa808b127c28a80bd0e9607346f486751522145c39981ef008a37741578ac2808b083c02c804483df127c28a80bd0e9607346f48a910a2e2aac58882b92045073628b81cd00b6479a0e6c9350a2e35b428a80bd093e2a443a7874b0e6607340f78037087e1a3c32586731d7a3ac475087c10d32083c8ad83568c9735b401b843f0d1e424433a88791d1245ec10783570c963a5a43cc6751ada086c5b08e9b0d360d5c06e88ff0d861f2c43c4b618d3211c443cc037087e1a3c3288e9d1d720d5c325c7c122b507be73a8e7908e239dc84881ef0c9639bc3f28e7b048a1f6c3e08c34839b145405e851709e61ccc5b0821b0cf221e434d80510d8a39e44808245211e073243cc67904363a8474d82450d3221e40e64b618a2a145c5b090911d292d86399867518463a6c73a805180a22d82611c6750a2e1ccc34c8c231ce239bc10780350d8a23fc86c865121aa39dc4818e6c98471a6433a85170e66014c5b08e89006a1944611918b1d39308e32890d51d3a240c7414b61841e0a1c02249358a2e3b7a0e6cc2316c230940e690d7095618341e5802f126a12ea688c2451d212a463a98ddf09a7145c040449f8a2a02f43a787530a2e1ccc5488ea71a22127c75186ad114e117c00b806b21763a1481e81531d49127e269849e9523145405e874f0a2e346468e8e93044e2a42749c5170a2a1d3c05e8d191a3a3a4c05e8e9f041a2a4268ec4751d69346628a80bd0e9e145c8128ead0d5a229c22f8017001e18cc85d8d191a3a40ea81ec64b0af1346623e8d190b8210f268cc6331a3240ee21e843f0a923abe3478f449d5b3abc328847d1d59409628a874b0a2e13cc5558b131622295c25590250df22c741a88aff05830b0454850258c1a12fc7e4c8bd108a123a749c515017a1d3c3a587530a2e41fc7e48e93204a1944756847d1521409628b85150ea61d2c3a780bd1f923a4c23a8a909d273aec7498ea6a0472bfc37c835116393ad623986511d693a4e54382451d253f267e48ea704323a4e8488e929f930884113849fa1223a2a158c20f0d361b0c47f80dd093e0ac46ec81a31bc51e8e3d18b530df22c9a3d1c6f50de62caa34ec55d0d3a1e8a7e0cab7153a0b0458540458d360112144c3f107860b942088289113d3ee608082dd137930760638c1c9f5b0ffc3f74fab824243341b78c2c8fbf0f7482887de8b13162475f4fa9895e136a7d3c26303e13e761028e2a89ff2c6427f8b269eff3dfc7118e49040a38c27bfcf9d043a08447bf4f9d9f3a081c7ea45058a0a2c427cfce5f0fb639827cbc17920ce191a7c1c3db0fcd3de630b818a9e8b18442e090429e7b2e146b581949e6f146c6b582489e0b0f6c4a74dd58c0629943018dd50ffa298a6ebc6a708bd37563018dd71baa1c3453285fb231e200452a4eef818e3b0a43ec0c710f935861e5817a9437286c6b0456b8c5e15aa232c05308c93bb61e59214868f01ac1a34eeb877a003437683b104f13b8e13f904492230164488431d879e0c72770c06b22dd3b5e6e58ffd1c7608547e34dc58436080c7ec4dc39b86371276ac32523360c8a112c2250446085c7104ed39c72081c7e24e8f8d1e110a739c3f1049139ae03491209b6b36d45364e57802e003c05b4d81807a10fa417c4d9105d16e62dc8d809c5b16342c84df98442081c7ec4dcb9b9639741078e2c8be717cc2f485569bef0ecc1d583249be7080c10c8e2a9b9f06fc6e74df18c461fb26ebc6010c06299a3d0c3df0f41375630185ff14b12e3e03a81608e5305bc39449b5971e26d26e9c3c702f9373e0e18274992717fc2fe8c928e431a248b187209b9b1a0c34383249b9708341138fdc9b931a142204dc787c2482c3f64dc59f163f1c1038e3a971f2e3c6e2820f044a38a26e2cb8f1c5e082c72343378cc60cda6e1cdc31c5a080c70f4dc3843208347bd4dbd9b7a29aa6dfd091065136f6524848f14ed36ee176840506bd072e32f81ca9b6b2afc38c8aca96ef180430185ff16ed1b262dd86c89b670ca419383dd03bd) (ReplayFast.packedGroup 6 0x482a243c015207111fe00a9160887300548644217802a431a0e1c0150ce1008600a802080ab015441341c196ea1fa200fc04300f5005600f909b002a25920dfcca1036d007e332894a802b424c00a82171b9e007c49f81c1037e11fc4a583870872070c1cc839707c20b6a10bc015090e1d52105c20b042e3852335c63308cd199600a8487838606fc00f83d704ea1bb40069066838b471c0e28fe3040e398a0e2c221041238c205fc3e10f29006e050892b091d005605f872b017e071433786650382005400d81bf0cd6107c20e906705a201e438e8487001626c44d486f3135d19ae0e2893a817f02fc337866b0e6124ee51e89f713fe1fc44fd47559f66252a05fc1c51f6602fc16b894a846f184483440bf838a25b405f8f7f129502fe4a28941045a0ad420e80bf127621f44ac41c5927e08dc0e2861519ce070400a801b037e25a43f5875500f22f424b4c93f046e34244b441c5927e08dc68481c5132a06dc16f840720b9071611b893f0386071473784171f2d39be11b899520ba39bc0db4237883a0f9411b82d89cdf101c16c907b0e1e41d2673c41f19ce41444b48e6f20020e5c20082d89cdf339c828841f20fa06da673c41f12d2339c714c72b05b1339e673907a92d325a4737894a887307040df8ed91c523f0a041c5490872020a716d1ed1c5903ce17980f2a1bf1a4c0d150dd8c1612ac2f144c5811e131485d50d78c6e06ba86ac2d320b537c61f38df0a0d3171c83450cf899a130c2a085f8a18b004c00781448d471a8c34391f8a08b21a413b4f158fe22faa722cf1502963912186c0bf061938a615a8e28a083167c8204bcf87ea2f3a7e9c6091fa505fe306817e9a63041c69849b782de26da15dc2bb1839377e3088ddea04b07148224f3f8b823cfa5dbc3d7176d3b4e1fc8ed28f231a0c3c844cb89964092245c48b1ad9093e1e4824e903b0fcc40e418982da06220cdc171033534ee0e28d3a90ff0f7c43f4c3f86f630fa14dc40b0535097e0b6825e90b30fd442c50bf8c7241543f750b1953e1ff454e50ad8c72428e1ed83ff1d051ce611887389b9f0f946e7509d88120efa714c1c1037e080e76c8203043238a284dc7ff12d1373e3878dcea0f7070c0df83e50e1e09ea83ad0db19cd342620b8d0920b939f607f8e7c9f973c1c1cb4fb392da3dfe3fa896880a713840294e998a4a09ba744c2b9082102fe0b780be979f04b45e74e6f8ffe2592687c61f1a1d39b615c831c9bbf18cc2e086529a1703d47a24a45824229062db8fb8947b28f452287ff148128f63fa87f9147921961ef8f78817f102c82e40b788222004432407d8c4639ba00fc3ff002a070c00d81c5003e01f41ed9051077e003402486ed218202fa03ec07d0386006c0e2841b1a1501f605b81c1037e24fc493849d002a006c03e4d0b877e05b46858048816f39b47bf841b12820f6400a801f127e3a2405b8dde9d1307040df824b048e426a6efc1c1037e377c1228ed904163a226efc1c1037e3a646ef82071d153dfe0e181c520f60efa736c00d1efe417271fce6d20ea3f2c1038e3e9ef73dec1078fb29eff424c49f841b037e0704493866f0cca3dfc3a4871ca137385c76c82111ee5426676c8fc39c6a081c7e15093802a006c03c507b802a006c00f816d016e012283ac219040638ca675cceb170941be2d28e9ea0db14443294d2f87ca34ba834c5170ca5339e00a801f016e07b4673506787fe4172828c16d07ce4172699c2e51a6535361b68d4c85eb1004118816d07c60efc17982f520a202a405780209e2713e479a47a38f462ab455b86f115753bee7898e0d1eae055c77d4f13a0ce38040a88f12a0cf05340a58e42917722ec4474ca581723292830ca7909ee29da05cc017001e02e282fc2dd1709412e09683710f360fd48254bcf8b462f3a82bc7d50c0e226282ac7a90f4a19c2828c2310566416c7ba8272a09f16dc1c48fb89f5b18d47d6458f8b1e155a616cc2d032941361f087e8a08f40fc8434eef8c6a1854741c4c10fdd2e06777908684df18240838e8283bb048c5c040298052081c02581dd0ac5097612e826f077d411635287690ce1141e87681b4866311b428390eb220d021e04383312409130635584c0a0871b843568670a083149431385689e7f18cc79f48478c56211c323503d85b61eba81dc03d105e110c34787eca04b1b8c04784b28ccf118c33384b280a711b48728052a04715348dc4ff7806e10f27e9c10102f13e5e68483be82ff0f4c050817e97b71a9489a449f893e0e141be8bec893f2f6c1c48bde86af127c1ab4f758d1a07aa053c0a700913cde009913e916f234445b4bd587f22f52769c38d21493b2e1e789bc97ab0e348914927924e2f5410b821b04063f4a5eacecb040a2f526f9c0011be63b4a780c41f17a13b7e10c8203043638ba76ccf751f0a083470c4ecb9f8608247f745658a4a04042b288e0906720cc7394dd98b6637620bec3cf048e05f219ac3cf06693af637a855498470b446114eb982ae3bf2282c6031d4513fe27f85030a093ad64de81010a153ab62068bf49d4f031c76548f3902a23cc3234ea5820a3eaa751c64720ce3bb2750c3f71e6d3a7e0928fb89d3b0ddc0e482e51a493a6e1c68a909d2f03fc0af4e95a10e12ac06384f71d853a4e38690da9a6318246984e9187ca1c3c3f34e8587ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e644a3856707de237445184110fea0ae44b79001128525de70a84cb899625ac2a38427133225dc3fa89a710f2253c687859d07ce0f843b7872312e22644393843904de26724bbc4cb12d61ffc4d144cb92d6272c26589cd13021fd451190db0e1a1ffc50f497582ea06ba265c9cb12d618c44e685bd09961ffc4b344cb9f2e14546ef895d0996253c1f383e112ea04147d58f0712ed27360ba8dc69397151c4aa49ab8c6a1cac4e5865309e62dd24c7c16d035d25ce86185688b43117c230865f001e10fa2a3cda912ce151c25e85a112a2263c4b98dde931f38542da895c92e7230c3d48723081618d43958f071fd206a40b784b50c2214a42fc90bb0022007404a897308fe3d124b9c74f0ea61d2c25a84bd0226474c8488bb9124e01144b980a11355168639584bd0b41151e39584bd0a8e168246cc72708bd16864a8898f127a256c4a384f516e9151e2a38eef097a230c0d487991d7e257c2138423084a25444ae895b127218142d0862d02ce159c6d688d88a8f18d477784bd0c22194c27989cd118606a475f895f12a2109c211842512b624e431685ad02ce18342738dad0a8d273677786350c22194c279872b131e352c4cf8a1d16ea27326a5c6350e563bbc308865309e6263c6a58dd31349352e6a5893c9f67256c5ba89469dbb10f421d800f1db938560d48e149ddf3bbc74184cb20021cac7d9498f87de0fc44c74fb392d6251c4a18e6d87120fbc7364eef9dde24e2228c9a908a13bbe777859d035224f47cbcdcf12bd3dfe01e8f789ef722fc4664eef8b82167470a8e830b8212d41b084cb92d61fd44b743618c2e05b4319834d21b61bec39386710cca1d8c26584b306c201f2741cda912cd385670a89389ba728845ba89d29b9f18bc46290c31ce5371e0c691f69b531ffc4b54b75818e2dd26b4c81509cd28d61db83b1127513a6204893a897b13a451a8d6909d214442798da912aa12f43fc896e897b185469781a9128624e405086f50c1a12f445e88451ba513a62748dc71b9e3a0c68e89a70352263276cc94f13453a0e6e78dc71b52103427481751db2269c30a8e829db3373c6e3863712de18543294e83a1ae194a6e7cda90b3a171c70a8dce9cdf1de41374e15884e2574481c6090202240c5e64dcf89d224f40d489389b8f36a43fa896a9b5325340d58d689ae726a446b85689ad313a449e4d098c1e109c08089030599279e0d581ad12e1278e10b894c89d3278c4f38423084a3474279851112aa256c31884e9128e102449d83e707ca139c49c89431b522302673c3e712752dd621184250c62420c0cb4a358a2e259a4f1c9e30a2e1444279896f16ea282c50986310ff228d44f64b7593c6145c28884f312de2dd4318895a96eb2dd467349e392de279c4f18d090c224552684c7d502d2109c2128d691a1228944c28607059a20ec4708631143934263ea8d091306183c68c8a2a9a1318bc0b48427084a169482b8d089ad3185c8aa49e580c247824f1c9e70c66194c30b85fb1bbe15644b789e50c62260450c8a2113c604042db837b0242417a4f2c7d502d2109c21288e10bc620ec42890cd1e0e25dc16689e49a9718bc73985af109641944624d1982d2109c212862f0b5e2264684c8d71189278e50e8f0713c5339e3ea8169084e109430588e1116612e437889f9146b06b451a4b758ff2259a5b9c61320d928d651a860f0c1625f251ac7d502d2109c21288e3102a256c211842509cd27ce3cd83f5025a09b24f3c5c70b8a167421389e7066627cc31788c511ba21447398a3516e6085c5ba89790c123326080853a96eb18bc46288dd10a20f9c49d83eb04912dce51a85c50b8e279c19989f30b3a18bc46288dd10a239cc10b89f0946b17142e389e7066627cc2ce862f118a23744288e73146a2dcc51689f10c1e06b44c14b7382d2109c21290570c1228040d6898c946b18bc46288dd10a205a44d483a5049127ce2ce8427144a28cc4f98a350eea181c29c49f396ea18143048a0f130a0f9c0d689f3129e1ffc51849e78b8e17142ce884911ae2dcc2e988c5144a181c30489e714692dce2e385c516e618c43178a1c96e7235c424859d02d223145128a3316e628d45ba88d3108a085c4f98bcd13cf43344c289e7196f0f9c635c40512752dd62ce84270a7214ec3b78101069a26125b9c427084a1f543ba8cb711c923162138423024615a2274c631018e108c21284f309d22314428908696d70f5487f4029867600a251ec1811a9604624ffcd191ef527ee06881a493ef1e8408883df1992096c19149dd961a1fcc58749b196122d3c3fa8b4c935f146c4ee8d32935310942138898900f0dbc1b98c668f231a0c352876106aa1e4440387950726265630d894a92db18544b687eb0fca0eac1f0868f222a0aa24b6c4cf1b4525a61ff83db0c3e0052222c03f088925964b280ff020a2dca4b2cb6b020231aa3bfc3010efd156e3af87b50ab51dfe3bf81d0802b00547414959802a428a4a5c0152159251600a90be92830054821493f802a4152260c015098124ee00a8eee85eb005417a4313802a0c4a495c0151b8d20ae00a882a91f700546b94827802a23ea3cec0151ad104c600a81308eab00543ce40d1802a034239fc0150e7d1c7600a90488b2f00542cb4343802a0d0a37ec015242519c600a920c8cdf005437e4665802a) (ReplayFast.packedGroup 6 0x231413780290cb6180c21287fd127a256c7c186ed097222cc45f894292b719844a8865f118a0f6c47d865b0ffa28a4332810713b5254632d89510fe61ff452149518cb6291c3fb8a3e84df09bc4ad494d9446196c3f98a2084df196c27e84f7127a09bc4b587f312dd2526366875a84df198432f88c50052109c1ed8f0511a623ec3b78665141a09bc4eb493d918a196c51f8a130fe6290c1ed861f0e261faa469c7071f052316469865b118a27f44f787f3140200a43938723127a186c21c88f31d0a343c37689b90aaa27b249ec65b118a234c4fe89ef0fe628044f889510cb618a40148603020e159c4ea84f707c2253c4f648f38c3610e43f248d38cb620044b547359f9212e2228c02902ce196c30189a91182230c3cc84510c8a24f439a406788ce42e403381b48a77421c06388f2820f196c0148cf1020e20fc468853a8a57186c3f487e5075a1c4c380873f0a561d5205bc0b711a62114678453f8a5a1db219ec2e506e20cf205bc029084e041c29f4029805202dc4b148f3a10213c237ec63b0dfa0692265c2350466202a05bc4cb016e16ec4c544cb816e23cc4a484cb12991cd62d48a1c899725742cf42c987ce1cd416484cb00f92576311894b005206fa4a8c9fd0b6227c24a6ca2d0b62291a4a4c0b711e616ec2d48a4712ba28ca4a3c5b30b7628aa479c7f312d5167e2cf8a330b6228922cfc5a70b3e28aa29dc4270bfa14ea39ac041233640cc6f841118222337487987a08c0b26fc0af44cb905e37c205bc8f3099600a439a8947147628bc0148623129627d451c80b70ffe28da05bc0290c46252c4fa83e7084e253c4bd86fb0e5618144e1834d1e0e289c4e783c50ede27a415c853906ea234c45180b6928f132c4798735129a2544523862307ce252c4fe895f145617f465089a50c56200c4a48a15128e28824afc95d11e525464a684cb11e61cd44a8896f12bb18744a586fb1189254626588f30e6a25bc4a6880111e6109c311834d129632843b788c513e2264c39585fd0a722724466903f210e27ba37dd0db069a1bec39384388223188c294878b0222170c2ab494d8996257a39ac735146600a43f98a2e8e6b196c39a862b0faa18040b489a910921fcc78390cd13d5251e27b85669287287c49ec423084a04ce31484e6821314bc099810922e924e631c896891e700a44c389470052261c4c08629099626142138423084a18e447983ff13161fbc3f987fd0f521e944c689890ce20f6c4b488e50fce25f44c1876f09ee14e47bd84e691e700a44c385fb0c0225644c64605805223cc5138605142123ce2fe85ff141923164628803100228fa2b3c423084a23cc27344cb8996196c2b38123127a260c4a1893912f1250e49e89430cb524f632d8567127a048c4a64949929e28fa49ec1231279159e32d84cb0ace25244a8893d834e24f24a8c4cb0cb6159c4a4894d92a225344008ca1134925464b787fb129925262b389831272251e4bc89439002262a49cc9710c7a262c47287f31319239630d8958916f18f44b445678846109c313856911ba21440b48dcf032a0e942b385ff0c0222dc4bc897d131a3c144c487fd131522de45b8a0113da0f9c4a788c593fa1ff44fc48b787b225544b7894f12ce1ff44b5465987ce188c81d807d0082046c221868b1be1160e01489a109ee266a265c4cb1272160c32c8735927a196c3fd81a71299196e01489628cb3269c0148a3b034e28044008a468c13079c0b245838b0617f43138427069a32843b78539066623c4323899b09fa13dc4d18e931331160e0148ca11341132e0148427084a05a43178123118a23748328851032a0e9447285fd12c512f621384250b050d3e5118f05141500a6265894d035a3eb43cc8217005212f40d5834f133e265c4f389a70b5a059c30787d508a218b44cd4451884e108c228434f842e25bc014834f12bd16561688e9a869f3eb43cc862f0faa05a42138423084a048c2b888d71132183c49c417f8eea05fa014c34f0b2a183401485c10b3a132c213895d020214ec4698845059a278c4b74595869e00a42e0859d084e25544ae8609020214ec4698845059a3b2c4b781ed1285160e30284bb116e14ea1a7c939035a132c4a64029899625340148f07035625cc25e834f12a213d44ad434f92ce1cac49e894907ea3eca014c029035626640d6897d097a280c1a782171e0e285c50a89e11a121fc41fa8a0d142618444d58a0a869f16f450a4029897a18cc16586130ca600a42c184cf069d160e50385bd147d0d3e1a88946805318cc309865305960d3c014448b895e070a1a7c52912ee130c267834f0bf2002c6e0873512cd00a631986130ca612f4211802909163eb42c180811ca1122e4bb848b19fa476a014c6330c26194c0d684bd005225dc2ca90b90cb5165625e8633035a184c4c8897720fe06ac2ca8ed300d641dc32c4991822e19624bbc4231b56476a32dc5950b261ac42318019001e045432cc9771a92476a014c52f0c66184c32981ad097a196c32c842309a2133c07390fb12ee39fc7848f2b1e3a092c83f85850b063c2c77e80291e5d25de49c810112b925ce26589e3128f25bc3f8896a8acf109c2118d728a8f25cc0ca44cb897a25444b585bd1d06132c2a3887912a9132e4bb84cb0352256c4b584270846170449c895f078e0e2431688c30e56)) (q (ReplayFast.packedGroup 6 0x1a34139470f930e3c1c4ce870f1d2225ec099876f1306267c5868a5515d62c144d0c33d15ad267e4008b3f15f629946a68ae6933b27744cdc8010ff62d524cccc990fe6325a4cbcbab0fe62eb24c9c5bb0c8d264662487f3188d263663387f318d1262e17280ff1a79262639387230385261e4c38b0b0ffa2c324c3c80110062d424c2c547160506f625580c70379226e44d880110061fec671489b91361ff43fb8caa9137329c3f98ca88e2b1c5444d49839d221c8c39386649257187c49543658f5a0d924c0c0e704ed257e877895e92ff02cc822495f92be2cfa4becd5312dd25e60b88c32812f025c056802081c7038c52e80ff15bd25de4bb84fd09ee2c9a4bbcb330a062c7a4b9c62b0c5229e24b8c4a70d0a110a4b7c231213925ae03781fb0cbe110a4b3c3891af51b9e3738d36900f25ac4038967190525ae403896a827b04f409a802092d70e241be8c6486d313941b44967870a318a37fc40b0dfe1c2c4a24963964213dc596495f96aa1dec573495d8fea2a124adc5b30b762cfa403c37b100d1c5e0eb88e7121d0da617683688e0b1c5c38281c2812f025c01049558eea14f24a8c40713f5025e882809690170074297880a929b004408c807c815f02a405749478b7616cc665494394c61ff4532493d86f2361a471c8e316aa1ff45a948e38fee1fcc5a848d795061ff454048c5918a2f0c3fe8bc0918b1fdc3f98bbe91670064007811885671e6422840ed81da0aca057c0af00411b763b386dc901f1c5438181c28f0f02e48844759807a4432014c73500511d5e12a8261077d1ce60408bd083c300fc0f0465d8e7e230a014c0290cb91cd6014880e82833ec40a046d58c62191219fc3f306de0b9419f465b85ae2f4a322c3f5024219060808f3c8be70b4c39c45e5823a0fcc69945b1816a25fa2d3c4290b9e17ca2cfc8612079160e6b58eec8acf18c466645398242211a25ec75721b512e65ea8e6b1da510963118e74884712f45a384b9168a1cac5658423056a14e458387f507de160c5a48ab3078a159c2128a5e8acf14e4583858315660f145a387f5169212f425c8b450e562b2c1f78423056a18d42b383ab07c21fbc57087590e4e1c8c1bf88f30822347c59c4539897a12e45a2872b1596108c15a82d7165e2acc60e853889732d1c25e87f10ffe2d2410b8b06884712f42118ab30b062c1c0d684b914bd160e5a384bd0fea1ffc5a49001168912e613f8b47097a18d47d682170d562d240d5860f0fe229f45a28b2f01b6421c0638849107a146c1668ae116723a6c11b885715323fa404086d501c1108e5a384bd0846297c0d68b070fea0fbc1e282b91692109665083e714fa31ac57a83750849108e5a383cf09722c1c3fa87ff07de0ae45a48b450ace0f8457087270e460dfc18e841116462284386883d11e6108a2b3c4bd168e1fd45a486150ffe2d144a787eb16461bb400d42819092212c404888b0501151e31885468a770f9449d4425884a1042260c66f0eb512e626084b88a7306ac53e44c1835612f65a18539097a2d2429d81ed16462d0c2608dd514be0ffc5a387fd168a39d47488b2f0bca186c31484f70fde2ce435587230b6219947518ae08a8f031c84390811e2514ee5a18ab30a722d0c2608dd514be12f45a48b470ffa2d147828b23165e123c2aa84f70c5220f437688f1231e191c30d8d7889832d0c2608539960e20045a344c1968612f45a48ca114fa18ac5978b470ffa2d147828b230982421c3958aca898313dc2ff903f11de1b2432344bd96861fcc5a344b994fa2cbc0a28a9888a3350c8664145845a0adc43e40ed81da01a40a24427975e226c355811f0fbe0bb46674425913e40fc8438b2e884733c459c40678d62019a1a7c4c112821642083c639020d04ce31c85290c361f943f58787020f0eac1d89219128902de347843a805325ac32d87fd084a02dc462842708460ffc083863d118623943cc86ab08a204cc25c894503861d8450e8d7f11ae20f44b384250fb223140148e911382123c1a744b98e46287a099c425118a18f447284510052196c30186290266159a228c9470cb504ce21288c5116e196c27b8954820f041c46283ff0cb61ff421283db016e00a430189a31db21c9c391899904de25144cd85830b3e04ca083c8c507fe196c3fe80b708a22514391872d143e041c4e844518cb618ac3fe8425118a00a4301845114623c143938723141e09bc50e84f70b3e159a228c65b0052180c68c865b0b4e0e94091865b0c56109c2118546884b25bc46283ff0cb625444a680b70fe61c8c395894513a6041c32d894d0c521f543f98a3308a22692083c65b0c52108c212853a816f196c08385bb016d09be1ed88fa816f196c08386450cc2197c46280290c06109413783db11f628ac05b8f830dda1c5438989c70e6a285205bc0290cb6180c3b78665016e277a137c65b020e191432080290c06059c2138423084a291c4a687d51ad2238a083c26f020e253432d86290052180c2b34107897209bc330865f118a00a432d860307b6234c47d876f0cca041c50c81338c52159a083c65b0052180c2138423084a14e446688bf020e04cc4ec44b98cc2197c462895107b623ec25c8a2b097a3e0c332810713bd12f633089510cbe23141ed88fb097228ac13780290e2a1c4c4e38a150142040425e44b992a2) (ReplayFast.packedGroup 6 0x18a427b898b0c8e23bc47888bf110e20f44218dbd091e030c5298a510bca06d24cccf0700722ae45538ab1149a1ff419e8ab7011e2a922ddc92f132e262c40f81a7132a13dc2dd4997966e1fcc59a499594ce1fcc53245bb8142123c420883d117223c44ca86470b762d546ed8b34932b177431484bf03b22cda497cab90fe62aea47cc12106f630b2449c6ed11f121b624780a11825094e1e886f90faa123c050883b108224bc449886d04a5262e3158e9493130ddc30449838c46252a4a3c5fb12962dda47cc76f1f05214e38588528dd71bac2594135826a164245ac3851d2d228e531848f156d0d9e1b38a4e8dd71bac1df489b8b6616ec62e8b7d185e0cd466b430f87c60c3a42cc7d521b9021e0128086908713dc4e847d78796262a3cec38b13551db61dc89f68e1f0fe45b5461b91361f5a2c1c039084515561688cae85130db4144453987ce1e720f1c8010ff6331a047c72307c2044433285e70fce1c1c338893f0ed900fe047803f10022ca2047c08f09ee00fc4008b34807f00fc047411187c219943f440c18182325427b8c9a818313f42818c90811f023c06088010ff6318478380c110062004047870f172e315462f8c4107e217fc0908c59108e16cc62e861b02661bec74286ed16d2155460b40c1811e1c3c6218b950bfe3c1c61c83f50242211c2dd8c46811f1c3c04780c10ff62a1478387fb1002331c6478cd30c56078c86640c19006200406081110a52186c09990d30a721c8c3838107131219a447d45398c563c1c31c8cc5191a31dc2288799037a3342088c0c11e0e0fbc4e081110b66251c65f908703c7031c426881513a1044631588470c8e04844779047191103065df8bb30bfe210c0608d8d0c361bec0998e8516b21bb400d8b9081833c1c5d083730c8e03045dd86fb21a62d647518b9a81830fbc47888f9107a228c5e68b5912f62e441e28e88811f023c6c9870f132e26641fb8f0717ea044409088470b76327c64e862b1e0e0444866884b1116212445a8639037a1e6442c898d0f4202640604111990a1fcc641408f9e0e260c1fb808f03c6325c63c85bb0242268c423408f9e0e18e44c183f70e1e17fc2c1816d0c460d3486d86890222265429c872313121bec40587630966023c4a64539994e2be42dd8538932b1ff42a38c9c82230d3486d86891e0e04443c18c9f1312211c0908c830ffa32022c1cf070c5626542dd8c9f19062dc486990cd0b06319a4cac5ff1e0e0fdc31588470c8e0484477903f1329260e3878ba51e0e2e741f985ff175616ec3fe837b175242cc1a690db12f61a245c68989045a260c3c1864717320e4c3a588ef05ca0f246cf8da11125269e11982350965268e3018c930df62dba4cacb9d210e31ea4c1c6290c562e9a4b5c8011006317a340c5ff0d0115d62ba8c468e1f1c3c4ce4715994206e2387cca117e91a060508dd88aeb1ff4622442f87c21e243f343098d763b8a0f1cc950ffa325a0dfc1bf0371076658f86f9155d00fe58084f7160500ee0f1803f007601f201cc0390e563c1c31f80a303b21c3c01c82d107f608c4184871511c50766387803905a20f5c1fd8d14827f003409f8eea827316c406387f3166d00e62ba863f007204e42948639036206243d041398e1e076416b83d702722f4a01cc70f03b215d401c842f04c900e601c8bf70e1e076416b857504ca10d44e7451995f61fcc57e409795a21fcc56940398e1e0764340863f034e0b5c1eb86ff04ca025c01c85190eb51a06783870f03b20b5c1eb8d168b632b440638b348aeb0764387863904ca1c2c1ff87ef1e0e0b5c1eb8bd30c7e256c0fc8395175e075c13b896b036216c40c486810aea26a40d9496b8e1e076416b863904ca1c2c1eb8bd31e0e0e540eb8277175e07e44ad83ff0fde18fc0d381b312d617442c086cd036a1d6c5fb8b5692d726a46e186cd010106ce0d98a9e903f2a0c3f98a8489ff2cd45968af114b60cf456e41f99e0e3fa20ecc70f11c6265447181ed03b23c1c3cf918d103e07e4007806912d5076631f80a30e1e076478389c683b318fc051870f082e107c47181ed03b214744bb90b109fe268c24e89a6922f00dc22148ed84aa075c88b47dd91da1cc218cd091063209d2187c0d3016a260a0e0d0db0c460702132c723139504e67838394812f0f5c31d83fd124a069400e8d170272025c05987dc83b30f5c1328255061e463c3f383bf03b2075448b430f84ca09541878cf48383070440749d18c523cd24e7c1a707fa18ec0b783d71e0e1fbc3d287a9138e345c38e8723221e075c4e549c39b8a270a187c30f0fcd0c261eb830908411a061eb83ff17a61c8c4a286810d0e1a0c1ca8da5030200e24e3c3d707fe10844e38395046a2d8a4e5c3ff128927262dd85b3197d270e7e282091ff523b611a88ec8a430fe485444ff8c7e148427f89c2938f047c8ce49c38dae268a17ac2d1184607cc17a413f8dda04fa4e0c5ff0bfa32fa4dfc6031bb11a063408cf69373129c342891e8a5b14b40c349ab86f60e145ec413597e6164a079c0af030204d407949a993fe3e2c7e382091ff9007600e80131a6a1bf24d3c001134e390c1038fce934f08747ce49a5806e3a3a4d1c001133f267c10f82051fb1267e80482091f9d0c3e18783be853f05c414f420f9c7238ac1078e58930709cc0d1827984f2))) (q (q (ReplayFast.packedGroup 6 0x18442ab472990a2216238fc73f028d1bee37688948dcb1e0c338468d9b4642dc3ad43618df60d822ffc0a117e2123a2fdc60d0dea028424788551cf114e60b683e312dd078e0f1826f117d109686d897b0c461c8c1f3816d080a10bc39589be83c709bc17581e3160109be12e82eb007e18fc0d384230aca1094137853921a6196229cca7715de2ca46768ada84df1b94137425d97ea09661758a59129a16a401f82eb0aca14e406685fb0c7a230c35588e502de0f6c1ff863f0b96215c66787af0ec21da47c183bf0e3e08c412c825d1fd2247c4d48bfd0ffa2fea2fdc63d12b217ec47283330bfe272442086270a36141441f8cb911a21ff444d8cbc8ccb048c2444539807e03342b2872707b614e4312c843118514e646187230a721cfa2ffccc30ffa33022ddcef7051d15961758b290fe62caa281c381091113de1b784898b76146a16ec2dd0a3511362ea881a889719fc3bf442f8e4622ea137c72b04dd109e3d3873f0ce210ba199c3e10e520e3446186e90f561cfc332842f0d1a239a014c44b089a00a216ec0ff070a0b7217ac3c507de3a22175c2f505d6328446942eb97ea0bd40d382eb0ffa140c01f82f511a613dc19980bd0c7a239431f8cd50b96122421342eb807e0bd446984f7066602f431e88e505d6250a213c51d1d650bae31f85cb05d6108c31385ff167a2adc45180a1107620fc68d8564866718f447285ff0b06189c2d484270a061ff4323894311e20ccc45c8b3e884f250c2c185a90c7a23942c188c307fa05bc59e8b510a4a39bc2138ae485eb13dc06688d303d2235c01f84230b5217fc31189590c4a25dc32388ef207e436c1a686890246211c1fb83f503260bd43fe91a9084616a431189590c4a191c477903f21b60d3434483e712b605b469d896e92b716c40c942f58186436c1a6868915f22b3c17a91a891a713dc47146299096222c30445bb81fe0b7227bc62909ee16ec45fc63f037d18a627b899d0b771c9c461803f0c5216ec1ed88438f5e1c8c39588c3081605bc3b087691d22256c1df465b87a61be4116886c8b7718a44a685a90c4e069c2ff89c70c8e23bc45f888711a60f5446187990e56265c04b85bb1086196c06181b306d606d408e86090a31234e2d485ff0c4e271c32388f1107a234c4e7cae90fe62b9a314c8c30e461cfc29c872b0c520f541c6865b0b7518a64a685a90bfe189c4e3864711de22fc0d3872b118618a442180c3036a0d544b185bb8bfe16ec04b496387ae196a4a6c03f084513de31f81b7139e1cac06686230e4613dc45dc727022113de27b80cd007e108c2ff826f14e216a43138a8314de29b483082e507e6191c45d8c3e89ef03344bd803f084617fc091894d21a61b944e984f712c62cd45e78af0929b048c2ff826f13a613dc56e8b3519da2bc2137d0db0e4625ec1ec816d07fe1c9c0cd826f0ce2253429049cf8e56207c4e7803f13a2108a4e9c5a90c4e191c42388ef07ee40fc6da49d18b5217fc4e3884707ee025a4e7c03f0846048c40f49c789ee265a4e0c827031526fe393819b11f619c4854894d819e253411d49ab824a268e0f38f4a849b0adc12646298c52141463987f318e9159646881670ac92666092879b1a6503b620580ed0369264e1ee87289317167c4adc54f047620b40da494b823e1cc43578ed2928f0e344184425884a06c243dc125024629c2372d0db02da0f5416d8e9b0dca1d3415641d587ba1ca4119840505da05bc43d81d703aa1cfc09883690369234e776899491731494664489b8ef23512449c6ab0b3d0ebe1dc83af064d200e14f8118818316a4686403f807e030459387fd165118ee5d887fd17650306060803f12ed030601f863f018206fc30d453d8d1604ca060c03f018218ec47181a7118623943d485ff128626644ad80a10a7a2cf43fe8b3e807f1cac01f46d98a462382340c37b07920b940828c2a8a731a2c3478f82818300e401f863f0c72102439587ef0e5a1cbc340861b0a720302340c03f0e5618fc4718643930606c2300ca49014229aa156c62321b6134c08840c1855a03045df880117510ab640187fd193a308475e8b70818318ac78380c1107640fc8668c8110023232060cf07055a18ac2ff80c110022dfc2478c30818336c40608992855b18ac15687fd0c850ab631588ef0c0240fc5b882ad16d9127e24f8381225d190e477903f219a2be2300c8ef11e240fc41e90cd091e307a2f2c2e30db10a3e1f981e7051d175e4bc8020807f00fc2eb863907fe3c1c3f787a90bca315461e87fd0fe6314c62b8723011e239429c8c3718a20cf45b245e58c7200fc2eb85ff0bca252c47286230c0200e444d83670c861a0429e8c5b0ffa3172340cb670ffa2da2321c503159d18062f2803f0c720ffc3f787a90e46099423f88d28bcb025c2ebc03f0bca175c2fd85d30bfe1804321894b128e069c5da8b811975179601f85e50d01210663887fd18dd1a0631c83ff0fde1ea47838b2915de1ff43f98b2716561c8c04788e50a722b6c590833d14b117962f2803e8a7b04044df8fd30bba176c420883f1172234429e462996f61fcc5bc45e58c720ffc3f787a90f323c1c01c85bb12962394311895b133217944a1897701420cd42478b3d108220fc3408101117223442ee85db0a7b12fc449853c8bcb18e4472895b1296188c01c808f09fe) (ReplayFast.packedGroup 6 0x5122d3d0d304823352203c63f007e06c40db88e305f205141ea83fb080e108225cc4090eaa0a7443041379e6e04da203c3d521820d3418d830f89b201f2181c2c705862aa217bc1f10a9a0ca2155c46f203104262f3902c81db08c418740879c1e3b340438e86807f0be40a2872b01da00fc2ac82f9028a0aac1ea840702de230c14e8108855718fc30d8303050503b607681a7130d03b65fa803f0ab20be40a2840702de0f5407688c305560426397859e81db0f5417c81451d3600fc2ac88c3036a03b43978857218a26dc89d81df0656434486988e281db0ee417680ec807f00fc068c2f90e56051201fc94d11c622dc17c81450c7e108c01f81b9080e042405880d101561bf212cc7290331078e75c8e0e828b051417b8259019e078c1fb85b90b4e15941ea838d07f20bb409185a90ab218fc25c87990f561e9c13685d5108e13cc471866f12c603540d88c150c4221fc26d44b99d360e3417683f907aa1fbc5ea84b90be23cdc30c45a786d2169a2dcc14504b2033c17b85b90c7e15940f1863b0ab2050c09185a90ba210a42e7463b8ab2050c09185a90c7e172c2e8c0db02723b322dcc0cf028a15640a1825905ee078c31f90d30b960da40a281230b52096406780db1d9a031c28987fd1669078e0f185b9103e3c142d345b983c6156431f81430c763fa43e485cb0ba216e43f980c917422e245c8837703ce0adc7a4841f1e8d16e65d185b9171616ec5c947c98b521f243f98ba313562e2a3e4c0c91742268c5c4463b8f92078e0f182eb0c751f2678288d68ed72e243fe8b868c8f049406487fd15f118661918757026d174636781b08b732e8c5e18b8b024a1e6c4c445a787fe0f5400a894a828b108c0a285a68b67421c6b582cc828b0bdc2d98259007e3c1401c81b30b721fcc55c8145166916e659b8145157516ce01f863912d2238a2d3c2f7019e169c067803f1e0a207a2d3c8c5127200fa09ac91b026915d60638b368a9f031c581417da10e212441e817d1839144e0638b3289fb2aa415d8b0284b3096455e43a58a4a048c2d985fd0c5605a427e8647108e23bc47883a5207e235444c87fb03250da6782826e85ef033c0f4425984b20bdc1378f05012d0bde56787fd15a10a0637490f884b309644b5857484b3078c4d9899110020da2067c259034e097412c863d12d20a040678acf0fee2b4a140c0cf157a189404b4259819e0a04560423d8ed60bda0bccc75088e31b2067c63d019e0a040bc8ad715ce09744b487f315d105e614080cf034e32844c640cf924a033c01c81a707aa18f40b788c3125a1aac3cc862512c60e3489d87af0ece00e43648dd5071a0dac16b863f0b06096438881b3132a08f430c85f90b4e03d418b8277013205e441f883902be049428c423d8a262bf45a08125132e08f2289c7f307a62bec74f8b3e819f069c12c863d12d2238c46186ab0c7a25a40d383d50c7e1c8c0678fe913161e9449f866f0a9e144c21a85b9010217440d98dc30d0e3b5a2a7c8c307aa1c8c4c58fe90f3218f44b481a7083e272417181b3132a24bc0b3822d079e153c3f9838b15fa0fcc0f38d7d1011153e1168b5515f61f541f987c9051d033e39183d502de0bb41c6870f1d36153c067823b0ea606d44e3899a8a27144c4a4498b8d56102c0b7898a9297252c374870e939318f4205816f077e30542a786e9194606d411d899b8022337a492c925130d24b6205816f1186047c35582350b3d2496312899c8a0f243428347fb89c641021b4c7fb18c10a1e20589250f5a04ec1b4428399420972140c99b19423ab20c8c16902420a040c88287050624b2419c3f11065271e46185ff8f561e9c337892a83330fdc0cc43a7879218342ff83a71a4926fe03a8e1892f720f4679493d842a3b3a495d0a7086a122a47dc8fb1c4a3ef410a8f80875b0eb48c248fb91f608241108e3291f73f941038e64842723ec4958213045238c2495cfe30422398a47dd00f1c9208547ea48979cb2369c2388e4e9113010421f488181d243ea436c6ab038500562f585f10029189621383e1011e1c9c31248358e1a1c8c39388f290330f3c43648099012222449e47b9a40e0eac368c5ef08fe1fba217c727085d113607f815f089a1222269c4d323611a961c682ed1b9a1b445cf86a51da51e0e2948b5a889b113441a452ba19a11447d588490f6a14aa396c741000117663dc8f928a7f04841bd8a408a5722043eb417782ce0fb41e282e501fe230c3cc8d33135e222444585d9107a220444b8d4702ed05ee1f683c5082205ec450424b849614ac38987810ea905ee0b3817a86070f84645417b81fe0b940bd424f9a6220644bd424b8e5a1cbc479424184821c043898755127e1e0c29f42418e5a1cbc495417b910220f40bd817706060c142ec824b0482093a43bc87722551c1e396872f11f5159e31785668af71c04389873e8ad716947dc4439913e177c6c2403b87ce188c89b803a885f1c8c47984390e0e15ec338408f8e4e023a213c723085e44cc3d5842686f31e6c1bc812d0ad6265e831860892f70f2c682495b8796321c3bc8d1292b3321c7db8d3092ab3bdc30448e7818e3c4a469c3e502661c0c47d457b8e7e15ea45dc5250b4639ba45ccd311f6e32b244ac52512a92166316919690870f8449d4841888e3d4a129c22d04a5206e60c90868eff)) (q (ReplayFast.packedGroup 6 0xb542df808704be1fc428c4087883e18ac16885670aaa021c2ba81c905aa16fc28c8d5d1ab5021e043841f0c560f5419182e31062172419485550c3601fc16a85bf07f6153c28c86bb0482160c46184b904d21a24807424187ea048431890cd1096222c61f86050681021e28c82d50b7e021c11cc7f104bd021e20f83fb07aa155416a85bf0d76186c03f82d121a6169c2db84d3010e0c4411c829b055a09046ae85cb20190a6e14d81b089a7159c3f3834d126a15942dc80bd09a60284754461b85a2159c16a85bf0dda186c379825f07b64302128c3cf102e0942315c2d103e1189e05e80a11d751886755815b1d6d187e30f8eff1eba055c709461f8c3e3c5c0a58e488c3f05440a68e06870315d41c0855483c7187c0f1815d02b637ea30fce091eb2056477c461b8f460d442dc85670dea16fa093c5150eb5029e00680a7153a1cf46c887371b29029e00686ed0bd60ec43f681cf19fe07bc68140498092029c1de83b1001a1bb409346198aea17240d3858307fe153c318851908a233b4302c7990c07467421145fd8e5607a2048c16d104e02448e945f79e0e108a284c4e10a1117c6342868b0eb517567be820d1c4106563188194866318bc0918640807300e419840538072014a2e8c0391139119601c84648b9f00e44b045c980722bda284c0390a1116fe01c8b4a8b7700e467045b980722c92287c0390a1d143601c850c8b5300e42df45a780722cea2c1c03914fd15d601c8ae28acf00e455a4565807229822aac0391535153e01c8b308a3300e45a6450580722c5a281c6e30619112e22585030a0a08247ad855f200914167e6855f1e91140e80682091fa1112e7cc88c71f290f263fc8bec8343068436f81b8874b0e94253437194ae0dc452c43a58b8e0bfa1b8c4f514b506ce376870b001a06ca1b6c2310e36416a1b4c38508990d863188360867f16dc47c430f878e302c5e642cf88120aa2159c72b17ed0a96268841285270a4c603877717b90a4e3ba877917c10a0e1f19105015e09ca117c03913610226117808884df09bc3fa8f1484df303c3ff8bee84bf00e45a742598b460baa0f4c0391599070601c8b08836708c420090a90b2d033e0638a5a819b0fdc1c280f51ae100fe6b58cf2807300e40668986807306cc067803910022a0a01cc0cd019e06cc01c803f173106ce0c680cd03d105160b48258819b00fc01c80cd15ca1ff457340cd807e0da406641398a9a1722067c0390e56033a066c039139d03061b6844a812f15d456940398072025c31f861b0e2a07a404bc0c1012e22dc14140c1812e030406683ff027208c439781c08273025c01c80c1019a357486d863f03da14744bb834d0b060f6c17c86db240e1abc1678001028a1dac0d98138828b267c20f89c28273097c5fe40c1812e0f6c01c88d70c560a944a189830846030409c814515f61b247528707167d04e64c1842300721b241378b51166a0e9412f8139167d09be01c87fd04be048c1c28b2704962cf42fe889b020a1812060c983084600e40d980c115a106ce86d80390ffa2b3c12f838507ee2c9c6b880f5061d065e45d8b3c828b1ff46768af88273092c59440c196a22ae415d8b34812f238c01cc0c10a9e00e478282828073030439188c30f32153c0d382f90c7e265404b892f0b0600e416b89630c4e1b241b58505089a09bc1b884f3023a1c4428c875b12fe06d432e83530d0e1b3409c409781821cac04b88c30f32051428c81b30b760cfa0a2c0c10e56025c2a781a7132a375478386c91dda20ec43881b301fe08b41e58381056e0724281829319dd03062a783690e56030209cc1b3121a173c6e140c1903e153c1598f07084625cc04b813907ee065c424884b107a21ac41c826f1dda26541ec862103660e0406080f50316034c04c892f07920512159c72b0a9e25cc04b851907e6207c09c81971092036c1ff85550aca108c31c82b30fdd15961f9816905ca1564676812d02862ae46938d40827304e404b455587e6036c172858300720b5c4b18ced025a050c1b58b550b62349c1e681911d8d153e45f899c89ef2b042a78a7288970f0c5de44078e261c0449f40d187a61f5409181670a4a04044de8f3d107640fc46a885901a2064a1b8c6030b520d3a1b0c8e7210206621a7c12509ed019e03388c2863f178427342f787aa1a92175c60711290b263188b8083830f8c0e042c39d260d8200ac3b1002909f63158566847b03c411e425f896a0baa12ec34f0fd5093e51e8116838305b40e0417182e2202a017c02f089509360e482c31f1507d60fa8d89048e34420facfb516ba3ffa0c7c0a105ca0dc44ad414583920932088c2e506e2093a076c5f7182903965e78aea81a3063c2718568816315040c340a38a960bda043c31f04f901e616282c3151d00fe0438079007e0be40a2863f07f61554051856504be0972051c55505a203b40d84087807e07a203cc0d100f2159403c8d7504b901e6471803f0c7e06dc869803f0c7e06c416483e121820be40a2863f007e101c0d880b122ce107c1fd85a70e02187c08887e921a612d42dc85cb084601e435281f51bba429487686b1114901e6234863f0362028c13f81430c8e3d647a080871212243403c80611e963b347b0820501ca138424b8f62810f05d47078157043a3bf40c0831123ae021a2dcc2f90482) (q (ReplayFast.packedGroup 6 0xe2c147870f050e0c8c408842301ea06d42d7811d20bd0a3e2aa856703d208b41e987d502ce17241f9828f10120b9443943838a3215943f8815f12c6159c2ba877701fe33cc41f8883070615521b7c70b03ae1e346d2432387aa0bb41c68c270cb90c461ea894685cb0b8c41e8b8501ea23d20e4cf8f0fb63e420dfc1c9074d023e12f808f037d025604a83be811f097c047815f05ca18942c143059a561f5a172c15f1e0a17242dc86190aea1594172836f01fe0f2c3068d61107e220c182876f1d22159c74e8554811f057c7c4825f0e561464188818d01b63fa42e4837b03d215542a781e7018e3b947628395011e050a188c18d0c86174217bc3ff0c721fbc3cc8955051d00fe01f908685570c4419182ab05ee3942149c29318221f641498c050ef62f7a21cc439087d11363fa8a66887301047a242518c1a08b4050862104a10fee3c9811701c6257c78c429192ce0a4458642fb87c60bea138c3ef04e10f268079009096e3aa21bbce630e763962137c26f079230421afc48b09b508261048df51dce081c76d420986be37bc1048dec86bf088449e426d84da2faa10ac2151fae081c7d14215844208547bb42f7864611b472e4047808e138426e82f6868300046fc8d4f1c550c8e18882ab08ee11ac72942ab88f611e41554311912e369c23e847320290bde2378508857f23ac46542ad86560bb41cb42a78a9a2202148c38706e62f92138c3f1170509b660787f5181908d60af87f1192d06860638ec30331065e1de84ca83230e146b84133946a185429481330a7a2d6c0d781070a05047e1da8231046a047c154415f82be2d420bbc1250379057e0c88b5302be2a042df8ca114c6102c4218ae5034205dc0cb41a182ee2cf42df819116a618540af8a81084606ac0d48b0b14c62f3441f8883081634bc4218f07156e2b945a8868115f105de2df819116a618540af8a810c6e23942058d2f10862c2c0d48ab715ca298c1be817715f23f040bd41778b7e057c540863703222d4c4728b0b02ee102c4218ae506fa06a453187ef0f3218546978d1d1e0e2d4421185af037a04740da82a71666019c0d0824b0a22244c49b8b18834316fc0c88b531e0e108c0bb815f150206a4531863708161fbc3cc88e51616210c572837d16a216bc0de811d166618b40da81670c2a34bc55b816f164e02f4373860d1146028425581a1108a346c29185e282ef16fc0c88b530c2a057c540863702de170421181ab02ee04740928af9080606a40d286510fde34bc13686e70a820682136c7a70f56092c2bd8bf7224e24aa0bbc5bf16a2057c540819116a617040d58b0b0712108c2ce863702ee2be420181a914c61fbc421879915ca06f622685d3091105de2df815f150206f42df8b5102be2a040c88b5303562c2c1c486151a5e434c55b817715c906460c88b50837b06a4531419185ee057c1888a8082bf06445a9815f06be2c2a0afc1bd0846048c317815f0b7e06b47d68a630f322d442d78368837b16fc0de8b0b06823c1c57c812107ea06f4585819116a6057c2df860f135e1e647d641198a5214bc08c41bd87f606460c6826d035e2d441f3815f04da2c2c1be83f1078616fc0de8b3d020a16dc2748c6b05222b3c57c8c2d01820b942ef8190837b0f9c13884230b7e17041368b0b02be13a4635853d026634745678af909e603040de82be84e309b4585815f0b7e39cc425888b16a2412c6358af884db085c2df41bd8b7e18d40f68703164e24fc0de8b3282bf10e45a88ae50b7e09b45318617035a0f7c585838905221fd45a9884309d2436c3c58c6b07662b3c59e8af90b6e0ab4425903f1072227c0af82f501ea2adc0c58271072e0c8a148c5bf02422be463584b884db0a4413681211e0e2be2136c4390b7e2d44572826d15f20dec4e68b0b042e3eb41bb8b530ec22b3c1e98755148a1e3459e429188722d44572818d0846048c1368af902862f3c1488b3d16161e2c25c426d96a22b942df826d080a0e344218b0b09731fd45a9443995ca063421c8b0b0522047425c8143071a09b225ccae508722c2c2df81ad14c60a4408e835d16a60f4c5a88f0715f22ccc1fa837b0c62291479e8d0b167910e62df8ae506ba0fee5a9835f8fea2d421aec61520990d060d68a6284db16fc2028b5110862d4c13682f78fea2c2a136c5bf031a3eb41488e9b1e0e0d7479b826d159e0a7454e82f721da0cc6145870e84db16fc5a88f07084616bc317840510862d4c0d68a630c1e0f4c7d687a70f3218d435583d505da0fdc6bb83311e7a09b44248b3d01ea178441e89291bd6309c0fb876f068602643f08b33059213cc25b892b164d0a461888a8107fe0d0456783f706ee2be478382ed071a3a6c1af8423056a0794124884d10ea144c148437786222a042df8fad0f320484156884b1116262454e434186222a042df81ad14c6085c5a983ff07aa2a74599863106823a6c2108af916a20dac09082ad0c8a21244258b3d107a20e40fb809906ee2c642148b2706da228a1bbc5bd171d0d062df8a9d06222a047d6879907fe0f5420f82a3053a36ec57c83f502420ab41bb8d55109617941df4311835616fa156d0cd0c622cca14dcda3130105fe080817e851337447d64269878e413a120c5a50481030609080c108720a22120c37d020a39ea043c1e90aaa021c1c58518810f) (ReplayFast.packedGroup 6 0x9d209bc79306ae0a4c78c41039c823d540a58f1081f3309407c8e8d048a3ac207cc243048e3e9207ac52d0cdd031628d80ff0a1501d603a801a8127129c155801a811317c4220408782de17e404981a48077022401d80870a320704062842701f903161178087810e108c7838088810f03140d38583007602241c683df02da0b6c11580f504be39c42a782b510fa021a07ac519018a069c2c180f90b4e16bc2ac803b01120e341fc82ed07be05b43ec8103119a0bac07a90371b06363c8528bd5026e414c48541038c0e1f5429281230c5e05a481f88d511c2064c2b484e30a9d03e601d8089018a05b41ef82db071a1db2047c56f0bb615b2044c0890b92023c3cc8519045e1e6c1ff8602811f022412f8519045e1fc40af85c9018a069c2c181210a9e18c42aa90cd1096222c4c485fc811303142e4803b0a3202240d390d31306160c2d38bcf0845022628c87d9011e1ffc0e0403b807606dc01d822f1942031201dc163018a0f6401d815f070214640d385830aea173c7838425084609f412f854f02460f343bb81650e5607a41fb8199018e35c4424884d01ea041407c81031252205406985a70b72187430581450956062c3f0852701321bdc3778089005213c20b2c03b02be058c0628555034e160c78384230246159c2a780c5034e160c39581e907ee066406382b710ed00ee28c8163018a0f642ba816d0e6605942d387f104be188c68390db1e0e16dc20c8689240e172c3ca87310eca148429c829d0ace00ec126855482cb146411c854f02ca16e427c80c502c6069c2c190db069a3c1c34487810846048c48e875503d105962a7851902c603140d385830fe2097c0f6824b0ace0aec0f44149803602044df40a787be270200dc01b014e2bfa096c5ff028d029e28281ab0a0a085c05340c181fe0642053c3170182295c0538cf31639029e56c8505042e29d405380c114ae0c5c09682cd162904b618b80c114ae32d44de81011d960e7c1cd8c29025a2bb458d833f0c6232c2096c595189e3a6c15a887d1961029e8698b1d014e3a6c1c682ed07aa0c5c0608a57170a03d458d8deb0622309c3c290910182295c18b81f70132141431a8fad06861d543d586a3029224ac32889bb1acd029e0608a57062e029c07a8b8521a62c72053caed0a0a29d410b8b1b014e3d143c6826506662c72053c4230e3204b4425888b1f5a1e6431a861107aa45a43c282f10ece0cac19385571b2e0dac20f909103e219440b2830901020c740f280a709ad0c767d686ab07fe0f543c282f106560c9c6cb841f06123bac3ef43178a0a085c18b8a75107640fc58e8375063a2c4a1bacf0715da43343188b12863b2c6c18e872b06671fc40af431d907640fc8438317189626ec0c9431783561412185cd211a45030606081ad0a09030657f801b86162c6c3fa8b190182006c7498b1c8183030418e8b1a8183030458c801b0a0a21e441a85cc81830c5c561801b03da217458d8f0715da0dd418b8c3b14ae0f1c20888a1107a2c642828a57078e006c28a894f13661c3468788350e460eac4b29207135a1b4200dcb1b0a0a006c52b8389062e2b0c0d48a7507460ccc56c83c3018220cc2fb8aec8667141400d8a5702be06a453a8b1b06662c7486982c3084a2c542118bcf15d90e8e18b8ac30a0a057c58d82b91556400418e401b9636006c18ec7f51639006e18b8ac307de14140af8b1102ea2c6c206861520022aac00d82b9063a1bb41bf87eb07c22b621c1c389061d0cce3fa8b1a86470c741d18818862f1cac0af830b8ffe2c6a184c711024d0c1e09283730ad50bde2f385ec852f180453b424194d22a5c5458241151d0a1e5828e9915ad006e52b8aff15562c4400d8ac28373436c7c18d29037108860738ed483cf12ac16441bf887e3abc21e41b1927e230a0b5c1f10925058e30c80c4823b0f2c67540c5818a06c207ec7ff02bd03160dc85190aca06fc1b5828707a6230c3cc80c50aea1ddc07e8f070aaa108c07f85af170a20fc41c88831026058c18382210fa503f628c80c50aea1ddc30783050b91031628c87f102be1cac0f4838d0b9215540f38fe907aa153c39388c30f320dac1fe816f0b9e107c14785a706120c2c3e187db0ee61dc4062826501fa04740da8e1d02d601d428285c30d9a3f720b5ce2f235e38c207ec2f720be159c07a836e818b079c1f987990846167c092862d0456182482f888d111e03f407b887511b60a5c2b780c509c605ac014430b83ce0c2c13284230b5e04943e989230c110c2e3c68fe50d9a1a1c0408e3e861315542e487270d6e1afc3e087cb0a0a0c242e1826513521a447f04309884644ec092901111be3d3a147c3d30eea0b342db883b107e3ad443888871026207411387d2850f06fc0b785190aca097c1ed828721a60e342d3808f0aaa040439986bb118622dc6ae86ab083e16e4399854f0a3a13e42fd8f230ace0c2c18b896f0fb90a1e12f85650aea146431e88e50b4e0cf445d85f70b9106fe1fe85190aca0a1c12f83db0842021c13f828f0aea0e140df8733101a18f433686610dc223943ca8f82837f0ad412f815f1e0a0b5c2dc8555037e159a147c28704be15941fe83db0842021c28c8625066622dc0af85c90b720cd42b38baf11960c242aa428782de14642b287f102be1cac46189630e461e641c183d50aaa))))) (q (q (q (ReplayFast.packedGroup 6 0x1d0409c8001057e3e340048ed100a604a2004c2bf045200242728bc485ab10441bc88aa84ff00ec2e29070801300242728f72801308a470b800102720afc7c6869b00960024745802500ee20848a884811192241c7c38449089e0f6c25b867712223e3c7c88f930dc20392004c139001204a62408f86801308a415f8e171f1a1a6c00481390076171c4178f8f0cea113c47f80dd0252245413f832f072e06ac06d4229893604e2004c13909363e1415f8f8d1c2e08a40044139857e3e3416a8e1707363e1c19682d5057e3e3470b831700020e6c7c38d6505ae130c266857902963c0c328813885af0b5470b91ab05ad0e7e02a833b23990b5615f8f8d09420b54000432d90463ce216ac35d1ada3e1a15fc2bf065a385a15fc03b057e0b521bcc8c9088d0afe15f8f8709320dd2182c00f08810b96328803a857f450c79c8491057d0b5e0a58f0285ab194400042bf9c2e052c8db8f0284a300ec3ff815f200207663fa8b2a839b20cc1cf887c82ff145c1e840d58c5a0732067c17f15a5023616b82d5019e094406a8a89158e2a8c3a9808d03b22b12046c03b05aa094406a87530e9a0afc7d683ff1512033c16b8081083a107c0464251819e00ec16b82d5042e3eb455082bf0356020406d82b704a103563a880d4859b06b401d425183e2286c467820883b30f3437c82cc81ab00ec0ec82d7056a06ac06a8a87183a29a206ac0cf0076020416a81ab01b6107c20e87230ea61d347d683ff03b20b5c15a808d04a201d406389c514361a44088408d8e46184c06a808d077e07c45e883591fd10766067803b05ae0b5454a81ad1f5a0afc3a68723166a0c141728f070e7e076443c84350b99076652d8aaf163e076431342e5952a033c16a82bf166a0c14578841f1dc50b3604080750e9a396a12cc1ab0075094601d8a7714d60f34255822d04a206b452442518df2182c1e785f50669033e01d86350076085c16a803b0356036c20f81ad019e08dc16b82b504b21714166817f04a229ac55c8aaf15622a1c0638c1a84a30b5416b817f017a0ad411682e5056a1d3460e8a7714921be4128417f9592293c5688ac502fe2a8a172ca5b163e2cdc0ec881884b3108c166825915622c8452e865b159109662d2825901a10b3605e8b5516562aec5338aa1056e02845ff42598a4a096452d8a4914b2048c0a2425982020b3441d883f207e23446bb82591505033e01d823705ae0b5415a8f0503560b2c2ce85c5035a107420f8417084603440678a83150a292453d828d8eea2812067cd77109220f40678abb16823b2c53340cf9aee212c832884f1092048c1fb862f02d21f541e282e514ca292c5268a5d06f242841168a530f32033c14642e58faa20f41fb816919e60b3456f8ab1045a0b941d440d19592293c5368ac715a6181c31780d082833cdc72b8140811b219c04684da88d706b45264407852601d475a43d18b8a2d821e7c3cf22e50f161e983d114990d861e28832869b18d401d433581421be425f418f81ca1dfa088c76110d90396355847e817f00ec05f842302222c040c78c8b18d60394539418f817e108c2d1846b0a6a0f9c1f0828714a9044605f842302220f9c1f083e514aa2b5c45c8aa8822300ec05f84230a4a168c49d8c6b08162bac4f98a72817f00ec7838aeb017e29541618ca119ce057c539840902422b040888b0106c22c0a088c03b19ce10245608ca114e60b0c0af81ed09f902fe01d8f0715d6044430a8535031e0cd43b08407017e1e244d0433582ea230c0d7418f80763c1c5758b01031e230c1678a7315820cd45549001130a057a19ac3cf0a7d063e01d8f0715d6044430a85350ec20cd405f87eb0f120f9456b818f15510cd63b087a900761f8c407867109d22aa40af83351581044601d86150c6a1f9416d834d0fd22b5c52a83ab07ca1fbc554811108463c1c2038aeb031e2c02088c03b0c2a1fa41f28aa90c6a0eac3f7834d14aa0b6c56b87e512b204440508aeb0af62c02235c76f0ef21dd456b82db161d115622a815e88d30f7432a445580360bc454f407788d201da229c4690d81113e23486c4889311a4287444788d21432210c4690b5110662348454882311a422943fd88d2113a1edc4690d95006e35e801a87b313ec00d43cd89ea006a1e1c5bd00350ede23c801a874f16b400d43a38b56006a1cdc47500350e06239801a86fb11c400d437588de006a1aec46d00350d5e235801a8687112400d431d88fa006a18bc47b00350c4623b801a860b1afc00d42f18d72006a129c16704a50afe3a882be808f11bc023426f8e6609ba0d0c631034106ce16981b2828b18c40a2429b88260a6a175c5870db90b6e1ae803a802b0edc00a42bb908600ea130c26111d905ee1b9817a856f025c54242ab89de1774275429d9fda3fc439b8fee852716d400d427d81fe0fd4090827d0ba614aa13ec385060a12243da89ae817f1fac05f87e484bf024c2e285c108750936288803a8497184c13b805109b5091e37585f8848b42e4049423987be06ba0e3c5850b16061a0a8c151038d078e35a806d0cd505460a881e2845f0df41c48ae683d316c454141e5a40e118a0e3c1e31c8a053c0a98dfc8383140400d4151829a05540a88e02836f2b941c2837d194d066684880e70986328a0c9c8410035062e223801a82cb16bc45a4163838e) (ReplayFast.packedGroup 6 0xfc306804515ba2b1c031cea102c6018c21140458c1a18c425581e709da2af469688c0807f2c7c56d8ac5007e2caa014c4f30076145415f86110e461c9c0468fad042e18d4022820107960b5458f8ac512a62cac556908705920fdc11687d50c1e05f404d809f109a12a425680bb001a20543c1882b05d20b9c15584230ce600a216ac3670142079c55742bf94b2293c0f38a5a855f2c7c0638ac4834304840d042ad83164062141c5a50b5e2cfa137c5c70a9a152c6df4247812a091a136c63d0bf108d6309908a84530f0c0f442118d3e0e7a0e4c15f034e1bc43fc8234838f45ac75f41a782be2d543ff8b0e823722242a4865f0236005c231419f855a0e620cec5290c6610e432f811b002e118c2c985910f5a41da0c2cdb7062e37020c0ce0506ba37fa0b2c7f517110306091862f0b5e030407f838502ca0da41d088370f6234fa0b5c38906c1057672f83752035056e4d98835129e343c38687230f7105667a18e11040e3d320a9c15302b20df41cd8e5e82b3395418e901a82ab18cc8f68e2d1869054e731902f0702407a04ac0950bf104de1c384068253402c7268375200d046e3308435096503e644987ee81bb1fc474d808d02bd032e0c583a7011d02ee0b4881a814b1834247885506690246118840120a6200a042c1f5070203e203bc1431d9101ce28b803a80c714a40cb405d8a8a366202cc40104622f1a02bc117026d012e1d3818b1ca1011e0c08150808302f41188ca4806f1b9416d40338e461c7a013c26f04d900266ef803a8007157401d8f3f0845000600080091f1617640198e1700123e2c0ae8f8502b23c0c00080031f1a1f1c0ad40038066385c0048f8b02ba3e140a98f3902b23c0c0018f9106361e42001c00100121f0c7c540018066385c0008f390012054c7c54001804e3e340198e1700123e2c02380271f1a120c7c38495006e00cc70b804d000200247c5815902ba3c0c7c280e90efa3dcc35080411162000c412853500b201da020c0331c2e0134208841909c215642528ed0800700cc70b80091f1605747c280411f260d540ac8f0301d2013445588ad116245148428825084201dc2ac8003028612940c68ed109c2032a020c0091f1600cc70b81591e0614dc659855d004a22b47459085232a14d42104037804e3e3434280331c2e00247c580370096120c24a8f8702b205747818f8501d2046c020877d08863dcc29a85530d42015c8f48f931966157445690850841015e0198e17009a00040138f8d0e660b542708ed1094a46bc6ef87e5039216ea025c0331c2e00240238f8a806f009c7c680331c2e00247c58037008f0e048b88f86806f12d40138f8d0066385c2418495085a10a47c3800100ba3dcc10886a11f0a00dc7c98355072e0e540198e1700123e2c0ac8f03008e220420a8ed100c6024201bc0331c2e00247c58cb302b201cc4548f03008e20a444091951da205d47458313010a0292013c0330d6e009c02e8bc4804f00dc02b8907004e012a02bc0570066385c0048f8b063a00dc21486b71aca1b1c33b86751f223e3c45281c7098e13541a387be80af1a6c34b8f730b1a3e4a013c0331c2e00247c5831d0852009c01280571e05012e8a8804b1ee601760198e1700123e2c0ae877d1f09012e0198e1700123e2c18e804b00ed00de0198e1700123e2c01b811b02b23c0a01bc0331c2e00247c58f910cee00dc0ae8f84806f00dc7c3806b0066385c0048f8b063a1adc3be8f73178a012c34d86c711fe241406e90850ac605641978f030082427c83b8559084214d4029c18321a100de0198e1700123e2c18e86b71aca013434c815902ba3c0c7c280370d8e23fc48390d922a210642ac8053105a050c0cf90bb00ee152402cc02500af465474540378efa2f12019c0091f16020405d849d090a3e347c38699025200cc197803700ba015c79c877d06aa3dcc7c98059083222b484288e908421a7429a875f134a3e4202bc05d006e02042428f87093a3e3434c80bb033a00040048f8b09be053c45688af1e064214483811b08423e4429a8677122e114c34587371f1d00de2cc8081096a12147c3849d1f1a00dc0ce80011e72015c0aa803909c208a20aac081093a3e340ce872c806700dc0048f8b00663c0c0a78d5080bb0204004849d1abd00ce0948081093a3e340048f8b00661f1c3de8f9123823e4a019c129006e0554019805d20ee1e5c0d383928067055404084851f0e12747c686990176067400080091f163ce426f88ad210a108429a803282b747047c84155825202042428f87093a3e3434c819d000200247c5831b1f2219dc2cc8f3909be22bc483874108a504a604084851f0e12747c68699017600247c58f8502aa1f440ad8f391e0604a402e80e9115a4214210853521f605ac83b8183835200ea0b5cf8500123e2c0ad8f0302aa3ce40748081093a3e343e880bb090a3e1c34c8129115a4214210853521f606140c1805d006e0a0c88d9195115e241c4748021033a0cbc17683250d1e046c84586e101ca3e4c34e86570eba1b1c0f5816a825302ec0ce800101020ff420c84e100b23b447b982af211902ee04080bb090a3e1a05dc19d0ab202ec00481291f1508a64868ed0833b125c040405380123e2c2ae855f00a63e4a09cc633194504a62af819d1e71014e1aa8f3880130b9415f8f8d0002)) (q (ReplayFast.packedGroup 6 0x389a07fc927052a26d206ec4e109ca3ba206ac31d1fe9034629285a51205032e0e0815e81770c741888e38814b38f47fd83b71ff901e6067807902bd022e04580a51b720c7467d40a5876e0c4467f408b830a33f2022c03b0356032c022803b1f5a1cac3cc80db011629c453d8a6d06f60a3c534408b8e560f4c052808b02422bcc57885b3157d02960ba80e312be1e4c08b8ec1014a09f405d40a595aa14fc56f408b80763eb43cc872b011a2a441b58a4115e62cb45648a970c52421a022c03b0182183412c80450052377c2118143024616bc16e803b1bbe184404680c10c6a0ffc7d6872b0e4608dc42b916901b604443b48767014a0f345638add07aa091c7f4808a814b35647b482470f8a106c7ab4045807618440468175018218d41ff8fad0e4e1c8c11b8a79079a12ac05280cf07ae04fc022885722d220ac3b489a7077d032e01d80c115f618d43958ad1166a12ac0688237079a068406540d1966a00ec59f81ab0daa2a0a065c1ab15050306594803b01962c0410b8b2b01822b6c1668a590fe203740af80ff15dd032e0608adb0196101459482bb03b1032e0658a5915de03fc06a40cb9652030456d803b07be032c53b80d115de31ac0ec40c182262c0459480cb14ee00ec0608a5901a22bbc2028ce703b1044e01d81ad14b2030659480cb14ee09f457783cb018217da082c2170075032e01d81ab1602032c06a40d181a200ec6738409158a041421182c301a904161b98e73207e227c17a8aad04a22ca207fc0ff019625d207fc0cb14ee00ec3958ac51f5a1e6458f9087109604844458104819700ec06581ab1601032e01d872b158a044c57783f30352296420680cb08462ca407f8b2102660762065c03b035229641e3811315de032c1838b20822700ec0d48a590e562b1478381ab08462ca458080cb07de2c8407fc38304a22f22065c03b01962bbc2178b2b035603fa065c8c30f321cac562812501962374448810593122a4a07fc0ff1601032e01d8635046e032c58f40ff8fea2ca206ac15f0ffe2ca2066c0cd16020e143bb85af069a00ec3958ac101aa29540d48a7302460fdc6bb81911096041441c8b05151e058411b807481ab182c3ea834d0076059c07f8b03095618b406a8b05046e0f340c584e712f62302066c77705f216bc1a6803b0a2a044c165872b1582033452a81af0c1e0d3c143816f15d6150426b812c819b00ec0d480d3019a29ca089c03b0eee0be42d7872b1582047458282870c0e226c52a88cd035240fc089411d869a00ec28a872b070a1ddc17c85af0fb208dc0b8816f081606a452a83e90c1e0d3c07f8aeb023a04b4171828482e300ec3958ac10b5e29cc0918ced1aee2c0c575884b0316051c8328799011d044e6bb8a72819f03845548ab9019e0384554809b08462ae40898a4d02d22ac41348f07154e048419e8a6b02c62a920b4c1330075044e55c80e1155200ec04d8423058603f2070c03b01c2085c55d40e19572026c211803b01c22ac40d68f07149a0f14553803b035614fc53540e18076026c2118ab901c200ec6ef80290665026e55c809b1552044c558803b035a085c526828d1575044e55c809b155200ec089815f042e1fc455d41139572026c5548113154a00ec0468e9b0ab218d43958237219606ac5518aaf01b6062c43d8a6b02863a9a04dcab90136033e3fa8aba8137026c55280cf1571058e20582ba819f0f8401d86150ffe434c0af8ab10e46109c1868aa7179e29aa04dc09b15762ae401d80cf02c605a465b8aa682d30fb44cc4163819e00ec447884f1ce6058a067cab90b5e0dfc52680cf154e1e6c0bb4163835229aa089c03b08d60f2c01d80c101c306ac53540cf949a2ae43fa88bb15762ac421780fc81772bc40638abe812f2a1c0508a4a80531cac01d8029012e06b405d82c300c502ee01d8029012e06b40398423074e048c5818e73109620e404f816100ea2a5204fc3891669025e05d83f1012e23dc8438249013d025e05d80290076145403984f3109a20540678ac50956038421182c3012d0386318818b09cd033e05d8029031a00ec06d851500e6031c06780e111b2108c1d3818b0ca23bca070c2c301a3076459440cf89e6079a05dc03b005206b428a84f31582079c5804029831a00a40d7409f88463c1c55f409b8fea2ae204bcad10fea2b4a031cb03007f2cd43fa8b36805300a401d8fad0f32085c28a818d00e613cc01f8423074e03441fb81dd013500fe279803b0a2a0afc0148fad0f321c8c046821700e63c1c4e5803f15223fa4040836b0ca2018c04d8097166a079c594409b9642079c596409787ee040404b863103ce0cfc5774097966e2bc41478a9480c7033c0eb8062807f0afc01f84ff03ce2b245688abd067a2afa022c6111f5a18d429489cb0b8205c43c1818f09660674008878d022500a601d874f011a063406d851500e613cc0148e9b1fd20204328909100c601140f380c701c22a4a022ca95008a2cd2031ca8915a201161e18dc2805313cc01d8515057e18443a583ff011a085c31a81690052025c15787d50c1e011431884ab03ce029455e8aa307ae258c09f836b19e6058c41d86d9032d0116307861107fe023431a8add158e0fdc1298aaf07ae258c09f836b00c500a6279803b0a2a0afc308874b07fe023410b863500520f5c4b1813f06d6) (ReplayFast.packedGroup 6 0xbc01281c50426039c00f90df030a432a012d07f1fc6002c0a788230aee3dbc002805510be423c0df81550ae605440a584d701ce3cc475d8fbb06c60094339865f03a2118c17c88b2837f053c4118f6f050a15340a58f30829f41fc7f18091001640bc1db90290986071c002814f2446108c2b08f6e829f1a7c00581550bf216147b7833b00aa218c474814b0ab63cc48cd90348237002c05bc5a102aa046c0df8011001e118c333865f087615140f3404f805a398c017c6850d4e00bc027843e805f0244342800b1bae42240aa800f0882054409c84c3020500b60058211005a397c1888e5b005e39a48cd8e07016e024426181c7000a07940aa85f90b0a053c70940b78d1e02dc21f8011001e1684333822c805f00b472f83111cb6002c01780050b12071c3588ebf0236118c00781be838f024426181c6805f00b472f83111cb61adc005875f005e0244261907f1c6207942ac8155033217e40e2858504d2384a0f2c42324461584709402f805a397c3e386b7001642447118edd0a6a41fc0e2802f1c0e16840aa811a805b432c0a88edd219605440738e230cf215fc709857d000a15cc0aa85590d6e002c26b8de920fe00b471881c500aa217c84781d105f209a4734918903c909a63d9826884230c5c143821105ca0a142a68f250296208c7b3421180ea0c5c2ac857d0afe00141728f67029641fc7928fdb0f6e466c108875f20550a1e18e8317204e432c0aa800b20fe3f7c143811b037e3cac008800f0296199c07990951ed9046e08d90bc850f05542ac831d062e409c03a800b0122130c08585f922d6057c2c2800505e23db4108814b0ebe3cac8cd9030850b118422f865f060906060c08e0084f7051c1cb427986220edc733427587360d7470042738232024420942698ebe084206ac26904e60e0406a42739c6e0df471e426f8a8a1f92135c5f1087d03365868b0f019a2b5a134cffd1c760e6c7f9425fa16e10ec7fb843d0cbe013c0494253879a0302128c3a70316404a127c3a70845092e0aa810284930f640af4173812205cc82c423d831a08de0af87f9034d08d6344888484631fd4547422d82aa151201dc2350075088e835803a842f09bc01d4033806600ea0bfc17f007504e609c803a83c7078c01d420b849600ea102c71f0075080e5b9803a84030c2401d41eb85ee00ea0dfc1bf0075079e21c803a823f047c01d41e199ce00ea093c12700750766144803a83930e9401d41c18a7600ea0d9c4e9007506b64b6803a8357455401d41a9858600ea0d0c23700750676432803a832321e401d418f9f5a00ea0c6cd1d007506167a2803a82fb0ac401d405180a200ea0bbcf79007505d6165803a828f051c01d417186a200ea0b3d00100750586243803a82ab18cc01d41518b8200ea096c5c7007504762e2803a8233184401d410f8c6e00ea085c5150075040e329803a81e7193c01d40eb8c9a00ea074c617007502c630a803a8123184c01d40698c9200ea030c03b0d5e184c0f5835e80bf02c48194059855200ea023c03b236e3dfc6e440138076185c0d483e3059a0164009805f189a01847bc80d305f602bc02382f30a71011e01d8d6f071e050c32f8047087e171c221406180be0f8c02c823100c2100414f809080bf017c02c81f300c30f8c0b6812c80bf00ec02c8069059a07cc1c7805f01a60f8c0d48f7900c2194477d880700da040c00780e906ba0dd48be8e4681d300ec02c805f01a601a416681f3071e0f8c0d48f7900c2171c32c8166802700ec02c82cd07c606a430b80131ef2034c17d890901d207cc034838f00c217140df40e9807603a405780f30a5e35bc0aa865f0d52194412f40e9a3da01b4079401380760164009800f00da01a445981190b8230d2009c01300b20246057892107c608c40b0810f049d004e02c83e302da004c00c852f021603a4048803b0c661acc35a859a812302446b74061a396054202cc03b00b20b341c98061023a0f8c0b6817101d605420b8c03b00c201640d481430c6614e411e81431aae103c83c41339c8e0df4720412d807603ae16780eb12dd018601d806100b20b341f18231035204b409980d30632059e01d8393100e059a099c03b00b20b341c9880700c206a409981678b8a171c211813d8f26050c4af887b1ebd04ce09683e3046204cc05a827304f20782099c231063104b60968133088a00ec09982d3025a1b5c2e383e3236a08c48d7827a826700ec0d4805905a604b436b85c502860b341c7811d00c20f8c7bc80d304d6072430f412d859a01641c782d3023a0184434812c823b01641f1816d19d225f4167803a80c3018401d405980760164030c3e309d101661f1823100b20b4c0d9886904e9016601d811d059a0e641f18f790152185c17d8059027a0d9202cc03b07c604747bc816d059a185c1cc849f12de0bcc05786350846059c0b881510102016403082630ca6128c0994171807605b41f1896f05e618d41188401215206242a0853282cf00ec1ad81468197032c060411d8076047420082a9016a17cc0b6823108020f8c85482cd0d561c140b3416184623e8482d411d80760b340b6823108020f8c85481a92396047416683e302c2059e434865482c31a2c7d741338896009a096cbd1004d04762cb870b21a9044e08e80010226426208ec2030446082a089c205043a))) (q (q (ReplayFast.packedGroup 6 0x1c9c050816f000a1ebc3b081b90ed22fdc0c1811500ca00bc3ab869517a2015a033c40b1186060c0b780a1005e0074039875b011a1c9c391834d034202d40b38067085608140e182a705221da43ab80f080cf01cc3ad80b5069a068446182eb003a0474046872301ee0044416823300ce264c24f40f782de0d3425980f680cf01cc00e811d005e028405a816700ce060c1a681a121a243b40e480f18d2a0fea05ac0730eb6023471440af95f6299459f829120dd0286039875b011a1cac05082d88153257c77840a1805e01cc3ad801d023a108c0468727069a06840b3826304ce02840b680e9030602d40ed8189015200648a38533028e01643b182911bee04f2054c0e9016a02a419c816708460d340d0872b03fa31340578bd10a6203c447e8096814301cc3ad808d035e01cc3ad825704ce007408e87270e460d340b788c3081645e405087691ac6070c740842b017100be01780730eb61cac046839705b2051c07d8348805f01cc3ad801d023a108c04682b5069a06843958399072e0b641118033028e0d4c1aa842b03ae243c3cc822b077a269c002802f19d2451c07b4005880a04741a681a501d634d48a38004805f036c0ae8209005e2a3c138817702ca2e2a0bbc1dd10fa2f5a0aec1e9056e1fd427b4153a28e091a0a7c15d20de053c1f68153113e21c48958ac882bb053c0688af2826b11340a7401d80e61d6c046815d1e0e0e5c039875b011a0d3408190ab08161cac0ae801d1e0e07ac09a88c30f4a1c8c49f80e90bd617a40c8818d03420a4416c826102ee017438b843300ae141c5e841778eb200c412281b482bb01cc3ad808d069a040c855872710de019c283809282af21bc84b415387da30220a7caeb14aa2c3c58283d320dd0536596834d0341052613b814882970edc13c83110ac238420a4c1f5019d04a611882b6806f00dc1114127978a3b7c0938e1b06ba3882093c3750429014e86280530285046e29984d682130b3408b4107822e43ec1ea82ee81ef03ac2fc40cd9c0638141be8dfe804312bc25881c308ba0082065c155023a040a062c0cb018901f603e80cd20060c5c80240cd87360dd480440cb81963bec0a5815706ea3d52065c0c500fa3bec0a68e1106ba382a062c181018a3c7c1ba8f22818b060413a83171e35023e0478f070147008c2e6408f8046173404785810046063c4618059035e0e5c1d983ab02ee0884811409d811a049a047c023007a110433190f508261324139808f0b021b4c5ad408f804600f4220866321ea104c2648273028605bc136408586662a12034cf051cea02f2027c2ed068a3b845af4023825a002c2ce854b0a9a013c0a8842304b2008c04282e5025a02040478f37244601a467c8cff06ba33ea034c02300d20b940278541025a020404e845502be39641bb818701950276046875b00be09aa047ce0d1c220d748658e0a810b0b340be887b024637ac5348a8314de2924542838b0c1e0312011c04f04b20b940a8854b02fa108c2a682cd025a167403a8a4b15422a7c534860f0c5e048c16e8a8b1bd6050c54690cd0f36212c832818f011e008c1ba839b1ec9013e172804e80ab0c040bc404f8a82152c08c8055009e06e43f484c707620d342fc404f80aa15342a5808501a607c4027839907be067a027c0550a9a021406981f102da013c2a0854b025a02040a88329093e0d340c390cb00fa028c39582d9024d021602a8435009e05442118541025a020408c808510d20e6424f81af02de09b44618067095e1aac03e820501461cac0fd809c814701d401340858a9a152c0a88085072e028c1d783dd064e0ecc1dd80a1869a03e2042c055086a15342a0854b05da021419581f103aa06ba042c11907620d3490c820480ab15342a0854b025a046484880550732067c6ce83b107be01641a691d50bf206bc37381b480ab013c0968217093e01540658455201101560968081042e127c848804f02a2108c2a6854b00aa06e4042834500fa01d404b4085825a02040a8809d08450156040849f2122108c879868b00aa021404ecbd1012f2a7c06687f51541021639580331fd101f67218e4106ba391a02ac08102ce01f402a873900ea05241a281811c9608fc6f040559516292c06080971cf9013e096800a808f264c0d7402f98062fa43fa8c00804b1a148e291770251008e42b9176800b17e490c86e708560812001c0050006009401190170702409a011c005004a0edc0ae400b8d0a3cea002c023004a39540018e5b06ae0574017800b009e009472a80031cb60d5c0ae802f0d0a011c2a581511cd2108c0c58b350f6245dc00240478046024400184db095e0424012802f1caa396c1ab815d0d0a015402389cb036206ba023c685020e011a02ac003004a395472d83570b9a0572027c03d1b92150403484d680470094001802f1caa396c1ab815d236e381c848917d216e388c011803d0a9605446f484231cd20d0c33f830104a6030402783710f422b72027c1bb01ee028404e873510b6074a017c003004a00bc72a8e5b06ba398a017c02f062e0dd480f402fa0520e6c80b4003804a000c1728152800700bc012800305ca4694848864b010a09dc067402f82161b5a001c02505ca000c08586d702a5000e01282e502a61a1472f8e55216e45dc0018004805b03a404880b8804b046c016804f20fe) (ReplayFast.packedGroup 6 0x432c0aa907f100a11040108ca302a2073c04580070055019e345894080cb014c0af4063900a008c2e680e705fa15e202dcfd9041a083a02bc03b00aa0c44113820e807700ec05240559b9600ec7fe405386822f1476f87450ba9000602982250002087410f8e3c80a7014c70c8001044e3e6a029c0531c8e086c71a405384323402022cce50e8e1d0c72c4029823200a201dc0bb1c760c5c7fc40378122119c0e18019095e2822018cd9b02b215847338fe7040e3efa006c037007602340188011001a173401fc5f104c900ee581803b008a06bc46186ab0e4600fc23f8d0e808b018c01d8b3502ce1cac52d8b0301822abc7368ac68077018c0b38183166a1cac0d48ac7160629e45578423057205aa01bc023006300141a6802d8022040c0ba811904bd00a601181028023042c03980df005201cc08580f3021e05bc016843d0876004433084b31186102c15985f905d60692016c2e500e600b40148259021605bc05b9091006201d408787270e461d4c461874b01ca23cc01b8423074e052405c80bd1b021314041836f012d00de039802d00e20b94014875301aa102c391872b04b203cc018810f02de1e0c7b88529128a13142c78853057900c60c18028805b00a40c18753021601cc06f803105ca00ec01b8e3b0052043c0b7810b00e6424470f8045017a00b412180ce808b424470f8e511cba1a6439981670536011469080b9007a43cc6c0910517721a3c18581851cc23e7c06680550845011614d8e5d2122387c33c82c11c7600b413b867d216a423c008890123fa1b0c2a287c11cc100de039803b00620b9402280d5021603cc01b802900a61cac15e4053874e108c087829b1ee214a409d819705220c641ee838f02650116039810b01bd00ee039802902de042c05b403784b200a2016cde71bca0df405b8de2802f005c85d40298e5600b40148037059a29ca01bc029081a2a0c4ae8a79005a01cc0b384bd084a06a46c5842311b2050c43d8192805b00a40d7810b14f2292401b8073045200ec15b80451e0e0b9421190cb031602040168e508077042c0608a490c1a29e425584f302ce05c414b86fb1b7900de0858073212200dc0d780990216023401482970e9609da01bc0db021601cc27980c101e60b940d7802914f22924255860d09762a0c45e83c3108a39dc0fb8069150900c60398080805b01d4534401d812206aa002c00d003a0e6400e80050e561d343938749006203fc01681fa806300c4395801d001a0d340d0803702fe0904211403781b6127c3c980a9025207a2018c0050d160d340d088c300620bac002872302de00cc49f90c50a8500c600287270e46102c461816f069a068439581a517ee1a2c0e187670a850076002801d005b1a2c019401d80620d34002802d0c4a230c393801d023a05bc42b87af22321d9c0c34031869a001401688c30e4e1c8c00e811d081605bc38883dd0e3a03e43b3823301ed00b600e811d001a00140168037007600c406b9167021a067201bc4230e561c24388803305b20af40a18291072e21ec7a84031803a00b407483df02da04740068005069a0684395803b00621c9c01b4031869a0cdc39081cb00621ebc20282ed0336054a01dc11d08461cac06d800d000a059c385803302860a441cb887b02ba3b22018c14700b20e5c6fb402f86f631f45ce81dd18fd00761a68073020600140d0801d005e1bfc393874902ad00be1a68073020603a4016c00d035d00760c88073031a00143a685f122310036002834d034201cc04687270e920964006810302ae17c400e400d811a00b474d83d50e4e1c8c00286ed001a063c1ff872b069a047407580f90f5e0ee43b38095048e1c4411d402d859a0d340d080e3069a068416681170e560964002818f020a08d43a4808d081a01cc399895f01b63ccc7878ec11e4e11940f48f210f96147c796827f1e1900163958005069a1b3401981a1005a060c461840b0e460444812893f037209641cb82910062069469a8bf7022a00ba018d0c500a600be6d983fa805b0d340028073005a06bc074802e805b0d3400286cd003a108c0d08073011a0b340168005069a01cc017c499020500b604880eb005a0bfc1418148805b0244016803117f200f44b8401d80e6032c13290aa800b015c039875b0e56001406d80a1005e007408e8423011a1c9c391834d0342016c048803b02b610ac0d78481093608140a1813d014e07ec037405b80ae01cc395800501b60284017801d023a108c06083c900b61e643db8147019207a403b405b80e61d6c0608005003a0474211808d069a06843958065161a29cc58280bf00b5019602b80730eb6001400e811d0846167415a834d03421cac0328a7b159207340a6406581a2019409183f1179501965418a490fea436c5424057800a01cc3ad801d023a108c046834d03421cac1488033028e10ac3cc80c1093e088c02b805b14e60e24541405b8a4a048c317895711ba21447398b0f158205145814057967e0e24582400580e61d6c00e808d069a0684395816f1186019c002829100e6102c1a68067034a1c8c00e80eb118605bc393811d0e5606843ad800510ae20ac37387af0ec206e43b480c30306108c04682b500ae03b41e0809b015e053c09a405788160d3403381a500e61d6c395801d01d6230c08e81a11a6a451c04380d900b6)) (q (ReplayFast.packedGroup 6 0x44855834d0206028c783800d0042229c0078059076a0eac39382990af2008c07a80e7011244a4097400d800a020400880470e4e470a004c011011a0d34002800902ea00fc0514009800a003400882530012108c46c80a304a10026002808d00220024346401d818e2b0200dc6f5058a0c8a00cc03b02bd000e00c80031e0e0e2c1bd801b020a007200dc0031e0e259a00cc0031e0e0a44783836b011a2a443ce40038006006400d810507160dec00ecbe30fe22f9a00dc3890032201c00d82bb07d6434c0b187bb005d006e001838906f632143f88c808033007c00e8019080a006c013c1e1035d007e0018019080a0aec00f401d8032000c00e8163003f0e2c013401d870a00640018ae50ffe2b5a00dc00307120e140db87f118d10066001838b020a057c009c7f11541000e1b5801100060234548837b070a2b542f8803280071f343e287cf12ce0014001834d11b2004c01691cf2041004e1b5849f000a000c2028033009e1a0c051901c800f004c003837d073633f2009cdc119fe0e046d740079b560c7467c40038846062c0064001800200dc00c86d7003200040af801b0006001c01880130126133c268801f003a130c03a82991cba04e4127401f85c2007c06a401d8126014432a83dd022e057c071801b019a3ca41c08f1e80270064001801d099e13440158051006a0b7c1708469002500d6015801d00620004003803509861344267801900060354105801e805700740188001000e00d426884cf0032000c01587a101aa21a40af8277060500d600c86d680570b7c17086cf00250076000801c803300040c840038006000401b400b849a00d2001c00b02aa000400181750dad002e0008031000e01d4005800d0096108a005c00317b6063a001c003006200040038093049a00442118075074e394472e818b00360c82001c0310002001c04984cf02e20934008807508aa055404984cf049a000c2618e5d19fe04e41e1829300ba33643ed8e6480030b9400580310032000401e802b1e0207c44348255071a0cc2015c019007a0fe400080430856002c018802b06b20d4c39f8061083a1ba4392812b077d00ae0c780188003010c0028019005600040118039059a460449840399d360422000c031001600640158039000200f41a9818e807b010c08e803d003100e600c80230086047421581f110d207b43c78deb007900ae018800b0086047400c8065136a21a41c6803c8033010c0058031008a012401c804d0032019401581f0803301240218019085601144c790f90dd20e5c1cc823906950136021804900320e5c1cc8031001600e4215843103460c540328281069501260028042808b010c002810f008600c4005842d003200e41cb8399080601140d2804903aa07c2024c4e500c90116087802321ea05cc09840438062002c024804302be01d40224049801600c4003808f0046012420f82cd018a039c8cd81068093028c783804785220e5c03e40438086023401180e70146011c051800b00623f2c5e84047854607e2021c00b0046039c018800700861abc2604043824e37ca005c499001500f68b4818e807300641cb804307310066018803900320b7c17082a30856232c1458bd120a621a200cc039003209340188007007a1abc0f98049008e12644dc40479266000200cc031000e10a412689b9007a23ac1a6811d1232247c0308019091a046a021c2df05c20a64829403d936a07fc089403980720b7c215875480730a4401c807902be0b1c586815f03da00ee3f881a6807309340038feb006212d44dc84991c6a01347f68001136a3fbc7ba80dd053a00e2018c031012242bc0d54037869a080a01ac091019500c61268080803f0c0c0af4007800e10ac01880350906007c12686ad007620142408037049a010c4028054806f093410181e300a500d600280068063001c0028007049a011c00f803700621214264803d05c20004048805503c641c403686b50f3e154401a897912a2442405581ae80ab0b84032403193ca001c0238005003e00c4126811d20e2014e5e8841f00c900c60238037003e001c214842b09b205c43c7809d049a13640b88091059a096472b82030196078c8398423028223ec0e281ef0061011e24180068087078c1014037900a007c0038483012202cc056842b099200d483882fd0852010c22d834d006d010e0038091016602b4264803517f1007e0038091085a07c402184c9015a007c01ac15508b2175a00fc1f10086096c7d38007090600d400f886921be0a84356921700a6034c0234053840237ac61181d8808f011c1cb404383e2001c215824d0076115c22d8bf8807702440e187051f5100d60038481006a0934150842b085a26d439280ef0bde080a015c0d3035d001e8e2880520fe001c3568067005600ec5e8841f20fe2f44048802104f500ee34980e70e4a24aa015c8a7001e432c0aa880520fe00ac0288199051601ec86f81848057134400888a700d6201483f82fd17a2071c33d841f0caa0f741d6839080433afc2bb824a800f201483f80070dda133c263868b00fe008402181df01ce1c1401181390d62015401d80572446108c0a5805a804341fc4028091178a3b7c031805700ea3882003d07f100a001c21a869305fa2f1401080530be2057a010c011054a071c13b818f00f1001e453800f0032) (q (ReplayFast.packedGroup 5 0x26007800316062954009801100122aa2009c00314aa29cc0028003017e2c148698ad7000203040af85fb19da2aa40b08aea801f000c05f8b0521a62b5c65081e114e610146768aea8013001400180010182057c2fd8b028007003c00991f70012000c1f381b3002b001400080c102be2a0c2a38ad08027000c59a400f800a002400080c102be328420581c1001e027c52d801b155d003e001800d800a0004060815f14ca17ec0674009800a0022005c34d07ca14a40a880b111a614f4334825c8007001407e4001800a000420680030016093411e400b801a000c005834d012200540c684cf098609ba006c003001606b40c64003800a0004001800d0016058c0f688c31942003c0af80cf058a08bc3ff8a6515ce0c3c0bd83a115f634e42bd876f0371003e002815f0ffe2cfa006c00b00060d34096815102de10dc8e7805f0371002e00280010013103411b4003800a00040af87ff000a0004206815f046e07b406782c5002e1024013400180063c1c1a680050846000c000800902be2c345818203000a0bc436b83a321960ab2004c0050846000c0008b0d02be2c0c00f8005069a04b417886d72196062c1248daf219e4052000c00502be04140c787a70002004c0c787a70041001e0028332800700340048005069a057c08282590006002c101812d08461fc45428afd179e2d02001c005069a1b5c0af82f104b2063c04880030206003c00e90b919b6161c00391da803b00140af825905e21b5c08287f107862a1457e81211ed5003e211814310f60e9c7b54003814600142ce815f04b2063c3cc82cd020a05443f88003150a2bf45a08a6707ea0484007400984b20d341668a65020a2d5457d8a8300122cd400e8631040619140968b3e803b063c3cc8a8307ea2cd43188195109a212c40a9065003a108c3d2802180022a7a006cb0d000a00342118aeb004229cc5e78ced160a2b5c869801880432c34002840b15d60034211812506f616bc3cd80190576328456b81bd14a90036005800d000a2c340a8801e801b2c341e180210812102c0064021800a057c17882910dae403400c82bb07250036002815f161a0bc458180db001a1b5c77a401f960a02fc00c401d800a09240c5831f0ae1005e0678a8315a2307459a4011816234ba007c10107390016395800480132bec0908a82800b007400180110012043c014800f000a230c0408799002e028c2be8f07072e0094023401d802200240878029001e060c0028b0d14ca2a7c59f83c7026d005e002810f002205d412f400f84b20022006c01d14e500260048299215600441a680050206028c783800d0af2229c00b80050012) (ReplayFast.packedGroup 3 0x140038001000604140af87f1166d001e59a8001800a000c166810507fe0004004800f07aa001c00a800b0019001e0028003001e0f5400482cd020a0ffc00080c102be00442a3800714ce2b4c2fd80e100170b441b6859500150046002800300120414042400f8012000c00780050012000c0c78799059a00045418ae7002a0034318845107ae0b4408f8bb7027e449457d400f859a04140038a6715d22a14007827d08463c1c57e400f8b5e00040608a6715d22a1430683850cc9002e3c3804080130964001c00500062c3400c80050006000405f8b050012108c0058d7502d1)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32619 : (runProg 6 (evenMask 217) (s32619,get4 s32619 0) p32619).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3935 := (m.poolC true [35] [16, 32] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6107 := (m.poolC false [6, 10] [60] 0 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 39] [12] 0 0 (by decide))
  have Z6503 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h12 h64 h72 h76 h80 h84 h98 h103 h119 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u34 := (R u98 Z1712 98)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u119 Z2787 119)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s32619 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u64 Z3283 64),Z7680,(R u1 Z3 1)⟩,⟨Z988,Z4547,Z988,Z988⟩,⟨(R u93 Z1590 93),(R (R (R Z5394 u84 84) u103 103) u124 124),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2332 45),Z6756,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z3564,(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1149,(R (R Z4780 u8 8) u72 72),Z1149,Z1149⟩,⟨(R u98 Z1846 98),Z5659,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u113 Z2549 113),Z6918,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u12 Z472 12),Z3794,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1327,(R (R Z4850 u8 8) u72 72),Z1327,Z1327⟩,⟨Z2042,Z6010,Z2042,Z2042⟩,⟨Z2768,Z7202,Z2768,Z2768⟩⟩,⟨⟨(R u80 Z708 80),(R Z4159 u103 103),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u12 Z1427 12),(R Z5193 u84 84),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨Z2225,Z6418,Z2225,Z2225⟩,⟨Z2978,Z7498,Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3353,Z7784,(R (R u65 Z34 65) u97 97)⟩,⟨Z1005,(R (R Z4639 u103 103) u124 124),Z1005,Z1005⟩,⟨(R Z1654 u128 128),(R Z5461 u124 124),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u109 Z2364 109),Z6800,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z267,Z3615,Z267,Z267⟩,⟨Z1180,(R (R (R Z4797 u8 8) u72 72) u84 84),Z1180,Z1180⟩,⟨Z1862,Z5743,Z1862,Z1862⟩,⟨(R u49 Z2591 49),Z6966,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u12 Z518 12),Z3861,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1353,(R (R Z4869 u8 8) u72 72),Z1353,Z1353⟩,⟨(R Z2082 u72 72),Z6094,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2785,Z7262,Z2785,Z2785⟩⟩,⟨⟨(R u80 Z759 80),Z4235,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u29 Z1473 29),(R Z5255 u124 124),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2244,Z6503,Z2244,Z2244⟩,⟨(R Z3021 u63 63),Z7532,(R Z3021 u63 63),(R Z3021 u63 63)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3455,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z1101,Z4714,Z1101,Z1101⟩,⟨(R u98 (R Z1762 u97 97) 98),(R Z5529 u124 124),(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨(R u64 Z2441 64),Z6830,(R u64 Z2441 64),(R u64 Z2441 64)⟩⟩,⟨⟨(R Z299 u72 72),Z3682,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1212,(R (R Z4815 u8 8) u72 72),Z1212,Z1212⟩,⟨(R Z1950 u34 34),Z5803,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨Z2649,Z7050,Z2649,Z2649⟩⟩,⟨⟨(R Z560 u76 76),(R (R Z3990 u8 8) u72 72),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1383,(R (R Z4887 u8 8) u72 72),Z1383,Z1383⟩,⟨(R u98 Z2164 98),Z6182,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨(R u64 Z2857 64),Z7313,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4339 u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1500,Z5308,Z1500,Z1500⟩,⟨Z2269,Z6630,Z2269,Z2269⟩,⟨(R u64 Z3063 64),Z7559,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3501,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1132,(R (R Z4763 u8 8) u72 72),Z1132,Z1132⟩,⟨(R (R Z1813 u97 97) u103 103),(R Z5584 u124 124),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u113 Z2507 113),Z6866,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z406,Z3733,Z406,Z406⟩,⟨(R (R Z1253 u72 72) u84 84),(R (R Z4832 u8 8) u72 72),(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨Z1984,(R Z5866 u124 124),Z1984,Z1984⟩,⟨(R u119 (R u113 Z2708 113) 119),Z7093,(R u119 (R u113 Z2708 113) 119),(R u119 (R u113 Z2708 113) 119)⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R (R Z4029 u8 8) u72 72),(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨Z1408,Z5092,Z1408,Z1408⟩,⟨Z2199,Z6286,Z2199,Z2199⟩,⟨(R u113 Z2921 113),Z7363,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z933 u84 84),Z4479,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u93 Z1533 93),(R Z5350 u84 84),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2306 45),Z6720,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3183,Z7615,Z3183,Z3183⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3317,Z7706,(R u1 Z7 1)⟩,⟨Z993,(R Z4590 u103 103),Z993,Z993⟩,⟨(R u127 (R u93 Z1594 93) 127),(R Z5403 u84 84),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u45 Z2336 45),Z6768,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z218,Z3574,Z218,Z218⟩,⟨Z1160,(R (R (R Z4785 u8 8) u72 72) u84 84),Z1160,Z1160⟩,⟨Z1850,(R (R Z5684 u103 103) u124 124),Z1850,Z1850⟩,⟨(R u113 Z2553 113),Z6946,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z491,Z3800,Z491,Z491⟩,⟨Z1335,(R (R Z4854 u8 8) u72 72),Z1335,Z1335⟩,⟨(R Z2052 u8 8),Z6034,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨Z2772,Z7208,Z2772,Z2772⟩⟩,⟨⟨(R u80 Z712 80),Z4175,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u12 Z1432 12),(R (R Z5205 u84 84) u124 124),(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨Z2232,Z6438,Z2232,Z2232⟩,⟨Z2990,Z7504,Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3373,Z7803,(R u1 Z38 1)⟩,⟨Z1009,Z4659,Z1009,Z1009⟩,⟨(R u98 Z1749 98),Z5471,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u45 Z2384 45),Z6807,(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨Z281,Z3644,Z281,Z281⟩,⟨(R u119 Z1187 119),(R (R Z4802 u8 8) u72 72),(R u119 Z1187 119),(R u119 Z1187 119)⟩,⟨Z1871,Z5748,Z1871,Z1871⟩,⟨(R u113 Z2605 113),Z6986,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z525,Z3874,Z525,Z525⟩,⟨Z1357,(R (R (R Z4873 u8 8) u72 72) u124 124),Z1357,Z1357⟩,⟨(R u109 Z2110 109),Z6113,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u119 Z2820 119),Z7272,(R u119 Z2820 119),(R u119 Z2820 119)⟩⟩,⟨⟨(R u80 Z807 80),(R Z4254 u84 84),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u29 Z1483 29),Z5264,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u12 Z2249 12),Z6570,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u127 Z3042 127),Z7539,(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3462,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1112,(R (R Z4751 u8 8) u72 72),Z1112,Z1112⟩,⟨Z1774,Z5540,Z1774,Z1774⟩,⟨(R u80 Z2468 80),Z6834,(R u80 Z2468 80),(R u80 Z2468 80)⟩⟩,⟨⟨(R Z321 u8 8),Z3691,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R Z1224 u8 8),(R (R Z4819 u8 8) u72 72),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u98 Z1957 98),(R Z5817 u103 103),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z2653,Z7057,Z2653,Z2653⟩⟩,⟨⟨Z564,(R (R Z4003 u8 8) u72 72),Z564,Z564⟩,⟨Z1390,(R (R Z4892 u8 8) u72 72),Z1390,Z1390⟩,⟨Z2175,Z6206,Z2175,Z2175⟩,⟨(R u119 Z2867 119),Z7321,(R u119 Z2867 119),(R u119 Z2867 119)⟩⟩,⟨⟨Z894,Z4379,Z894,Z894⟩,⟨(R u29 Z1505 29),(R Z5316 u84 84),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R Z2290 u76 76),Z6654,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z3067,Z7572,Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3527,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1136,(R (R (R Z4768 u8 8) u72 72) u84 84),Z1136,Z1136⟩,⟨Z1818,Z5606,Z1818,Z1818⟩,⟨(R u113 Z2512 113),Z6875,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3739,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1261 29),(R (R Z4836 u8 8) u72 72),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1999,Z5954,Z1999,Z1999⟩,⟨(R u119 (R u113 Z2720 113) 119),Z7107,(R u119 (R u113 Z2720 113) 119),(R u119 (R u113 Z2720 113) 119)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R (R Z4038 u8 8) u72 72) u124 124),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1412,(R Z5112 u124 124),Z1412,Z1412⟩,⟨Z2211,Z6366,Z2211,Z2211⟩,⟨(R u113 Z2934 113),Z7374,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z957,Z4495,Z957,Z957⟩,⟨Z1552,(R (R Z5365 u84 84) u103 103),Z1552,Z1552⟩,⟨(R u109 Z2315 109),Z6726,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R Z3207 u125 125) u128 128),Z7625,(R (R Z3207 u125 125) u128 128),(R (R Z3207 u125 125) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3327,Z7725,(R u65 Z20 65)⟩,⟨Z997,Z4603,Z997,Z997⟩,⟨(R Z1627 u16 16),(R (R Z5415 u84 84) u124 124),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u109 Z2356 109),Z6773,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3579,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1171 u55 55),(R (R (R Z4789 u8 8) u72 72) u84 84),(R Z1171 u55 55),(R Z1171 u55 55)⟩,⟨Z1854,(R Z5717 u103 103),Z1854,Z1854⟩,⟨(R u113 Z2557 113),Z6952,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z504,Z3830,Z504,Z504⟩,⟨Z1343,(R (R Z4859 u8 8) u72 72),Z1343,Z1343⟩,⟨Z2067,Z6054,Z2067,Z2067⟩,⟨Z2776,Z7239,Z2776,Z2776⟩⟩,⟨⟨(R Z745 u16 16),Z4203,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R (R Z1461 u84 84) u124 124),(R Z5219 u124 124),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨Z2236,Z6462,Z2236,Z2236⟩,⟨(R Z2994 u124 124),Z7509,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3385,Z7824,(R u65 Z62 65)⟩,⟨(R u93 Z1070 93),Z4679,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u98 Z1753 98),(R Z5503 u124 124),(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R u45 Z2397 45),Z6813,(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨Z291,Z3651,Z291,Z291⟩,⟨(R u119 Z1194 119),(R (R Z4806 u8 8) u72 72),(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R u109 Z1906 109),(R Z5766 u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2615 113),Z7004,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z550,Z3881,Z550,Z550⟩,⟨Z1368,(R (R (R Z4878 u8 8) u72 72) u103 103),Z1368,Z1368⟩,⟨(R u109 Z2128 109),Z6122,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u119 (R Z2836 u103 103) 119),Z7278,(R u119 (R Z2836 u103 103) 119),(R u119 (R Z2836 u103 103) 119)⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),(R Z4306 u84 84),(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u93 Z1487 93),Z5281,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2254,Z6582,Z2254,Z2254⟩,⟨(R u64 Z3053 64),Z7544,(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3467,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1119,(R (R Z4755 u8 8) u72 72),Z1119,Z1119⟩,⟨Z1787,Z5552,Z1787,Z1787⟩,⟨(R u80 Z2479 80),Z6849,(R u80 Z2479 80),(R u80 Z2479 80)⟩⟩,⟨⟨Z340,Z3710,Z340,Z340⟩,⟨Z1229,(R (R (R Z4823 u8 8) u72 72) u124 124),Z1229,Z1229⟩,⟨(R u98 Z1963 98),(R (R Z5832 u103 103) u124 124),(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R (R Z2676 u84 84) u124 124),Z7083,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨(R u12 Z573 12),(R (R Z4011 u8 8) u72 72),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨Z1394,(R (R (R Z4898 u8 8) u72 72) u124 124),Z1394,Z1394⟩,⟨(R u98 Z2179 98),Z6242,(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨(R u119 Z2873 119),Z7332,(R u119 Z2873 119),(R u119 Z2873 119)⟩⟩,⟨⟨Z907,Z4407,Z907,Z907⟩,⟨(R u29 Z1509 29),(R Z5323 u84 84),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R Z2294 u76 76) u124 124),Z6681,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨Z3072,Z7581,Z3072,Z3072⟩⟩⟩,⟨⟨⟨Z141,Z3536,Z141,Z141⟩,⟨Z1140,(R (R Z4772 u8 8) u72 72),Z1140,Z1140⟩,⟨Z1826,(R Z5622 u124 124),Z1826,Z1826⟩,⟨(R u113 (R Z2521 u97 97) 113),Z6888,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3759,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u93 Z1287 93),(R (R (R Z4841 u8 8) u72 72) u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2003 u55 55),Z5974,(R Z2003 u55 55),(R Z2003 u55 55)⟩,⟨Z2748,Z7125,Z2748,Z2748⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4123,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1417,(R Z5145 u124 124),Z1417,Z1417⟩,⟨Z2215,Z6374,Z2215,Z2215⟩,⟨Z2947,Z7390,Z2947,Z2947⟩⟩,⟨⟨Z962,Z4527,Z962,Z962⟩,⟨(R u29 Z1556 29),(R (R Z5374 u84 84) u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2321 109),Z6736,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u64 Z3275 64),Z7638,(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3339,Z7776,(R u65 Z25 65)⟩,⟨Z1001,(R Z4623 u103 103),Z1001,Z1001⟩,⟨Z1643,Z5434,Z1643,Z1643⟩,⟨(R u109 Z2360 109),Z6795,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z247,Z3594,Z247,Z247⟩,⟨Z1175,(R (R (R Z4793 u8 8) u72 72) u84 84),Z1175,Z1175⟩,⟨(R u98 Z1858 98),Z5723,(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨(R u49 Z2578 49),Z6959,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z509 u76 76),Z3855,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1348,(R (R Z4864 u8 8) u72 72),Z1348,Z1348⟩,⟨(R (R Z2078 u72 72) u103 103),Z6074,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2780,Z7245,Z2780,Z2780⟩⟩,⟨⟨Z750,Z4219,Z750,Z750⟩,⟨(R (R (R Z1465 u76 76) u84 84) u124 124),Z5236,(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124)⟩,⟨Z2240,Z6482,Z2240,Z2240⟩,⟨Z2999,Z7515,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3434,Z7846,(R u65 Z66 65)⟩,⟨(R u93 Z1083 93),(R Z4699 u124 124),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u98 Z1758 98),Z5521,(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨(R u127 (R u109 Z2420 109) 127),Z6821,(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨(R Z295 u72 72),Z3675,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1203,(R (R (R Z4810 u8 8) u72 72) u124 124),Z1203,Z1203⟩,⟨(R Z1945 u34 34),(R (R Z5793 u103 103) u124 124),(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨Z2645,Z7019,Z2645,Z2645⟩⟩,⟨⟨Z556,(R (R Z3979 u8 8) u72 72),Z556,Z556⟩,⟨Z1377,(R (R Z4883 u8 8) u72 72),Z1377,Z1377⟩,⟨(R Z2157 u34 34),Z6146,(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨Z2853,Z7308,Z2853,Z2853⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z4327,(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u93 Z1493 93),(R (R Z5289 u103 103) u124 124),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u12 Z2260 12),Z6606,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u64 Z3058 64),Z7550,(R u64 Z3058 64),(R u64 Z3058 64)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3493,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1125,(R (R Z4759 u8 8) u72 72),Z1125,Z1125⟩,⟨Z1800,(R (R Z5563 u103 103) u124 124),Z1800,Z1800⟩,⟨(R u49 Z2493 49),Z6857,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3719,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R (R Z1248 u72 72) u84 84),(R (R Z4828 u8 8) u72 72),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R u98 Z1969 98),(R Z5850 u124 124),(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨(R (R Z2680 u84 84) u124 124),Z7088,(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨(R u12 Z580 12),(R (R (R Z4018 u8 8) u72 72) u103 103),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨Z1401,(R Z5070 u124 124),Z1401,Z1401⟩,⟨Z2189,Z6262,Z2189,Z2189⟩,⟨Z2885,Z7346,Z2885,Z2885⟩⟩,⟨⟨Z928,(R Z4439 u103 103),Z928,Z928⟩,⟨(R u93 Z1529 93),(R Z5340 u84 84),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2300 45),Z6713,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3158,Z7606,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3545,(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1145,(R (R (R Z4776 u8 8) u72 72) u103 103),Z1145,Z1145⟩,⟨Z1836,Z5654,Z1836,Z1836⟩,⟨(R u49 Z2526 49),Z6896,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u12 Z462 12),Z3764,(R u12 Z462 12),(R u12 Z462 12)⟩,⟨Z1307,(R (R Z4845 u8 8) u72 72),Z1307,Z1307⟩,⟨Z2033,Z5994,Z2033,Z2033⟩,⟨Z2754,Z7177,Z2754,Z2754⟩⟩,⟨⟨(R Z693 u16 16),Z4147,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1422,(R (R Z5169 u103 103) u124 124),Z1422,Z1422⟩,⟨Z2220,Z6402,Z2220,Z2220⟩,⟨Z2962,Z7493,Z2962,Z2962⟩⟩,⟨⟨(R Z983 u84 84),Z4539,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u93 Z1580 93),(R (R Z5379 u84 84) u124 124),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R u109 Z2328 109) u125 125),Z6745,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,⟨(R u64 Z3279 64),Z7660,(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u64 Z3284 64),Z7697,(R u1 Z4 1)⟩,⟨Z990,Z4555,Z990,Z990⟩,⟨(R u93 Z1591 93),(R (R Z5395 u84 84) u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2333 45),Z6757,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z3566,(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1151,(R (R (R Z4781 u8 8) u72 72) u124 124),Z1151,Z1151⟩,⟨(R u98 Z1847 98),(R Z5660 u124 124),(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R u113 Z2550 113),Z6919,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u12 Z473 12),Z3795,(R u12 Z473 12),(R u12 Z473 12)⟩,⟨Z1328,(R (R (R Z4851 u8 8) u72 72) u103 103),Z1328,Z1328⟩,⟨Z2044,Z6018,Z2044,Z2044⟩,⟨Z2769,Z7203,Z2769,Z2769⟩⟩,⟨⟨(R u80 Z709 80),Z4163,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨Z1428,(R Z5194 u84 84),Z1428,Z1428⟩,⟨Z2229,Z6422,Z2229,Z2229⟩,⟨Z2979,Z7499,Z2979,Z2979⟩⟩⟩,⟨⟨⟨Z35,Z3357,Z7789,Z35⟩,⟨Z1006,(R Z4643 u103 103),Z1006,Z1006⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5464,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2365 109),Z6801,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨(R Z268 u8 8),Z3619,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u119 Z1181 119),(R (R Z4799 u8 8) u72 72),(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z1863,(R Z5744 u124 124),Z1863,Z1863⟩,⟨(R u119 (R u113 Z2602 113) 119),Z6973,(R u119 (R u113 Z2602 113) 119),(R u119 (R u113 Z2602 113) 119)⟩⟩,⟨⟨(R u12 Z519 12),Z3864,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1354,(R (R Z4870 u8 8) u72 72),Z1354,Z1354⟩,⟨Z2083,Z6102,Z2083,Z2083⟩,⟨(R u127 (R u119 Z2815 119) 127),Z7266,(R u127 (R u119 Z2815 119) 127),(R u127 (R u119 Z2815 119) 127)⟩⟩,⟨⟨Z767,Z4239,Z767,Z767⟩,⟨(R u29 Z1474 29),Z5256,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2245,Z6510,Z2245,Z2245⟩,⟨Z3023,Z7533,Z3023,Z3023⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3456,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1107,Z4715,Z1107,Z1107⟩,⟨(R u98 (R Z1763 u97 97) 98),Z5533,(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,⟨(R u64 Z2449 64),Z6831,(R u64 Z2449 64),(R u64 Z2449 64)⟩⟩,⟨⟨Z300,Z3684,Z300,Z300⟩,⟨Z1214,(R (R Z4816 u8 8) u72 72),Z1214,Z1214⟩,⟨(R u98 Z1951 98),(R Z5804 u124 124),(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨Z2650,Z7054,Z2650,Z2650⟩⟩,⟨⟨(R Z561 u76 76),(R (R Z3991 u8 8) u72 72),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1384,(R (R Z4889 u8 8) u72 72),Z1384,Z1384⟩,⟨Z2166,Z6186,Z2166,Z2166⟩,⟨(R u64 Z2858 64),Z7314,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4351,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1501 29),(R Z5310 u124 124),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2270,Z6634,Z2270,Z2270⟩,⟨(R u64 Z3064 64),Z7567,(R u64 Z3064 64),(R u64 Z3064 64)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3503,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1133,(R (R Z4764 u8 8) u72 72),Z1133,Z1133⟩,⟨(R (R Z1814 u97 97) u103 103),Z5587,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u113 Z2508 113),Z6869,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3735,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1254,(R (R Z4833 u8 8) u72 72),Z1254,Z1254⟩,⟨Z1990,(R Z5869 u124 124),Z1990,Z1990⟩,⟨(R u113 Z2713 113),Z7095,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R (R Z4031 u8 8) u72 72),(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨Z1409,Z5105,Z1409,Z1409⟩,⟨Z2207,Z6350,Z2207,Z2207⟩,⟨(R u113 Z2927 113),Z7370,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z934,(R Z4483 u103 103),Z934,Z934⟩,⟨(R u93 Z1534 93),(R Z5359 u84 84),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2312 45),Z6722,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3202,Z7618,Z3202,Z3202⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3319,Z7710,(R u1 Z8 1)⟩,⟨Z994,(R Z4591 u103 103),Z994,Z994⟩,⟨(R u127 (R u93 Z1595 93) 127),(R (R Z5405 u84 84) u124 124),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u45 Z2337 45),Z6770,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3575,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1165,(R (R (R Z4786 u8 8) u72 72) u84 84),Z1165,Z1165⟩,⟨Z1851,Z5693,Z1851,Z1851⟩,⟨(R u113 (R u98 Z2554 98) 113),Z6947,(R u113 (R u98 Z2554 98) 113),(R u113 (R u98 Z2554 98) 113)⟩⟩,⟨⟨Z492,Z3806,Z492,Z492⟩,⟨Z1336,(R (R Z4855 u8 8) u72 72),Z1336,Z1336⟩,⟨(R Z2053 u8 8),Z6038,(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨Z2773,Z7220,Z2773,Z2773⟩⟩,⟨⟨Z722,(R Z4179 u124 124),Z722,Z722⟩,⟨(R u12 Z1433 12),(R Z5206 u84 84),(R u12 Z1433 12),(R u12 Z1433 12)⟩,⟨Z2233,Z6442,Z2233,Z2233⟩,⟨Z2991,Z7505,Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3375,Z7809,(R u1 Z40 1)⟩,⟨Z1042,(R Z4663 u124 124),Z1042,Z1042⟩,⟨(R u98 Z1750 98),Z5476,(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R u45 Z2386 45),Z6810,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z282,Z3645,Z282,Z282⟩,⟨(R u119 Z1190 119),(R (R Z4803 u8 8) u72 72),(R u119 Z1190 119),(R u119 Z1190 119)⟩,⟨(R u45 Z1873 45),(R Z5750 u124 124),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u119 (R u113 Z2612 113) 119),Z6987,(R u119 (R u113 Z2612 113) 119),(R u119 (R u113 Z2612 113) 119)⟩⟩,⟨⟨Z528,Z3875,Z528,Z528⟩,⟨Z1358,(R (R Z4874 u8 8) u72 72),Z1358,Z1358⟩,⟨(R u109 Z2115 109),Z6114,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u127 (R u119 Z2822 119) 127),Z7273,(R u127 (R u119 Z2822 119) 127),(R u127 (R u119 Z2822 119) 127)⟩⟩,⟨⟨(R u80 Z813 80),(R Z4255 u84 84),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u93 Z1484 93),(R Z5265 u124 124),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2250,Z6574,Z2250,Z2250⟩,⟨(R u127 Z3043 127),Z7540,(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3463,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1114,(R (R (R Z4752 u8 8) u72 72) u84 84),Z1114,Z1114⟩,⟨Z1782,Z5545,Z1782,Z1782⟩,⟨Z2472,Z6836,Z2472,Z2472⟩⟩,⟨⟨(R Z322 u8 8),Z3694,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R Z1225 u8 8),(R (R Z4820 u8 8) u72 72),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z1960,(R (R Z5820 u103 103) u124 124),Z1960,Z1960⟩,⟨Z2654,Z7059,Z2654,Z2654⟩⟩,⟨⟨(R u12 Z567 12),(R (R Z4006 u8 8) u72 72),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1391,(R (R Z4894 u8 8) u72 72),Z1391,Z1391⟩,⟨(R u98 Z2176 98),Z6210,(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨(R u119 Z2869 119),Z7325,(R u119 Z2869 119),(R u119 Z2869 119)⟩⟩,⟨⟨Z904,Z4387,Z904,Z904⟩,⟨(R u29 Z1506 29),(R Z5317 u84 84),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R Z2291 u76 76) u124 124),Z6662,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨(R u64 Z3069 64),Z7575,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3528,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1137,(R (R Z4769 u8 8) u72 72),Z1137,Z1137⟩,⟨Z1823,Z5610,Z1823,Z1823⟩,⟨(R u113 Z2514 113),Z6876,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3741,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1267 29),(R (R Z4838 u8 8) u72 72),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R Z2000 u55 55),Z5958,(R Z2000 u55 55),(R Z2000 u55 55)⟩,⟨(R u113 Z2726 113),Z7112,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R (R Z4039 u8 8) u72 72) u124 124),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1413,Z5117,Z1413,Z1413⟩,⟨Z2212,Z6369,Z2212,Z2212⟩,⟨(R u113 Z2939 113),Z7377,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z958,(R Z4503 u124 124),Z958,Z958⟩,⟨Z1553,(R Z5369 u84 84),Z1553,Z1553⟩,⟨(R u109 Z2317 109),Z6729,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R (R Z3208 u125 125) u128 128),Z7634,(R (R Z3208 u125 125) u128 128),(R (R Z3208 u125 125) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3333,Z7769,(R u65 Z21 65)⟩,⟨Z998,Z4607,Z998,Z998⟩,⟨Z1637,Z5418,Z1637,Z1637⟩,⟨(R u109 Z2357 109),Z6774,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3589,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1172 u55 55),(R (R (R Z4790 u8 8) u72 72) u84 84),(R Z1172 u55 55),(R Z1172 u55 55)⟩,⟨(R u98 Z1855 98),Z5718,(R u98 Z1855 98),(R u98 Z1855 98)⟩,⟨(R u113 (R u98 Z2558 98) 113),Z6953,(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩⟩,⟨⟨(R Z506 u76 76),Z3843,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1344,(R (R (R Z4860 u8 8) u72 72) u103 103),Z1344,Z1344⟩,⟨Z2068,Z6058,Z2068,Z2068⟩,⟨Z2777,Z7240,Z2777,Z2777⟩⟩,⟨⟨(R Z746 u16 16),Z4211,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R Z1462 u76 76) u124 124),Z5220,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨Z2237,Z6466,Z2237,Z2237⟩,⟨(R Z2995 u124 124),Z7510,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3427,Z7825,(R u65 Z63 65)⟩,⟨(R u93 Z1076 93),(R Z4683 u124 124),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u98 Z1754 98),Z5504,(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R u109 Z2409 109),Z6815,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z292,Z3671,Z292,Z292⟩,⟨Z1195,(R (R Z4807 u8 8) u72 72),Z1195,Z1195⟩,⟨(R (R Z1920 u97 97) u103 103),(R Z5771 u124 124),(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨(R u113 Z2616 113),Z7009,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z551,Z3889,Z551,Z551⟩,⟨Z1369,(R (R (R Z4879 u8 8) u72 72) u103 103),Z1369,Z1369⟩,⟨(R Z2133 u97 97),Z6134,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2840,Z7280,Z2840,Z2840⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z4313,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u93 Z1489 93),(R Z5282 u124 124),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u12 Z2255 12),Z6590,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3054,Z7546,Z3054,Z3054⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3488,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1120,(R (R Z4756 u8 8) u72 72),Z1120,Z1120⟩,⟨Z1788,Z5555,Z1788,Z1788⟩,⟨(R Z2482 u128 128),Z6850,(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨Z343,Z3715,Z343,Z343⟩,⟨Z1231,(R (R Z4824 u8 8) u72 72),Z1231,Z1231⟩,⟨Z1966,(R (R Z5835 u103 103) u124 124),Z1966,Z1966⟩,⟨(R Z2677 u84 84),Z7084,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R u12 Z574 12),(R (R Z4013 u8 8) u72 72),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨Z1395,(R (R Z4899 u8 8) u72 72),Z1395,Z1395⟩,⟨(R u98 Z2180 98),Z6246,(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨(R u119 Z2876 119),Z7334,(R u119 Z2876 119),(R u119 Z2876 119)⟩⟩,⟨⟨Z908,(R Z4411 u124 124),Z908,Z908⟩,⟨(R u29 Z1510 29),(R Z5328 u84 84),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2297 45),Z6682,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3076,Z7582,Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3538,(R u12 Z155 12),(R u12 Z155 12)⟩,⟨Z1142,(R (R Z4773 u8 8) u72 72),Z1142,Z1142⟩,⟨Z1827,(R (R Z5629 u103 103) u124 124),Z1827,Z1827⟩,⟨Z2522,Z6890,Z2522,Z2522⟩⟩,⟨⟨Z455,Z3761,Z455,Z455⟩,⟨(R u93 Z1292 93),(R (R Z4842 u8 8) u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2030,Z5978,Z2030,Z2030⟩,⟨Z2749,Z7138,Z2749,Z2749⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4127 u84 84),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u12 Z1419 12),Z5150,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨Z2217,Z6378,Z2217,Z2217⟩,⟨Z2957,Z7489,Z2957,Z2957⟩⟩,⟨⟨Z979,Z4531,Z979,Z979⟩,⟨(R u29 Z1564 29),(R Z5375 u84 84),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2322 109),Z6737,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u64 Z3276 64),Z7653,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3341,Z7777,(R u65 Z26 65)⟩,⟨Z1002,(R Z4625 u103 103),Z1002,Z1002⟩,⟨(R u80 Z1644 80),Z5436,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u109 Z2361 109),Z6797,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z255,Z3595,Z255,Z255⟩,⟨Z1177,(R (R (R Z4794 u8 8) u72 72) u84 84),Z1177,Z1177⟩,⟨(R u98 Z1859 98),(R Z5728 u103 103),(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R u49 Z2579 49),Z6962,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z511 u76 76),Z3856,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1349,(R (R (R Z4865 u8 8) u72 72) u124 124),Z1349,Z1349⟩,⟨(R (R Z2079 u72 72) u103 103),Z6075,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2781,Z7257,Z2781,Z2781⟩⟩,⟨⟨(R u80 Z755 80),(R Z4223 u103 103),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1468 29),(R Z5244 u124 124),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2241,Z6486,Z2241,Z2241⟩,⟨Z3009,Z7516,Z3009,Z3009⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3451,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1091,Z4703,Z1091,Z1091⟩,⟨(R u98 (R Z1759 u97 97) 98),Z5522,(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨(R u109 Z2421 109),Z6822,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R Z296 u72 72),Z3677,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1205,(R (R Z4811 u8 8) u72 72),Z1205,Z1205⟩,⟨(R Z1946 u34 34),(R Z5794 u103 103),(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨Z2646,Z7022,Z2646,Z2646⟩⟩,⟨⟨Z557,(R (R Z3982 u8 8) u72 72),Z557,Z557⟩,⟨Z1380,(R (R Z4884 u8 8) u72 72),Z1380,Z1380⟩,⟨(R Z2158 u34 34),Z6150,(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨(R u64 Z2854 64),Z7309,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4330,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1494 93),(R Z5295 u124 124),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u12 Z2261 12),Z6610,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨(R u64 Z3059 64),Z7552,(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3495,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1127,(R (R (R Z4760 u8 8) u72 72) u103 103),Z1127,Z1127⟩,⟨Z1801,Z5568,Z1801,Z1801⟩,⟨(R u49 Z2497 49),Z6858,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3722,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R Z1249 u84 84),(R (R Z4829 u8 8) u72 72),(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨Z1974,(R Z5857 u124 124),Z1974,Z1974⟩,⟨Z2681,Z7089,Z2681,Z2681⟩⟩,⟨⟨(R u12 Z581 12),(R (R (R Z4019 u8 8) u72 72) u103 103),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨Z1402,(R Z5075 u84 84),Z1402,Z1402⟩,⟨Z2191,Z6270,Z2191,Z2191⟩,⟨(R Z2892 u128 128),Z7347,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R Z930 u84 84),Z4455,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u93 Z1530 93),(R Z5341 u84 84),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2302 45),Z6715,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u64 Z3169 64),Z7607,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z3546,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1146,(R (R Z4777 u8 8) u72 72),Z1146,Z1146⟩,⟨Z1837,(R Z5655 u103 103),Z1837,Z1837⟩,⟨(R u49 Z2527 49),Z6898,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z466,Z3767,Z466,Z466⟩,⟨Z1316,(R (R (R Z4846 u8 8) u72 72) u124 124),Z1316,Z1316⟩,⟨Z2036,Z5998,Z2036,Z2036⟩,⟨Z2762,Z7180,Z2762,Z2762⟩⟩,⟨⟨(R Z694 u16 16),Z4150,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u12 Z1423 12),(R Z5170 u103 103),(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨Z2222,Z6406,Z2222,Z2222⟩,⟨Z2965,Z7494,Z2965,Z2965⟩⟩,⟨⟨(R Z984 u84 84),(R Z4542 u124 124),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u93 Z1581 93),(R Z5386 u84 84),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2329,Z6748,Z2329,Z2329⟩,⟨(R u64 Z3280 64),Z7661,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u64 (R Z3285 u63 63) 64),Z7699,(R u1 Z5 1)⟩,⟨Z991,(R Z4558 u103 103),Z991,Z991⟩,⟨(R u127 (R u93 Z1592 93) 127),(R (R Z5400 u84 84) u124 124),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u45 Z2334 45),Z6758,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z194,Z3570,Z194,Z194⟩,⟨Z1153,(R (R Z4782 u8 8) u72 72),Z1153,Z1153⟩,⟨(R u98 Z1848 98),Z5661,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u113 (R u98 Z2551 98) 113),Z6920,(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩⟩,⟨⟨(R u12 Z475 12),Z3797,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1330,(R (R Z4852 u8 8) u72 72),Z1330,Z1330⟩,⟨Z2047,Z6022,Z2047,Z2047⟩,⟨Z2770,Z7206,Z2770,Z2770⟩⟩,⟨⟨(R u80 Z710 80),Z4167,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u12 Z1429 12),(R Z5199 u84 84),(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨Z2230,Z6426,Z2230,Z2230⟩,⟨Z2982,Z7501,Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3359,Z7797,(R u1 Z36 1)⟩,⟨Z1007,Z4651,Z1007,Z1007⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5465 u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2382,Z6803,Z2382,Z2382⟩⟩,⟨⟨(R Z269 u8 8),Z3620,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u119 Z1183 119),(R (R Z4800 u8 8) u72 72),(R u119 Z1183 119),(R u119 Z1183 119)⟩,⟨Z1864,Z5745,Z1864,Z1864⟩,⟨(R u113 Z2603 113),Z6975,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u12 Z522 12),Z3866,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1355,(R (R Z4871 u8 8) u72 72),Z1355,Z1355⟩,⟨(R u45 Z2084 45),Z6106,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u119 Z2817 119),Z7267,(R u119 Z2817 119),(R u119 Z2817 119)⟩⟩,⟨⟨Z776,(R Z4243 u124 124),Z776,Z776⟩,⟨(R u29 Z1476 29),Z5259,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u12 Z2246 12),Z6514,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u127 Z3037 127),Z7534,(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩⟩,⟨⟨⟨Z88,Z3458,Z88,Z88⟩,⟨Z1108,(R Z4722 u124 124),Z1108,Z1108⟩,⟨Z1765,Z5538,Z1765,Z1765⟩,⟨(R u64 Z2452 64),Z6832,(R u64 Z2452 64),(R u64 Z2452 64)⟩⟩,⟨⟨Z316,Z3688,Z316,Z316⟩,⟨Z1216,(R (R Z4817 u8 8) u72 72),Z1216,Z1216⟩,⟨Z1954,(R Z5811 u124 124),Z1954,Z1954⟩,⟨Z2651,Z7055,Z2651,Z2651⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z3994 u8 8) u72 72),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1385,(R (R Z4890 u8 8) u72 72),Z1385,Z1385⟩,⟨(R u98 Z2170 98),Z6198,(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨Z2859,Z7315,Z2859,Z2859⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4354,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1502 29),(R Z5313 u84 84),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2273,Z6642,Z2273,Z2273⟩,⟨(R u64 Z3065 64),Z7570,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3505,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1134,(R (R (R Z4765 u8 8) u72 72) u124 124),Z1134,Z1134⟩,⟨(R Z1815 u97 97),(R Z5595 u124 124),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u113 Z2510 113),Z6871,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3737,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u29 Z1255 29),(R (R Z4834 u8 8) u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1995,Z5907,Z1995,Z1995⟩,⟨(R u113 Z2714 113),Z7096,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z618,(R (R Z4034 u8 8) u72 72),Z618,Z618⟩,⟨Z1410,Z5106,Z1410,Z1410⟩,⟨Z2209,Z6354,Z2209,Z2209⟩,⟨(R u113 Z2928 113),Z7371,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z936,Z4487,Z936,Z936⟩,⟨(R u93 Z1535 93),(R (R Z5360 u84 84) u124 124),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2313 109),Z6724,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R Z3205 u125 125) u128 128),Z7620,(R (R Z3205 u125 125) u128 128),(R (R Z3205 u125 125) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3320,Z7712,(R u1 Z18 1)⟩,⟨Z995,Z4595,Z995,Z995⟩,⟨Z1606,(R (R Z5412 u84 84) u124 124),Z1606,Z1606⟩,⟨(R u45 Z2338 45),Z6771,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3577,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1169,(R (R (R Z4787 u8 8) u72 72) u84 84),Z1169,Z1169⟩,⟨Z1852,(R Z5702 u124 124),Z1852,Z1852⟩,⟨(R u113 Z2555 113),Z6950,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z502,Z3808,Z502,Z502⟩,⟨Z1337,(R (R (R Z4856 u8 8) u72 72) u124 124),Z1337,Z1337⟩,⟨(R Z2055 u8 8),Z6046,(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨Z2774,Z7224,Z2774,Z2774⟩⟩,⟨⟨Z724,Z4183,Z724,Z724⟩,⟨Z1440,Z5211,Z1440,Z1440⟩,⟨Z2234,Z6450,Z2234,Z2234⟩,⟨Z2992,Z7506,Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3382,Z7810,(R u1 Z41 1)⟩,⟨(R u29 Z1044 29),Z4667,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u98 Z1751 98),(R Z5482 u103 103),(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨(R u45 Z2393 45),Z6811,(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨Z283,Z3647,Z283,Z283⟩,⟨(R u119 Z1192 119),(R (R Z4804 u8 8) u72 72),(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R u45 Z1885 45),(R Z5762 u103 103),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R u119 (R u113 Z2613 113) 119),Z7002,(R u119 (R u113 Z2613 113) 119),(R u119 (R u113 Z2613 113) 119)⟩⟩,⟨⟨Z531,Z3878,Z531,Z531⟩,⟨Z1359,(R (R (R Z4876 u8 8) u72 72) u103 103),Z1359,Z1359⟩,⟨(R u109 Z2121 109),Z6115,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u127 (R u119 Z2828 119) 127),Z7275,(R u127 (R u119 Z2828 119) 127),(R u127 (R u119 Z2828 119) 127)⟩⟩,⟨⟨(R u80 Z819 80),(R Z4265 u84 84),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u93 Z1485 93),Z5266,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u12 Z2251 12),Z6575,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u127 Z3044 127),Z7541,(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3464,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1116,(R (R Z4753 u8 8) u72 72),Z1116,Z1116⟩,⟨Z1783,Z5547,Z1783,Z1783⟩,⟨(R u80 Z2474 80),Z6837,(R u80 Z2474 80),(R u80 Z2474 80)⟩⟩,⟨⟨(R Z323 u8 8),Z3707,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R Z1226 u8 8),(R (R Z4821 u8 8) u72 72),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u98 Z1961 98),(R Z5823 u103 103),(R u98 Z1961 98),(R u98 Z1961 98)⟩,⟨Z2666,Z7061,Z2666,Z2666⟩⟩,⟨⟨(R u12 Z568 12),(R (R Z4007 u8 8) u72 72),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨Z1392,(R (R (R Z4895 u8 8) u72 72) u124 124),Z1392,Z1392⟩,⟨(R u98 Z2177 98),Z6214,(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨(R u119 Z2870 119),Z7326,(R u119 Z2870 119),(R u119 Z2870 119)⟩⟩,⟨⟨Z905,Z4399,Z905,Z905⟩,⟨(R u29 Z1507 29),(R Z5318 u84 84),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R Z2292 u76 76) u124 124),Z6666,(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨(R u64 Z3070 64),Z7579,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3531,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1138,(R (R Z4770 u8 8) u72 72),Z1138,Z1138⟩,⟨Z1824,Z5615,Z1824,Z1824⟩,⟨(R u113 Z2515 113),Z6885,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3756,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1281 93),(R (R Z4839 u8 8) u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2001 u55 55),Z5962,(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨Z2734,Z7121,Z2734,Z2734⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4042 u8 8) u72 72),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1414,(R Z5135 u124 124),Z1414,Z1414⟩,⟨Z2213,Z6370,Z2213,Z2213⟩,⟨(R Z2942 u125 125),Z7378,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z959,Z4519,Z959,Z959⟩,⟨(R u29 Z1554 29),(R (R Z5370 u84 84) u124 124),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2318 109),Z6734,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3209 u125 125),Z7635,(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3335,Z7770,(R u65 Z22 65)⟩,⟨Z999,(R Z4611 u124 124),Z999,Z999⟩,⟨(R u80 Z1638 80),Z5427,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u109 Z2358 109),Z6793,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R u65 Z239 65),Z3591,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1173 u55 55),(R (R (R (R Z4791 u8 8) u72 72) u84 84) u103 103),(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R u98 Z1856 98),Z5721,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨Z2575,Z6954,Z2575,Z2575⟩⟩,⟨⟨(R Z507 u76 76),Z3847,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1345,(R (R Z4861 u8 8) u72 72),Z1345,Z1345⟩,⟨Z2070,Z6066,Z2070,Z2070⟩,⟨Z2778,Z7241,Z2778,Z2778⟩⟩,⟨⟨(R Z747 u16 16),Z4214,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),Z5224,(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,⟨Z2238,Z6470,Z2238,Z2238⟩,⟨(R Z2996 u124 124),Z7513,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3432,Z7834,(R u65 Z64 65)⟩,⟨(R u93 Z1077 93),Z4687,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u98 Z1755 98),(R Z5506 u124 124),(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R u127 (R u109 Z2411 109) 127),Z6818,(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩⟩,⟨⟨Z293,Z3672,Z293,Z293⟩,⟨Z1201,(R (R Z4808 u8 8) u72 72),Z1201,Z1201⟩,⟨Z1924,Z5772,Z1924,Z1924⟩,⟨(R u113 Z2617 113),Z7016,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z554,Z3892,Z554,Z554⟩,⟨Z1370,(R (R (R (R Z4880 u8 8) u72 72) u103 103) u124 124),Z1370,Z1370⟩,⟨Z2136,Z6138,Z2136,Z2136⟩,⟨(R u64 Z2851 64),Z7285,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z4314,(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨(R u93 Z1490 93),Z5283,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u12 Z2257 12),Z6594,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3055,Z7547,Z3055,Z3055⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3489,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1122,(R (R Z4757 u8 8) u72 72),Z1122,Z1122⟩,⟨Z1789,(R Z5556 u124 124),Z1789,Z1789⟩,⟨(R u49 Z2490 49),Z6851,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z347 u72 72),Z3716,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1236,(R (R Z4826 u8 8) u72 72),Z1236,Z1236⟩,⟨(R u98 Z1967 98),(R Z5840 u124 124),(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨(R (R Z2678 u84 84) u124 124),Z7086,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R u12 Z575 12),(R (R Z4015 u8 8) u72 72),(R u12 Z575 12),(R u12 Z575 12)⟩,⟨Z1396,(R (R (R Z4901 u8 8) u72 72) u124 124),Z1396,Z1396⟩,⟨(R u98 Z2182 98),Z6250,(R u98 Z2182 98),(R u98 Z2182 98)⟩,⟨Z2879,Z7344,Z2879,Z2879⟩⟩,⟨⟨Z926,Z4427,Z926,Z926⟩,⟨(R u93 Z1527 93),(R Z5330 u84 84),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2298 45),Z6683,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7583,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3540,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1143,(R (R Z4774 u8 8) u72 72),Z1143,Z1143⟩,⟨Z1828,(R Z5630 u103 103),Z1828,Z1828⟩,⟨(R u49 Z2523 49),Z6892,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z459,Z3762,Z459,Z459⟩,⟨(R u93 Z1293 93),(R (R Z4843 u8 8) u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2031,Z5982,Z2031,Z2031⟩,⟨Z2750,Z7152,Z2750,Z2750⟩⟩,⟨⟨Z671,Z4139,Z671,Z671⟩,⟨Z1420,(R Z5154 u124 124),Z1420,Z1420⟩,⟨Z2218,Z6382,Z2218,Z2218⟩,⟨Z2958,Z7490,Z2958,Z2958⟩⟩,⟨⟨Z980,Z4535,Z980,Z980⟩,⟨(R u29 Z1565 29),(R Z5376 u84 84),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2324 109),Z6742,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u64 Z3277 64),Z7654,(R u64 Z3277 64),(R u64 Z3277 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3351,Z7779,(R u65 Z28 65)⟩,⟨Z1003,(R Z4627 u103 103),Z1003,Z1003⟩,⟨(R u80 Z1646 80),Z5441,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u109 Z2362 109),Z6798,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z256,Z3613,Z256,Z256⟩,⟨(R u119 Z1178 119),(R (R (R Z4795 u8 8) u72 72) u84 84),(R u119 Z1178 119),(R u119 Z1178 119)⟩,⟨(R u98 Z1860 98),(R (R Z5729 u103 103) u124 124),(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R u49 Z2589 49),Z6964,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z512,Z3857,Z512,Z512⟩,⟨Z1350,(R (R Z4866 u8 8) u72 72),Z1350,Z1350⟩,⟨(R (R Z2080 u72 72) u103 103),Z6078,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2782,Z7258,Z2782,Z2782⟩⟩,⟨⟨(R u80 Z756 80),Z4227,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u29 Z1469 29),Z5247,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2242,Z6498,Z2242,Z2242⟩,⟨Z3015,Z7517,Z3015,Z3015⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3452,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1095,(R Z4710 u124 124),Z1095,Z1095⟩,⟨(R u98 (R Z1760 u97 97) 98),Z5523,(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,⟨(R u127 (R u109 Z2424 109) 127),Z6823,(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩⟩,⟨⟨(R Z297 u72 72),Z3679,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1206,(R (R Z4813 u8 8) u72 72),Z1206,Z1206⟩,⟨(R Z1947 u34 34),Z5798,(R Z1947 u34 34),(R Z1947 u34 34)⟩,⟨Z2647,Z7028,Z2647,Z2647⟩⟩,⟨⟨Z558,(R (R Z3983 u8 8) u72 72),Z558,Z558⟩,⟨Z1381,(R (R Z4885 u8 8) u72 72),Z1381,Z1381⟩,⟨Z2159,Z6158,Z2159,Z2159⟩,⟨(R u64 Z2855 64),Z7311,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4334,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1496 93),Z5298,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u12 Z2262 12),Z6618,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3060,Z7554,Z3060,Z3060⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3498,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1128,(R (R Z4761 u8 8) u72 72),Z1128,Z1128⟩,⟨Z1811,(R Z5569 u124 124),Z1811,Z1811⟩,⟨(R u49 Z2505 49),Z6863,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3724,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R Z1251 u72 72),(R (R (R Z4830 u8 8) u72 72) u103 103),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z1978,(R Z5863 u124 124),Z1978,Z1978⟩,⟨(R u49 Z2687 49),Z7090,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u12 Z585 12),(R (R Z4023 u8 8) u72 72),(R u12 Z585 12),(R u12 Z585 12)⟩,⟨Z1406,(R Z5081 u84 84),Z1406,Z1406⟩,⟨Z2197,Z6274,Z2197,Z2197⟩,⟨Z2893,Z7348,Z2893,Z2893⟩⟩,⟨⟨(R Z931 u84 84),(R Z4458 u124 124),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u93 Z1531 93),(R Z5345 u84 84),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2303 45),Z6718,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u64 Z3170 64),Z7612,(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z3547,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1147,(R (R Z4778 u8 8) u72 72),Z1147,Z1147⟩,⟨Z1838,Z5656,Z1838,Z1838⟩,⟨(R u49 Z2529 49),Z6906,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u12 Z470 12),Z3773,(R u12 Z470 12),(R u12 Z470 12)⟩,⟨Z1321,(R (R Z4847 u8 8) u72 72),Z1321,Z1321⟩,⟨Z2038,Z6002,Z2038,Z2038⟩,⟨Z2763,Z7181,Z2763,Z2763⟩⟩,⟨⟨(R Z695 u16 16),Z4155,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u12 Z1425 12),(R Z5175 u124 124),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨Z2223,Z6407,Z2223,Z2223⟩,⟨Z2968,Z7495,Z2968,Z2968⟩⟩,⟨⟨(R Z985 u84 84),(R Z4543 u124 124),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u93 Z1582 93),(R (R Z5387 u84 84) u124 124),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2330 45),Z6753,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u64 Z3281 64),Z7667,(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u64 (R Z3286 u63 63) 64),Z7703,(R u1 Z6 1)⟩,⟨Z992,Z4575,Z992,Z992⟩,⟨(R u93 Z1593 93),(R Z5401 u84 84),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2335 45),Z6759,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3572,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1154,(R (R (R Z4784 u8 8) u72 72) u84 84),Z1154,Z1154⟩,⟨Z1849,(R Z5669 u124 124),Z1849,Z1849⟩,⟨(R u113 Z2552 113),Z6925,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z478,Z3799,Z478,Z478⟩,⟨Z1333,(R (R Z4853 u8 8) u72 72),Z1333,Z1333⟩,⟨Z2051,Z6030,Z2051,Z2051⟩,⟨Z2771,Z7207,Z2771,Z2771⟩⟩,⟨⟨(R u80 Z711 80),Z4171,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u12 Z1430 12),(R Z5204 u84 84),(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨Z2231,Z6430,Z2231,Z2231⟩,⟨Z2989,Z7503,Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3363,Z7798,(R u1 Z37 1)⟩,⟨Z1008,Z4655,Z1008,Z1008⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5469,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u45 Z2383 45),Z6806,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R Z270 u8 8),Z3642,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u119 Z1184 119),(R (R Z4801 u8 8) u72 72),(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨Z1869,(R Z5747 u124 124),Z1869,Z1869⟩,⟨(R u113 Z2604 113),Z6976,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z524,Z3868,Z524,Z524⟩,⟨Z1356,(R (R Z4872 u8 8) u72 72),Z1356,Z1356⟩,⟨(R u45 Z2095 45),Z6107,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u127 (R u119 Z2818 119) 127),Z7269,(R u127 (R u119 Z2818 119) 127),(R u127 (R u119 Z2818 119) 127)⟩⟩,⟨⟨(R u80 Z806 80),Z4247,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u29 Z1477 29),(R Z5260 u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2248,Z6526,Z2248,Z2248⟩,⟨(R u127 Z3038 127),Z7537,(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3460,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1111,(R Z4723 u124 124),Z1111,Z1111⟩,⟨Z1770,(R Z5539 u124 124),Z1770,Z1770⟩,⟨(R Z2457 u16 16),Z6833,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z320,Z3689,Z320,Z320⟩,⟨Z1219,(R (R (R Z4818 u8 8) u72 72) u103 103),Z1219,Z1219⟩,⟨(R u98 Z1956 98),(R Z5814 u124 124),(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨Z2652,Z7056,Z2652,Z2652⟩⟩,⟨⟨(R Z563 u76 76),(R (R Z3995 u8 8) u72 72),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1388,(R (R (R Z4891 u8 8) u72 72) u124 124),Z1388,Z1388⟩,⟨(R u98 Z2171 98),Z6202,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨(R u64 Z2860 64),Z7320,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨Z883,(R Z4359 u124 124),Z883,Z883⟩,⟨(R u29 Z1503 29),(R Z5314 u84 84),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2279,Z6646,Z2279,Z2279⟩,⟨Z3066,Z7571,Z3066,Z3066⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3506,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1135,(R (R Z4766 u8 8) u72 72),Z1135,Z1135⟩,⟨(R (R Z1817 u97 97) u103 103),(R Z5605 u124 124),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R u113 Z2511 113),Z6872,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3738,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u29 Z1260 29),(R (R (R Z4835 u8 8) u72 72) u124 124),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R Z1998 u55 55),Z5935,(R Z1998 u55 55),(R Z1998 u55 55)⟩,⟨(R u119 (R u113 Z2719 113) 119),Z7101,(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4035 u8 8) u72 72),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1411,Z5111,Z1411,Z1411⟩,⟨Z2210,Z6358,Z2210,Z2210⟩,⟨(R u113 Z2933 113),Z7372,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z941,Z4491,Z941,Z941⟩,⟨(R u93 Z1536 93),(R Z5361 u84 84),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2314 109),Z6725,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R Z3206 u125 125) u128 128),Z7621,(R (R Z3206 u125 125) u128 128),(R (R Z3206 u125 125) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3325,Z7718,(R u65 Z19 65)⟩,⟨Z996,Z4599,Z996,Z996⟩,⟨(R u64 Z1624 64),(R Z5413 u84 84),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u45 Z2339 45),Z6772,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3578,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1170 u55 55),(R (R (R Z4788 u8 8) u72 72) u84 84),(R Z1170 u55 55),(R Z1170 u55 55)⟩,⟨Z1853,(R Z5705 u124 124),Z1853,Z1853⟩,⟨(R u113 (R u98 Z2556 98) 113),Z6951,(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩⟩,⟨⟨Z503,Z3823,Z503,Z503⟩,⟨Z1342,(R (R Z4857 u8 8) u72 72),Z1342,Z1342⟩,⟨(R Z2056 u8 8),Z6050,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2775,Z7235,Z2775,Z2775⟩⟩,⟨⟨Z741,Z4199,Z741,Z741⟩,⟨(R (R Z1460 u76 76) u84 84),Z5216,(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨Z2235,Z6458,Z2235,Z2235⟩,⟨(R Z2993 u124 124),Z7507,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3384,Z7818,(R u1 Z43 1)⟩,⟨(R u29 Z1056 29),Z4675,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u98 Z1752 98),(R Z5491 u124 124),(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R u45 Z2395 45),Z6812,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z290,Z3649,Z290,Z290⟩,⟨(R u119 Z1193 119),(R (R (R Z4805 u8 8) u72 72) u103 103),(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R u109 Z1905 109),(R Z5764 u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u119 (R u113 Z2614 113) 119),Z7003,(R u119 (R u113 Z2614 113) 119),(R u119 (R u113 Z2614 113) 119)⟩⟩,⟨⟨Z538,Z3879,Z538,Z538⟩,⟨Z1360,(R (R (R Z4877 u8 8) u72 72) u103 103),Z1360,Z1360⟩,⟨(R u109 Z2122 109),Z6118,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u127 (R u119 Z2831 119) 127),Z7276,(R u127 (R u119 Z2831 119) 127),(R u127 (R u119 Z2831 119) 127)⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),(R Z4298 u84 84),(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u93 Z1486 93),(R Z5274 u124 124),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u12 Z2252 12),Z6578,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R Z3049 u124 124),Z7543,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3465,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1117,(R (R Z4754 u8 8) u72 72),Z1117,Z1117⟩,⟨Z1786,Z5549,Z1786,Z1786⟩,⟨(R u80 Z2476 80),Z6848,(R u80 Z2476 80),(R u80 Z2476 80)⟩⟩,⟨⟨(R Z325 u8 8),Z3708,(R Z325 u8 8),(R Z325 u8 8)⟩,⟨(R Z1227 u8 8),(R (R Z4822 u8 8) u72 72),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u98 Z1962 98),(R (R Z5825 u103 103) u124 124),(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨(R Z2675 u124 124),Z7082,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u12 Z569 12),(R (R Z4010 u8 8) u72 72),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨Z1393,(R (R Z4896 u8 8) u72 72),Z1393,Z1393⟩,⟨Z2178,Z6238,Z2178,Z2178⟩,⟨(R u119 Z2872 119),Z7329,(R u119 Z2872 119),(R u119 Z2872 119)⟩⟩,⟨⟨Z906,Z4403,Z906,Z906⟩,⟨(R u29 Z1508 29),(R (R Z5319 u84 84) u103 103),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R Z2293 u76 76) u124 124),Z6678,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R u64 Z3071 64),Z7580,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩⟩,⟨⟨⟨Z139,Z3533,Z139,Z139⟩,⟨Z1139,(R (R Z4771 u8 8) u72 72),Z1139,Z1139⟩,⟨Z1825,Z5621,Z1825,Z1825⟩,⟨(R u113 Z2517 113),Z6887,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3758,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1286 93),(R (R Z4840 u8 8) u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2002 u55 55),Z5966,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨Z2742,Z7122,Z2742,Z2742⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4043 u8 8) u72 72),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u12 Z1416 12),Z5139,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2214,Z6371,Z2214,Z2214⟩,⟨Z2946,Z7383,Z2946,Z2946⟩⟩,⟨⟨Z960,(R Z4523 u103 103),Z960,Z960⟩,⟨(R u29 Z1555 29),(R Z5371 u84 84),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2319 109),Z6735,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),Z7637,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3337,Z7771,(R u65 Z24 65)⟩,⟨Z1000,Z4615,Z1000,Z1000⟩,⟨(R u80 Z1640 80),(R Z5428 u124 124),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u109 Z2359 109),Z6794,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z244,Z3593,Z244,Z244⟩,⟨(R Z1174 u55 55),(R (R (R Z4792 u8 8) u72 72) u84 84),(R Z1174 u55 55),(R Z1174 u55 55)⟩,⟨(R u98 Z1857 98),(R Z5722 u124 124),(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u49 Z2577 49),Z6956,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z508 u76 76),Z3854,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1347,(R (R Z4863 u8 8) u72 72),Z1347,Z1347⟩,⟨Z2073,Z6070,Z2073,Z2073⟩,⟨Z2779,Z7243,Z2779,Z2779⟩⟩,⟨⟨(R Z748 u16 16),Z4215,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R (R Z1464 u76 76) u84 84) u124 124),(R Z5232 u124 124),(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R (R Z1464 u76 76) u84 84) u124 124)⟩,⟨Z2239,Z6474,Z2239,Z2239⟩,⟨(R Z2998 u124 124),Z7514,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3433,Z7835,(R u98 (R u65 Z65 65) 98)⟩,⟨(R u93 Z1082 93),Z4695,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u98 Z1756 98),Z5512,(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨(R u109 Z2412 109),Z6820,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R Z294 u72 72),Z3674,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1202,(R (R Z4809 u8 8) u72 72),Z1202,Z1202⟩,⟨Z1940,(R Z5776 u124 124),Z1940,Z1940⟩,⟨Z2628,Z7017,Z2628,Z2628⟩⟩,⟨⟨Z555,Z3935,Z555,Z555⟩,⟨Z1374,(R (R (R Z4881 u8 8) u72 72) u103 103),Z1374,Z1374⟩,⟨Z2152,Z6142,Z2152,Z2152⟩,⟨Z2852,Z7307,Z2852,Z2852⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z4318,(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u93 Z1491 93),(R Z5286 u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u12 Z2258 12),Z6602,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨(R u64 Z3057 64),Z7549,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3491,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1124,(R (R Z4758 u8 8) u72 72),Z1124,Z1124⟩,⟨Z1799,Z5557,Z1799,Z1799⟩,⟨(R u49 Z2492 49),Z6856,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3718,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1242,(R (R Z4827 u8 8) u72 72),Z1242,Z1242⟩,⟨(R u98 Z1968 98),(R Z5847 u124 124),(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R (R Z2679 u84 84) u124 124),Z7087,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨(R u12 Z579 12),(R (R (R Z4017 u8 8) u72 72) u103 103),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1400,(R Z5057 u84 84),Z1400,Z1400⟩,⟨Z2185,Z6258,Z2185,Z2185⟩,⟨Z2882,Z7345,Z2882,Z2882⟩⟩,⟨⟨Z927,Z4435,Z927,Z927⟩,⟨(R u93 Z1528 93),(R Z5333 u84 84),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2299 45),Z6702,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7599,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3542,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1144,(R (R Z4775 u8 8) u72 72),Z1144,Z1144⟩,⟨Z1835,(R Z5647 u124 124),Z1835,Z1835⟩,⟨(R u49 Z2524 49),Z6894,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u12 Z460 12),Z3763,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1304,(R (R Z4844 u8 8) u72 72),Z1304,Z1304⟩,⟨Z2032,Z5986,Z2032,Z2032⟩,⟨Z2751,Z7165,Z2751,Z2751⟩⟩,⟨⟨(R Z692 u16 16),Z4143,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u12 Z1421 12),Z5163,(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨Z2219,Z6394,Z2219,Z2219⟩,⟨Z2959,Z7492,Z2959,Z2959⟩⟩,⟨⟨Z981,Z4538,Z981,Z981⟩,⟨(R u29 Z1567 29),(R Z5377 u84 84),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2326 109),Z6743,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u64 Z3278 64),Z7655,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3352,Z7782,(R u65 Z29 65)⟩,⟨Z1004,(R Z4635 u103 103),Z1004,Z1004⟩,⟨(R u80 Z1649 80),(R Z5451 u124 124),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u109 Z2363 109),Z6799,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z264,Z3614,Z264,Z264⟩,⟨Z1179,(R (R (R (R Z4796 u8 8) u72 72) u84 84) u124 124),Z1179,Z1179⟩,⟨Z1861,(R Z5735 u124 124),Z1861,Z1861⟩,⟨(R u49 Z2590 49),Z6965,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u12 Z513 12),Z3860,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨Z1352,(R (R (R Z4868 u8 8) u72 72) u103 103),Z1352,Z1352⟩,⟨(R (R Z2081 u72 72) u103 103),Z6082,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2783,Z7259,Z2783,Z2783⟩⟩,⟨⟨(R u80 Z757 80),Z4231,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u29 Z1470 29),Z5253,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2243,Z6501,Z2243,Z2243⟩,⟨(R Z3020 u63 63),Z7531,(R Z3020 u63 63),(R Z3020 u63 63)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3454,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1096,(R Z4711 u124 124),Z1096,Z1096⟩,⟨(R u98 (R Z1761 u97 97) 98),Z5527,(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨Z2435,Z6826,Z2435,Z2435⟩⟩,⟨⟨Z298,Z3680,Z298,Z298⟩,⟨Z1210,(R (R Z4814 u8 8) u72 72),Z1210,Z1210⟩,⟨Z1948,(R Z5799 u124 124),Z1948,Z1948⟩,⟨Z2648,Z7029,Z2648,Z2648⟩⟩,⟨⟨(R Z559 u76 76),(R (R (R Z3986 u8 8) u72 72) u84 84),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1382,(R (R (R Z4886 u8 8) u72 72) u124 124),Z1382,Z1382⟩,⟨(R Z2161 u34 34),Z6162,(R Z2161 u34 34),(R Z2161 u34 34)⟩,⟨Z2856,Z7312,Z2856,Z2856⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4338 u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5307 u124 124),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2263,Z6622,Z2263,Z2263⟩,⟨Z3061,Z7555,Z3061,Z3061⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3500,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1131,(R (R Z4762 u8 8) u72 72),Z1131,Z1131⟩,⟨(R (R Z1812 u97 97) u103 103),(R Z5581 u124 124),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u113 Z2506 113),Z6864,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z352 u103 103),Z3729,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R (R Z1252 u72 72) u84 84),(R (R Z4831 u8 8) u72 72),(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨Z1982,Z5864,Z1982,Z1982⟩,⟨(R Z2705 u55 55),Z7092,(R Z2705 u55 55),(R Z2705 u55 55)⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R (R Z4027 u8 8) u72 72),(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨Z1407,Z5089,Z1407,Z1407⟩,⟨Z2198,Z6282,Z2198,Z2198⟩,⟨(R u49 Z2895 49),Z7350,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z932 u84 84),(R Z4459 u124 124),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u93 Z1532 93),(R (R Z5349 u84 84) u124 124),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2304 45),Z6719,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u64 Z3171 64),Z7613,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3550,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1148,(R (R Z4779 u8 8) u72 72),Z1148,Z1148⟩,⟨(R u98 Z1845 98),Z5657,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u49 Z2531 49),Z6910,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u12 Z471 12),Z3793,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1322,(R (R Z4849 u8 8) u72 72),Z1322,Z1322⟩,⟨Z2041,Z6006,Z2041,Z2041⟩,⟨Z2764,Z7183,Z2764,Z2764⟩⟩,⟨⟨Z696,(R Z4158 u103 103),Z696,Z696⟩,⟨Z1426,(R Z5187 u124 124),Z1426,Z1426⟩,⟨Z2224,Z6414,Z2224,Z2224⟩,⟨Z2970,Z7496,Z2970,Z2970⟩⟩,⟨⟨(R Z986 u84 84),Z4546,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u127 (R u93 Z1583 93) 127),(R (R Z5391 u84 84) u103 103),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u45 Z2331 45),Z6755,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u64 Z3282 64),Z7668,(R u64 Z3282 64),(R u64 Z3282 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32619 ok32619)
