import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s16986 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139646432968748) (lf 57349) (lf 57349)) (node (lf 1614019) (lf 828752495148040200) (lf 1614019) (lf 1614019)) (lf 68726792233005) (lf 100066497314846)) (node (node (lf 14295670933) (lf 112156629106734) (lf 14295670933) (lf 14295670933)) (node (lf 59928820162573) (lf 6125057705276382412822) (lf 59928820162573) (lf 59928820162573)) (lf 136905775538391) (lf 100062001127478)) (node (node (lf 57728185999397) (lf 1144026463994478656) (lf 57728185999397) (lf 57728185999397)) (node (lf 48934106603593) (lf 882806687940509752) (lf 48934106603593) (lf 48934106603593)) (lf 3293443) (lf 3087368222)) (node (node (lf 9076653869361651925142) (lf 1044925283906158628) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1925351) (lf 3457359) (lf 1135024762163740702))) (node (node (node (lf 1335435) (lf 1135023662652096556) (lf 1335435) (lf 1335435)) (node (lf 1630279) (lf 101160438923272) (lf 1630279) (lf 1630279)) (lf 1958121) (lf 16644595742)) (node (node (lf 1515671) (lf 139654620758062) (lf 1515671) (lf 1515671)) (node (lf 12322848423588385046542) (lf 7305739405685070168100) (lf 12322848423588385046542) (lf 12322848423588385046542)) (lf 136905775554745) (lf 918844288233209928)) (node (node (lf 25841409253391) (lf 918844281589432392) (lf 25841409253391) (lf 25841409253391)) (node (lf 1827019) (lf 891820484265033796) (lf 1827019) (lf 1827019)) (lf 3293463) (lf 112155286683678)) (node (node (lf 1007677) (lf 1130512371275055172) (lf 1007677) (lf 1007677)) (lf 16443613413) (lf 3375457) (lf 100062001020968))) (node (node (node (lf 2617434119) (lf 954862082686615598) (lf 2617434119) (lf 2617434119)) (node (lf 57729796874311) (lf 17180524552) (lf 57729796874311) (lf 57729796874311)) (lf 68727329300533) (lf 109962102112300)) (node (node (lf 352291) (lf 9371864822732938641460) (lf 352291) (lf 352291)) (node (lf 64327403610181) (lf 90165859713060) (lf 64327403610181) (lf 64327403610181)) (lf 2089211) (lf 1135019264605519939)) (node (node (lf 64324987412517) (lf 9372081008709192351820) (lf 64324987412517) (lf 64324987412517)) (node (lf 14832804045) (lf 140753058463824) (lf 14832804045) (lf 14832804045)) (lf 3457321) (lf 900819985864507422)) (node (node (lf 532541) (lf 140750776918086) (lf 532541) (lf 532541)) (lf 16577798375) (lf 3195253) (lf 98959536537644))) (node (node (node (lf 25840603750411) (lf 112155286831150) (lf 25840603750411) (lf 25840603750411)) (node (lf 127556839325892) (lf 5906235404) (lf 127556839325892) (lf 127556839325892)) (lf 139104664461493) (lf 139648916504622)) (node (node (lf 30239321546759) (lf 9371864823832450269238) (lf 30239321546759) (lf 30239321546759)) (node (lf 65426915254343) (lf 1153056755543883812) (lf 65426915254343) (lf 65426915254343)) (lf 9445881521099734106334) (lf 16643784771)) (node (node (lf 31339772698647) (lf 138001997414408) (lf 31339772698647) (lf 31339772698647)) (lf 12986944728738600517712) (lf 3440955) (lf 963880277192015902)) (node (node (lf 8523341879) (lf 140754334580840) (lf 8523341879) (lf 8523341879)) (lf 15638257865) (lf 3383707) (lf 136351521865772)))) (node (node (node (node (lf 286739) (lf 109957605818412) (lf 286739) (lf 286739)) (node (lf 46734412161093) (lf 1062939679260966920) (lf 46734412161093) (lf 46734412161093)) (lf 16980484325) (lf 109964249595934)) (node (node (lf 47830836371475) (lf 963886874261880878) (lf 47830836371475) (lf 47830836371475)) (node (lf 130305886871749) (lf 8560027923010472411158) (lf 130305886871749) (lf 130305886871749)) (lf 140204444672183) (lf 112155286855744)) (node (node (lf 10920940896786378440740) (lf 1135023662652096576) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 1549291054346977352) (lf 8560181064089500958776) (lf 1549291054346977352) (lf 1549291054346977352)) (lf 3514795) (lf 109955994976286)) (node (node (lf 1515577) (lf 1130512369261789222) (lf 1515577) (lf 1515577)) (lf 8929278100447367282850) (lf 3391829) (lf 139646433230878))) (node (node (node (lf 1409359877) (lf 1135024762163740716) (lf 1409359877) (lf 1409359877)) (node (lf 118210990497927) (lf 891820483057057800) (lf 118210990497927) (lf 118210990497927)) (lf 2105581) (lf 139646432993310)) (node (node (lf 1269899) (lf 900818886352961588) (lf 1269899) (lf 1269899)) (node (lf 6510223437) (lf 8781478931584518651940) (lf 6510223437) (lf 6510223437)) (lf 141303956283577) (lf 136352864206915)) (node (node (lf 11142328850567594852366) (lf 1135017065582428232) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 2056395) (lf 140750642348100) (lf 2056395) (lf 2056395)) (lf 3440925) (lf 16643375134)) (node (node (lf 1564861) (lf 1130533261996294212) (lf 1564861) (lf 1564861)) (lf 16443547813) (lf 3514795) (lf 963880277192015912))) (node (node (node (lf 13356032135) (lf 1135006070465789998) (lf 13356032135) (lf 13356032135)) (node (lf 57729259986953) (lf 1099005860212703240) (lf 57729259986953) (lf 57729259986953)) (lf 139104933028083) (lf 16643358755)) (node (node (lf 1400995) (lf 1144013269855109172) (lf 1400995) (lf 1400995)) (node (lf 102762089264516544363790356) (lf 1107975676206120996) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 14020088513050675216444) (lf 116554675683395)) (node (node (lf 93089501971846011145191444) (lf 1144030862041153620) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 794719) (lf 3457325) (lf 136351656099870)) (node (node (lf 8389107765) (lf 138004547862608) (lf 8389107765) (lf 8389107765)) (lf 16040911047) (lf 3309943) (lf 112155286683692))) (node (node (node (lf 1543675923) (lf 16643522606) (lf 1543675923) (lf 1543675923)) (node (lf 15570903238) (lf 90165322481678) (lf 15570903238) (lf 15570903238)) (lf 9298276040563618513076) (lf 900818892459933748)) (node (node (lf 88859811120685952352403462) (lf 1135007169977778230) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 65426780905495) (lf 9002839861568947552294) (lf 65426780905495) (lf 65426780905495)) (lf 9408965512754617893054) (lf 138555109433468)) (node (node (lf 65424633159703) (lf 138004547862536) (lf 65424633159703) (lf 65424633159703)) (lf 1585320401323098192) (lf 3408193) (lf 1144024264971190302)) (node (node (lf 17114325175) (lf 140753863925876) (lf 17114325175) (lf 17114325175)) (lf 1117020816129425608) (lf 3506559) (lf 900819985864507436)))) (node (node (node (node (lf 1138821) (lf 954875276826345516) (lf 1138821) (lf 1138821)) (node (lf 117111747322053) (lf 91264834125832) (lf 117111747322053) (lf 117111747322053)) (lf 1135037413930598604) (lf 116559171977246)) (node (node (lf 10256777044238822162438) (lf 1144030862041055278) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 129756131049668) (lf 6789149506826970382372) (lf 129756131049668) (lf 129756131049668)) (lf 140204310421719) (lf 6442999872)) (node (node (lf 90068884478223274941366282) (lf 1135024762163740736) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1007709) (lf 1098979471933505592) (lf 1007709) (lf 1007709)) (lf 3293449) (lf 6442811422)) (node (node (lf 35737953542185) (lf 1130533259983028262) (lf 35737953542185) (lf 35737953542185)) (lf 7047258181) (lf 3539287) (lf 6442811432))) (node (node (node (lf 11074183301) (lf 139646433230892) (lf 11074183301) (lf 11074183301)) (node (lf 8486466154191170060422) (lf 140750642249736) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 7852679219) (lf 100066497314856)) (node (node (lf 1279072875734794252) (lf 1135006070465888308) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 5839167571) (lf 882795692287361060) (lf 5839167571) (lf 5839167571)) (lf 9445854497302812360888) (lf 1144024264971190339)) (node (node (lf 12148170899) (lf 9371900864724097204300) (lf 12148170899) (lf 12148170899)) (node (lf 8389402717) (lf 108857557385286) (lf 8389402717) (lf 8389402717)) (lf 3359007) (lf 900818886352863262)) (node (node (lf 1564851) (lf 138001997496390) (lf 1564851) (lf 1564851)) (lf 7986815079) (lf 3260771) (lf 1135019264605519912))) (node (node (node (lf 1188989886728839172) (lf 918834384642424878) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 57730333745221) (lf 747687700647411724) (lf 57730333745221) (lf 57730333745221)) (lf 139104664576181) (lf 10939269166)) (node (node (lf 98967120789636) (lf 100062001102902) (lf 98967120789636) (lf 98967120789636)) (node (lf 134704470204565) (lf 140748494929956) (lf 134704470204565) (lf 134704470204565)) (lf 9445872513900345131228) (lf 1135023662652096579)) (node (node (lf 134702859460773) (lf 139654620758112) (lf 134702859460773) (lf 134702859460773)) (lf 8523604055) (lf 3522863) (lf 116553870213150)) (node (node (lf 16980091061) (lf 17180876880) (lf 16980091061) (lf 16980091061)) (lf 15503777959) (lf 3219847) (lf 16643375148))) (node (node (node (lf 3556941843) (lf 954873077803057198) (lf 3556941843) (lf 3556941843)) (node (lf 15772262603) (lf 140748494503950) (lf 15772262603) (lf 15772262603)) (lf 2023543) (lf 98966986031156)) (node (node (lf 1035927981061849222) (lf 136352864206912) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 103367511432038389123694614) (lf 1044926379995103270) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 17249050873) (lf 1144052852273938499)) (node (node (lf 135802102669491) (lf 138001863180300) (lf 135802102669491) (lf 135802102669491)) (lf 843843) (lf 3522881) (lf 136353132675102)) (node (node (lf 1441187619047702584) (lf 17179967496) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 15906726091) (lf 100066497421366) (lf 1144014369366392876)))) (node (node (node (node (lf 1138823) (lf 1135019264605519916) (lf 1138823) (lf 1138823)) (node (lf 8412670172896167502018) (lf 1098969576328445960) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 17114718443) (lf 6442999838)) (node (node (lf 14429642887) (lf 16643784750) (lf 14429642887) (lf 14429642887)) (node (lf 7449747527) (lf 8707610890496253411364) (lf 7449747527) (lf 7449747527)) (lf 140204310192311) (lf 138546787123235)) (node (node (lf 59926403915789) (lf 138555109113920) (lf 59926403915789) (lf 59926403915789)) (node (lf 1810635) (lf 1153051259327840312) (lf 1810635) (lf 1810635)) (lf 3277077) (lf 98959536537630)) (node (node (lf 16711622839) (lf 1130512370469748792) (lf 16711622839) (lf 16711622839)) (lf 7852564549) (lf 3391835) (lf 16643375144))) (node (node (node (lf 1543577607) (lf 819754091852234798) (lf 1543577607) (lf 1543577607)) (node (lf 48933166964805) (lf 140750776483848) (lf 48933166964805) (lf 48933166964805)) (lf 9224480056519836713138) (lf 10939531304)) (node (node (lf 10551960982613777367054) (lf 7896125296833490157620) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 16309215443) (lf 891802892078989348) (lf 16309215443) (lf 16309215443)) (lf 1153058410180968632) (lf 112156629106755)) (node (node (lf 8929043885775664726162) (lf 9371909871923351961676) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 761941) (lf 140750776631366) (lf 761941) (lf 761941)) (lf 3490079) (lf 98962489376798)) (node (node (lf 9224227824150015983770) (lf 1130534361642156102) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 7449927719) (lf 3309929) (lf 136353803845672))) (node (node (node (lf 3020005387) (lf 136351656099886) (lf 3020005387) (lf 3020005387)) (node (lf 48933703852041) (lf 140748628738060) (lf 48933703852041) (lf 48933703852041)) (lf 136905641205973) (lf 16644333614)) (node (node (lf 1026919682161262724) (lf 900819987475267638) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1098995421161226388) (lf 8781713118765142343716) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 9335178535360133824700) (lf 1135024764781297750)) (node (node (lf 9002857885867424759956) (lf 91269867290632) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 8523603999) (lf 3424567) (lf 138546787123230)) (node (node (lf 4362592287) (lf 17180876888) (lf 4362592287) (lf 4362592287)) (lf 13282128667113555558440) (lf 3473789) (lf 900818886352863276))) (node (node (node (lf 10182981059645083369476) (lf 1135017065582231598) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1679437) (lf 6789140490831622602772) (lf 1679437) (lf 1679437)) (lf 13798732086116386390102) (lf 1135006070465912884)) (node (node (lf 31338833174537) (lf 963882476215304256) (lf 31338833174537) (lf 31338833174537)) (node (lf 1108007568553951382) (lf 1153049059096592422) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3195139) (lf 112155286634526)) (node (node (lf 135802102669463) (lf 17181138958) (lf 135802102669463) (lf 135802102669463)) (lf 1892581) (lf 3342661) (lf 136353669611550)) (node (node (lf 565315) (lf 129749619949576) (lf 565315) (lf 565315)) (lf 1941613) (lf 10939121694) (lf 117653516058668))))) (node (node (node (node (node (lf 155653) (lf 918844280247222316) (lf 155653) (lf 155653)) (node (lf 1630403) (lf 90165322481672) (lf 1630403) (lf 1630403)) (lf 16980484331) (lf 100060054863902)) (node (node (lf 954862087049461892) (lf 136353132675118) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 59928551661581) (lf 7305649325995941199894) (lf 59928551661581) (lf 59928551661581)) (lf 136905775538359) (lf 1135007172595253302)) (node (node (lf 57727112224777) (lf 963886874261880896) (lf 57727112224777) (lf 57727112224777)) (node (lf 53332287348809) (lf 8560172056890246201400) (lf 53332287348809) (lf 53332287348809)) (lf 3416479) (lf 98959536521246)) (node (node (lf 9076626847213796245654) (lf 828753601303609382) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1892515) (lf 3178833) (lf 1144031961552699422))) (node (node (node (lf 1335443) (lf 1144030862041055276) (lf 1335443) (lf 1335443)) (node (lf 5839069255) (lf 1044936275599491080) (lf 5839069255) (lf 5839069255)) (lf 2105583) (lf 138549404860446)) (node (node (lf 1515669) (lf 1144052852273938478) (lf 1515669) (lf 1515669)) (node (lf 12322920488879407054862) (lf 828752496758816804) (lf 12322920488879407054862) (lf 12322920488879407054862)) (lf 141303956300009) (lf 954873085252239432)) (node (node (lf 61026049777679) (lf 9371864833728054919240) (lf 61026049777679) (lf 61026049777679)) (node (lf 1826971) (lf 8560181070686570725444) (lf 1826971) (lf 1826971)) (lf 3326231) (lf 116553870065694)) (node (node (lf 516139) (lf 138001863278660) (lf 516139) (lf 516139)) (lf 15906676933) (lf 3408225) (lf 116553870213160))) (node (node (node (lf 4765048839) (lf 963869282075574318) (lf 4765048839) (lf 4765048839)) (node (lf 44535120453641) (lf 127550328864776) (lf 44535120453641) (lf 44535120453641)) (lf 68727329169461) (lf 109964249595948)) (node (node (lf 417827) (lf 963869282746941492) (lf 417827) (lf 417827)) (node (lf 64327403610133) (lf 1044925280483409956) (lf 64327403610133) (lf 64327403610133)) (lf 2056435) (lf 1144026463994478659)) (node (node (lf 64324987412501) (lf 963886874932985940) (lf 64324987412501) (lf 64324987412501)) (node (lf 16980353237) (lf 140753461166168) (lf 16980353237) (lf 16980353237)) (lf 3244331) (lf 918834384642424862)) (node (node (lf 8389140541) (lf 140754334302278) (lf 8389140541) (lf 8389140541)) (lf 15638257863) (lf 3342709) (lf 100059182383148))) (node (node (node (lf 2080497675) (lf 116553870213166) (lf 2080497675) (lf 2080497675)) (node (lf 13490503876) (lf 127550328799244) (lf 13490503876) (lf 13490503876)) (lf 139104664330421) (lf 819754099167117364)) (node (node (lf 30239724199943) (lf 954863183003811894) (lf 30239724199943) (lf 30239724199943)) (node (lf 48934106488855) (lf 828753596270444582) (lf 48934106488855) (lf 48934106488855)) (lf 9445881521099734106302) (lf 138549404860512)) (node (node (lf 65424767508519) (lf 16845045768) (lf 65424767508519) (lf 65424767508519)) (lf 1585320401457348696) (lf 3522875) (lf 109957605818398)) (node (node (lf 4228243487) (lf 1130534364192292972) (lf 4228243487) (lf 4228243487)) (lf 16712016101) (lf 3408255) (lf 1135006070465789996)))) (node (node (node (node (lf 548883) (lf 136352864206892) (lf 548883) (lf 548883)) (node (lf 97926681115943860034904130) (lf 1107975676205760520) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (lf 15906676941) (lf 112155286855710)) (node (node (lf 47832447049751) (lf 116554675683374) (lf 47832447049751) (lf 47832447049751)) (node (lf 130306960629957) (lf 9076536757075279380502) (lf 130306960629957) (lf 130306960629957)) (lf 136905775440087) (lf 112163272884288)) (node (node (lf 10920940896786378440712) (lf 1144030862041055296) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1549291054346960968) (lf 1153030368606601272) (lf 1549291054346960968) (lf 1549291054346960968)) (lf 3547567) (lf 112155286667294)) (node (node (lf 35737953558581) (lf 137999850012710) (lf 35737953558581) (lf 35737953558581)) (lf 1876069) (lf 3424597) (lf 138555109113886))) (node (node (node (lf 4630585349) (lf 1144031961552699436) (lf 4630585349) (lf 4630585349)) (node (lf 1035945575462789314) (lf 107757508788232) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 2105577) (lf 139651063988254)) (node (node (lf 156134677839884) (lf 918833285130879028) (lf 156134677839884) (lf 156134677839884)) (node (lf 6510223433) (lf 9002839860469435924516) (lf 6510223433) (lf 6510223433)) (lf 136905641238713) (lf 136352865214536)) (node (node (lf 3691421747) (lf 7896161338824648720460) (lf 3691421747) (lf 3691421747)) (node (lf 9224371956932425629850) (lf 1044942872669519940) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3473693) (lf 138546786975774)) (node (node (lf 1548467) (lf 1130534361507938372) (lf 1548467) (lf 1548467)) (lf 15369543845) (lf 3539297) (lf 109957605818408))) (node (node (node (lf 1188989884648439812) (lf 1144013269854748718) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 48933703852101) (lf 140753058463752) (lf 48933703852101) (lf 48933703852101)) (lf 136905641320661) (lf 16644333612)) (node (node (lf 1466531) (lf 900819985864589366) (lf 1466531) (lf 1466531)) (node (lf 134704470319301) (lf 140748494864420) (lf 134704470319301) (lf 134704470319301)) (lf 14020088513050138345532) (lf 136353670258772)) (node (node (lf 93091568025198314593337380) (lf 9372081013107238862932) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 8523620447) (lf 3359023) (lf 1144014369366392862)) (node (node (lf 499757) (lf 138004682096720) (lf 499757) (lf 499757)) (lf 16040911015) (lf 3342711) (lf 116553870065708))) (node (node (node (lf 3422724115) (lf 138546787123246) (lf 3422724115) (lf 3422724115)) (node (lf 15570903236) (lf 1044925280483049486) (lf 15570903236) (lf 15570903236)) (lf 9298276040563618382004) (lf 918833290969448500)) (node (node (lf 100066766635142) (lf 1144014369366736950) (lf 100066766635142) (lf 100066766635142)) (node (lf 103367511432038939215151174) (lf 1153022670817132582) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 141304359002361) (lf 138555109113923)) (node (node (lf 93694038668630720082395158) (lf 138004682096648) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 843877) (lf 3440961) (lf 954875276826345502)) (node (node (lf 17047216310) (lf 140753998143606) (lf 17047216310) (lf 17047216310)) (lf 7449976939) (lf 3539327) (lf 954863182198259756)))) (node (node (node (node (lf 1204357) (lf 963882476215304236) (lf 1204357) (lf 1204357)) (node (lf 117111478853765) (lf 91265370996744) (lf 117111478853765) (lf 117111478853765)) (lf 1957999) (lf 116553870237726)) (node (node (lf 12282159251) (lf 136353803845678) (lf 12282159251) (lf 12282159251)) (node (lf 129757137707210) (lf 747687703466000420) (lf 129757137707210) (lf 129757137707210)) (lf 140204310421687) (lf 13087014976)) (node (node (lf 128654337392778) (lf 16643784768) (lf 128654337392778) (lf 128654337392778)) (node (lf 12765696389844770111562) (lf 140749837107256) (lf 12765696389844770111562) (lf 12765696389844770111562)) (lf 3326217) (lf 16643358750)) (node (node (lf 1405154423445291048) (lf 1130534359494672422) (lf 1405154423445291048) (lf 1405154423445291048)) (lf 7852630117) (lf 3227993) (lf 4295344168))) (node (node (node (lf 13221666949) (lf 138555109113900) (lf 13221666949) (lf 13221666949)) (node (lf 1035945575395639430) (lf 108857020432392) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 16577896691) (lf 10939269160)) (node (node (lf 1288063580368977934) (lf 1144013269854847028) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 14430150867) (lf 8560172045895129923620) (lf 14430150867) (lf 14430150867)) (lf 1153058410315284664) (lf 1144024269602144328)) (node (node (lf 16308936883) (lf 963882476886474828) (lf 16308936883) (lf 16308936883)) (node (lf 794717) (lf 1044943972181082182) (lf 794717) (lf 794717)) (lf 3408159) (lf 918833285130780702)) (node (node (lf 1564843) (lf 138001997561926) (lf 1564843) (lf 1564843)) (lf 7047274567) (lf 3309923) (lf 1144026463994478632))) (node (node (node (lf 1006739467) (lf 954863182198259758) (lf 1006739467) (lf 1006739467)) (node (lf 48933166948361) (lf 1044925280483049484) (lf 48933166948361) (lf 48933166948361)) (lf 139104933028069) (lf 10939531310)) (node (node (lf 125356406513826) (lf 136351656181814) (lf 125356406513826) (lf 125356406513826)) (node (lf 1098999269653364932) (lf 8707908128071660404772) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 9445872513900345131196) (lf 1144030862041055299)) (node (node (lf 134702322458773) (lf 1144052852273938528) (lf 134702322458773) (lf 134702322458773)) (lf 6376054815) (lf 3277107) (lf 117653516058654)) (node (node (lf 16912982196) (lf 17181925456) (lf 16912982196) (lf 16912982196)) (lf 1908841) (lf 3375485) (lf 138546786975788))) (node (node (node (lf 5704425491) (lf 963880277192015918) (lf 5704425491) (lf 5704425491)) (node (lf 13758980235) (lf 1044936275599491086) (lf 13758980235) (lf 13758980235)) (lf 69826975260759) (lf 98962489499700)) (node (node (lf 31338833174565) (lf 1135017065582231616) (lf 31338833174565) (lf 31338833174565)) (node (lf 135804653068487) (lf 140748629147686) (lf 135804653068487) (lf 135804653068487)) (lf 141304291885304) (lf 3087335454)) (node (node (lf 135802505339063) (lf 16844980236) (lf 135802505339063) (lf 135802505339063)) (lf 843811) (lf 3547567) (lf 1135019264605519902)) (node (node (lf 175926223028284) (lf 90162369511432) (lf 175926223028284) (lf 175926223028284)) (lf 15906726059) (lf 116559171977283) (lf 109955995140140)))) (node (node (node (node (lf 1204359) (lf 1144026463994478636) (lf 1204359) (lf 1204359)) (node (lf 8412634141899923931268) (lf 140748628738056) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 17114718439) (lf 13087014942)) (node (node (lf 14429905047) (lf 138546787385390) (lf 14429905047) (lf 14429905047)) (node (lf 5436399631) (lf 9002758795676143108132) (lf 5436399631) (lf 5436399631)) (lf 9150697582724241866934) (lf 138546787147840)) (node (node (lf 11068316684945203691532) (lf 139654620758080) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 2056413) (lf 1153052358839484472) (lf 2056413) (lf 2056413)) (lf 3162391) (lf 100059182383134)) (node (node (lf 16711622837) (lf 1044936279022436408) (lf 16711622837) (lf 16711622837)) (lf 16443580645) (lf 3490139) (lf 918833285130780712))) (node (node (node (lf 2617319431) (lf 98960341893166) (lf 2617319431) (lf 2617319431)) (node (lf 57729259987013) (lf 5906235400) (lf 57729259987013) (lf 57729259987013)) (lf 2007157) (lf 16644333608)) (node (node (lf 1335331) (lf 918833286473154612) (lf 1335331) (lf 1335331)) (node (lf 1744981) (lf 8560181053094384680996) (lf 1744981) (lf 1744981)) (lf 1024123) (lf 112163273048140)) (node (node (lf 1482805) (lf 136353132838988) (lf 1482805) (lf 1482805)) (node (lf 8389369933) (lf 127550328864848) (lf 8389369933) (lf 8389369933)) (lf 3522847) (lf 136351521865758)) (node (node (lf 1548349) (lf 1130537660177088582) (lf 1548349) (lf 1548349)) (lf 7986798663) (lf 3342697) (lf 16643784744))) (node (node (node (lf 3020005381) (lf 1135007169977434158) (lf 3020005381) (lf 3020005381)) (node (lf 57729796874249) (lf 140749836845068) (lf 57729796874249) (lf 57729796874249)) (lf 136905641205941) (lf 16644595758)) (node (node (lf 1368103) (lf 1117002670965063734) (lf 1368103) (lf 1368103)) (node (lf 1098999269653250196) (lf 1153051257985663012) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 14093884496544902398014) (lf 1135024762163740739)) (node (node (lf 9002839869819446395028) (lf 137999849668616) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 17114587351) (lf 3309881) (lf 139646432968734)) (node (node (lf 8523358271) (lf 1130533264412213352) (lf 8523358271) (lf 8523358271)) (lf 1621353597059530792) (lf 3506557) (lf 918833285130780716))) (node (node (node (lf 14295408787) (lf 1144024264971190318) (lf 14295408787) (lf 14295408787)) (node (lf 59928820162635) (lf 738671708118220820) (lf 59928820162635) (lf 59928820162635)) (lf 13798732086116386390070) (lf 1144013272338382900)) (node (node (lf 57728185999399) (lf 112156629106752) (lf 57728185999399) (lf 57728185999399)) (node (lf 1108003719927611542) (lf 1153051258119880742) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3219847) (lf 116553870016542)) (node (node (lf 135801968418983) (lf 17181925390) (lf 135801968418983) (lf 135801968418983)) (lf 1925349) (lf 3162439) (lf 1135023662652096542)) (node (node (lf 581699) (lf 17179983880) (lf 581699) (lf 581699)) (lf 68726792478797) (lf 4496670750) (lf 6442975276))))) (node (node (node (node (node (lf 548869) (lf 954873077803057196) (lf 548869) (lf 548869)) (node (lf 1663171) (lf 90165859352584) (lf 1663171) (lf 1663171)) (lf 15906726093) (lf 10939269150)) (node (node (lf 1237015) (lf 1135019264605519918) (lf 1237015) (lf 1237015)) (node (lf 100344827885064449117683724) (lf 738672807629848598) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 140204444672231) (lf 1135007169977540662)) (node (node (lf 57728185999369) (lf 116554675683392) (lf 57728185999369) (lf 57728185999369)) (node (lf 53332287332425) (lf 9002893914660080746552) (lf 53332287332425) (lf 53332287332425)) (lf 3449251) (lf 100059182366750)) (node (node (lf 9076653869361651826838) (lf 1130504672680280102) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1990891) (lf 3244369) (lf 16643784734))) (node (node (node (lf 7158066364012550996100) (lf 117654187327532) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 98531217821732469624815622) (lf 1062950674377408520) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 17248919785) (lf 138546787147806)) (node (node (lf 12349259924) (lf 7527091336166825705524) (lf 12349259924) (lf 12349259924)) (node (lf 12322920488879004368910) (lf 8560118002699601379364) (lf 12322920488879004368910) (lf 12322920488879004368910)) (lf 141303956299961) (lf 963880284506996808)) (node (node (lf 11142112669538808283150) (lf 963880277863219272) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1728715) (lf 107758045757508) (lf 1728715) (lf 1728715)) (lf 3375389) (lf 117653515911198)) (node (node (lf 1007679) (lf 138001863344196) (lf 1007679) (lf 1007679)) (lf 15906676901) (lf 3473761) (lf 6442975272))) (node (node (node (lf 11208417415) (lf 98962489376814) (lf 11208417415) (lf 11208417415)) (node (lf 57730333745223) (lf 17180590088) (lf 57730333745223) (lf 57730333745223)) (lf 13724936101522781798484) (lf 116553870049315)) (node (node (lf 1351843) (lf 136351522226228) (lf 1351843) (lf 1351843)) (node (lf 64327135043605) (lf 1062939679261327396) (lf 64327135043605) (lf 64327135043605)) (lf 2056427) (lf 963886881576763476)) (node (node (lf 64325255864341) (lf 136353669709908) (lf 64325255864341) (lf 64325255864341)) (lf 16980353229) (lf 3375405) (lf 963870381587218462)) (node (node (lf 4094074925) (lf 16845045840) (lf 4094074925) (lf 4094074925)) (lf 15638257831) (lf 3211639) (lf 4295344172))) (node (node (node (lf 25840603750407) (lf 117653516058670) (lf 25840603750407) (lf 25840603750407)) (node (lf 127556839325892) (lf 129749620555788) (lf 127556839325892) (lf 127556839325892)) (lf 134705544077493) (lf 98966985769012)) (node (node (lf 56628540203047) (lf 9298113876334496874550) (lf 56628540203047) (lf 56628540203047)) (node (lf 65426915254295) (lf 8560118003799113007142) (lf 65426915254295) (lf 65426915254295)) (lf 9445881521099733975230) (lf 138546787385411)) (node (node (lf 65424767508503) (lf 127553751547912) (lf 65424767508503) (lf 65424767508503)) (lf 1585320401457348688) (lf 3350935) (lf 136352864206878)) (node (node (lf 8523341871) (lf 140753461534830) (lf 8523341871) (lf 8523341871)) (lf 15638241481) (lf 3441023) (lf 1144013269854748716)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1135017065582231596) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 97926681079912863791333380) (lf 140748494503944) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16980484301) (lf 112163272884254)) (node (node (lf 10256632915856606773254) (lf 136353669611566) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1062970472097464516) (lf 1153011674626949142) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 136905775440055) (lf 116553870237760)) (node (node (lf 10920940896786378424328) (lf 117654187327552) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 778333) (lf 1098979471933440056) (lf 778333) (lf 778333)) (lf 3178761) (lf 116553870049310)) (node (node (lf 31339772813353) (lf 137999850078246) (lf 31339772813353) (lf 31339772813353)) (lf 7315726437) (lf 3359063) (lf 139654620758046))) (node (node (node (lf 1409392645) (lf 16643784748) (lf 1409392645) (lf 1409392645)) (node (lf 963880284776317062) (lf 107758045659144) (lf 963880284776317062) (lf 963880284776317062)) (lf 140753462198504) (lf 10939105320)) (node (node (lf 156136825651220) (lf 98962489475124) (lf 156136825651220) (lf 156136825651220)) (node (lf 53331750395977) (lf 1153022670682914852) (lf 53331750395977) (lf 53331750395977)) (lf 141303956185273) (lf 1135017065582231619)) (node (node (lf 92487031301390908245950482) (lf 954875277631717452) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 6510321749) (lf 1062957271447437380) (lf 6510321749) (lf 6510321749)) (lf 3490077) (lf 139646432821278)) (node (node (lf 1548459) (lf 140750642700356) (lf 1548459) (lf 1548459)) (lf 1892455) (lf 3162467) (lf 963882476215304232))) (node (node (node (lf 9740205152082650513412) (lf 100059853537326) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 57729796874309) (lf 1071986461069115400) (lf 57729796874309) (lf 57729796874309)) (lf 136905641320629) (lf 139646432993324)) (node (node (lf 1351717) (lf 918834384642506806) (lf 1351717) (lf 1351717)) (node (lf 117112149942421) (lf 1044925280483475492) (lf 117112149942421) (lf 117112149942421)) (lf 114852565098911132447113276) (lf 136353669611587)) (node (node (lf 93091568025198314593337364) (lf 1135043459901522006) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 6510338079) (lf 3457327) (lf 109955995140126)) (node (node (lf 8389107757) (lf 138005219033168) (lf 8389107757) (lf 8389107757)) (lf 16577781959) (lf 3449251) (lf 117653515911212))) (node (node (node (lf 7748434236364146507923) (lf 139646432968750) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1663051) (lf 1062939679260966926) (lf 1663051) (lf 1663051)) (lf 9298262528114529304756) (lf 954862087988478004)) (node (node (lf 126456052375714) (lf 954873077803057216) (lf 126456052375714) (lf 126456052375714)) (node (lf 103366625961301253300994070) (lf 1062940778772955174) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 17249067261) (lf 138555109695612)) (node (node (lf 93696104730989123407855654) (lf 138005084798984) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 942181) (lf 3473729) (lf 963882476215304222)) (node (node (lf 1441187619047702584) (lf 90162369495048) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 7315742763) (lf 10939293736) (lf 100062001020972)))) (node (node (node (node (lf 1335429) (lf 112156629106732) (lf 1335429) (lf 1335429)) (node (lf 125908377247941) (lf 1044926379994693640) (lf 125908377247941) (lf 125908377247941)) (lf 69826438324271) (lf 117653516083230)) (node (node (lf 14429642899) (lf 1135024762163740718) (lf 14429642899) (lf 14429642899)) (node (lf 129757137707204) (lf 747687704002871332) (lf 129757137707204) (lf 129757137707204)) (lf 140204310323415) (lf 16644333632)) (node (node (lf 24741897609229) (lf 138546787385408) (lf 24741897609229) (lf 24741897609229)) (node (lf 1827037) (lf 9003056044246666379320) (lf 1827037) (lf 1827037)) (lf 3178765) (lf 138546786959390)) (node (node (lf 12416639157) (lf 1130537658029604902) (lf 12416639157) (lf 12416639157)) (lf 7315693637) (lf 3293529) (lf 116553870065704))) (node (node (node (lf 13221798021) (lf 139654620758060) (lf 13221798021) (lf 13221798021)) (node (lf 1646665) (lf 108857557303304) (lf 1646665) (lf 1646665)) (lf 16443662547) (lf 112161125400616)) (node (node (lf 1288081174635470870) (lf 7527172400960118521908) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 16309199059) (lf 1153029267752779812) (lf 16309199059) (lf 16309199059)) (lf 1121531563521933496) (lf 954875284275494988)) (node (node (lf 12282388627) (lf 1117010369022967884) (lf 12282388627) (lf 12282388627)) (node (lf 6241820749) (lf 140750776565830) (lf 6241820749) (lf 6241820749)) (lf 3440927) (lf 954862082686615582)) (node (node (lf 1564827) (lf 1130531063107223622) (lf 1564827) (lf 1564827)) (lf 7047274535) (lf 3178857) (lf 116554675683368))) (node (node (node (lf 2885787659) (lf 963870381587218478) (lf 2885787659) (lf 2885787659)) (node (lf 57729259970569) (lf 828753594659684364) (lf 57729259970569) (lf 57729259970569)) (lf 139104933028053) (lf 6442999854)) (node (node (lf 125355399856260) (lf 1135007169977516086) (lf 125355399856260) (lf 125355399856260)) (node (lf 990909030104334484) (lf 9076843009546522525732) (lf 990909030104334484) (lf 990909030104334484)) (lf 9445872513900345000124) (lf 117654187327555)) (node (node (lf 6936804533563976614036) (lf 16844423176) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 1040479) (lf 3391797) (lf 6442975262)) (node (node (lf 4362592311) (lf 138004279394392) (lf 4362592311) (lf 4362592311)) (lf 1621353597059760200) (lf 3391869) (lf 139646432821292))) (node (node (node (lf 3556941829) (lf 109957605818414) (lf 3556941829) (lf 3556941829)) (node (lf 15772246155) (lf 140749836845070) (lf 15772246155) (lf 15772246155)) (lf 69826975162455) (lf 136351522775092)) (node (node (lf 22542605918217) (lf 1144024264971190336) (lf 22542605918217) (lf 22542605918217)) (node (lf 135804116066455) (lf 8707908129171172032550) (lf 135804116066455) (lf 135804116066455)) (lf 3162371) (lf 98959536488478)) (node (node (lf 101717107859607) (lf 138004547862540) (lf 101717107859607) (lf 101717107859607)) (lf 942147) (lf 3178821) (lf 1144026463994478622)) (node (node (lf 175926223028280) (lf 101158827966472) (lf 175926223028280) (lf 175926223028280)) (lf 16040943819) (lf 117658683621443) (lf 112155286831148)))) (node (node (node (node (lf 1335431) (lf 116554675683372) (lf 1335431) (lf 1335431)) (node (lf 8412670170696942895236) (lf 882806686598234120) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 139654017663206) (lf 16644333598)) (node (node (lf 1237141) (lf 139646433230894) (lf 1237141) (lf 1237141)) (node (lf 7449747471) (lf 9076545771971115532324) (lf 7449747471) (lf 7449747471)) (lf 141303956300021) (lf 139648916504640)) (node (node (lf 11068532865973856059428) (lf 1144052852273938496) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1810587) (lf 1153055657374416952) (lf 1810587) (lf 1810587)) (lf 3211543) (lf 4295344158)) (node (node (lf 136351858475188) (lf 140749837656120) (lf 136351858475188) (lf 136351858475188)) (lf 15638241477) (lf 3539291) (lf 98962489376808))) (node (node (node (lf 4764803079) (lf 900818886352863278) (lf 4764803079) (lf 4764803079)) (node (lf 40136939708425) (lf 127550328799240) (lf 40136939708425) (lf 40136939708425)) (lf 68727329415253) (lf 139646432993320)) (node (node (lf 303139) (lf 1117004869854134324) (lf 303139) (lf 303139)) (node (lf 64327403610195) (lf 9076689887159191650340) (lf 64327403610195) (lf 64327403610195)) (lf 1040507) (lf 136353132675139)) (node (node (lf 31339638579237) (lf 1135019264605683788) (lf 31339638579237) (lf 31339638579237)) (node (lf 761933) (lf 129749620555856) (lf 761933) (lf 761933)) (lf 3162407) (lf 1144013269854748702)) (node (node (lf 4362575925) (lf 1107994368239648838) (lf 4362575925) (lf 4362575925)) (lf 7986798631) (lf 3285391) (lf 138546787385384))) (node (node (node (lf 5167751181) (lf 1144014369366392878) (lf 5167751181) (lf 5167751181)) (node (lf 57730333745161) (lf 107758045659148) (lf 57730333745161) (lf 57730333745161)) (lf 136905641074869) (lf 138549404860462)) (node (node (lf 30239724216359) (lf 918834385984782390) (lf 30239724216359) (lf 30239724216359)) (node (lf 1761367) (lf 9003083054849314373668) (lf 1761367) (lf 1761367)) (lf 14093884496544365527102) (lf 1144031961552699459)) (node (node (lf 9002857885867424645268) (lf 101165472088072) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 17047478486) (lf 3359035) (lf 918844280247222302)) (node (node (lf 4228309039) (lf 1130534363923857512) (lf 4228309039) (lf 4228309039)) (lf 1621353596925313064) (lf 3539325) (lf 954862082686615596))) (node (node (node (lf 12147925125) (lf 954875276826345518) (lf 12147925125) (lf 12147925125)) (node (lf 59928820162629) (lf 6789149498030877360148) (lf 59928820162629) (lf 59928820162629)) (lf 13798700558169410289718) (lf 1144013269854871604)) (node (node (lf 57727112241161) (lf 136353132675136) (lf 57727112241161) (lf 57727112241161)) (node (lf 1108007568553853078) (lf 1153052357631524902) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3227907) (lf 117653515862046)) (node (node (lf 7010591510958326464662) (lf 747687708499165220) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1990885) (lf 3342663) (lf 1144030862041055262)) (node (node (lf 614467) (lf 738672804676943880) (lf 614467) (lf 614467)) (lf 68726792478765) (lf 98966985670686) (lf 16643522604))))) (node (node (node (node (node (lf 548871) (lf 963880277192015916) (lf 548871) (lf 548871)) (node (lf 1728707) (lf 1044925280483049480) (lf 1728707) (lf 1728707)) (lf 139104127639757) (lf 4496818206)) (node (node (lf 30238650327059) (lf 1144026463994478638) (lf 30238650327059) (lf 30238650327059)) (node (lf 100344827939109294114897932) (lf 738672808166719510) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 140204444672215) (lf 109964249595968)) (node (node (lf 10920724715757726105608) (lf 136353669611584) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1549291054346977364) (lf 1153029269094957112) (lf 1549291054346977364) (lf 1549291054346977364)) (lf 3482023) (lf 4295327774)) (node (node (lf 9076653868811560468630) (lf 1130511269750145062) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1990819) (lf 3342673) (lf 138546787385374))) (node (node (node (lf 872488965) (lf 136353803845676) (lf 872488965) (lf 872488965)) (node (lf 127008023060679) (lf 140749836845064) (lf 127008023060679) (lf 127008023060679)) (lf 1941737) (lf 139648916504606)) (node (node (lf 1269907) (lf 819754094670823476) (lf 1269907) (lf 1269907)) (node (lf 5436448841) (lf 8707691955289546227748) (lf 5436448841) (lf 5436448841)) (lf 136905775456441) (lf 109964249792584)) (node (node (lf 11142328850567594852390) (lf 136352864403528) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 2056403) (lf 1044942872669454404) (lf 2056403) (lf 2056403)) (lf 3391773) (lf 6442827806)) (node (node (lf 11585104751533025017898) (lf 1130531062973005892) (lf 11585104751533025017898) (lf 11585104751533025017898)) (lf 16443547845) (lf 3490145) (lf 918844280247222312))) (node (node (node (lf 13355901063) (lf 136351521865774) (lf 13355901063) (lf 13355901063)) (node (lf 48933166964745) (lf 1062977062656868360) (lf 48933166964745) (lf 48933166964745)) (lf 13724936101522781798452) (lf 6442999852)) (node (node (lf 1368227) (lf 1135006070466150452) (lf 1368227) (lf 1368227)) (node (lf 102762974726248130400632900) (lf 1098968476817162276) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 2072701) (lf 116559172075604)) (node (node (lf 64324987297813) (lf 1135023662652194900) (lf 64324987297813) (lf 64324987297813)) (lf 6510338135) (lf 3391789) (lf 100062001020958)) (node (node (lf 499765) (lf 138004279394384) (lf 499765) (lf 499765)) (lf 16577847527) (lf 3252619) (lf 109955994992684))) (node (node (node (lf 3154370575) (lf 6442975278) (lf 3154370575) (lf 3154370575)) (node (lf 127556839325892) (lf 828752495148040206) (lf 127556839325892) (lf 127556839325892)) (lf 9298276040563618513108) (lf 98960543318068)) (node (node (lf 88859811120682653817520134) (lf 136351656443958) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 65426781003799) (lf 8707691956389057855526) (lf 65426781003799) (lf 65426781003799)) (lf 9445881521099197104318) (lf 139646433230915)) (node (node (lf 65424633258007) (lf 138004279394312) (lf 65424633258007) (lf 65424633258007)) (lf 1585320401457315920) (lf 3375425) (lf 1135017065582231582)) (node (node (lf 8523341855) (lf 140754334629998) (lf 8523341855) (lf 8523341855)) (lf 16712016073) (lf 3473791) (lf 100059853537324)))) (node (node (node (node (lf 1106053) (lf 1144024264971190316) (lf 1106053) (lf 1106053)) (node (lf 97926681115941660810297348) (lf 828753594659684360) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 139104127590605) (lf 116553869975582)) (node (node (lf 10256777031044682629126) (lf 1135023662652096558) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 120960038027460) (lf 1153022669743390742) (lf 120960038027460) (lf 120960038027460)) (lf 136905775308983) (lf 117653516083264)) (node (node (lf 3154485291) (lf 136353803845696) (lf 3154485291) (lf 3154485291)) (node (lf 761931) (lf 140749837041720) (lf 761931) (lf 761931)) (lf 3211529) (lf 117653515894814)) (node (node (lf 35737953558569) (lf 1044926383417786406) (lf 35737953558569) (lf 35737953558569)) (lf 7852597349) (lf 3424599) (lf 1144052852273938462))) (node (node (node (lf 4630618117) (lf 138546787385388) (lf 4630618117) (lf 4630618117)) (node (lf 1035937878814244998) (lf 1044942872669356040) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 7986913395) (lf 10939121704)) (node (node (lf 156136825651212) (lf 136351521964084) (lf 156136825651212) (lf 156136825651212)) (node (lf 1513262256791060552) (lf 7305793448880598712356) (lf 1513262256791060552) (lf 1513262256791060552)) (lf 1153058410315284712) (lf 1135017070347386952)) (node (node (lf 12282405043) (lf 9298113888429124780108) (lf 12282405043) (lf 12282405043)) (node (lf 6510321741) (lf 1153049061109858372) (lf 6510321741) (lf 6510321741)) (lf 3522845) (lf 98960341893150)) (node (node (lf 1548443) (lf 140754334285892) (lf 1548443) (lf 1548443)) (lf 7449944167) (lf 3195235) (lf 112156629106728))) (node (node (node (lf 1188989886728839174) (lf 900819985864507438) (lf 1188989886728839174) (lf 1188989886728839174)) (node (lf 44535120437257) (lf 140753461166088) (lf 44535120437257) (lf 44535120437257)) (lf 139104664576213) (lf 98959536537635)) (node (node (lf 29140078370853) (lf 954863182198341686) (lf 29140078370853) (lf 29140078370853)) (node (lf 134705007206597) (lf 1107975676206186532) (lf 134705007206597) (lf 134705007206597)) (lf 141304224719085) (lf 1135023665269669972)) (node (node (lf 134702591025317) (lf 138555109113952) (lf 134702591025317) (lf 134702591025317)) (lf 778327) (lf 3506479) (lf 112155286831134)) (node (node (lf 1024061) (lf 17181139024) (lf 1024061) (lf 1024061)) (lf 16577781927) (lf 3187075) (lf 6442827820))) (node (node (node (lf 1220629) (lf 918844280247222318) (lf 1220629) (lf 1220629)) (node (lf 630859) (lf 1098968476816801806) (lf 630859) (lf 630859)) (lf 9298276040562678857908) (lf 963869287243235380)) (node (node (lf 126455045701766) (lf 109957605818432) (lf 126455045701766) (lf 126455045701766)) (node (lf 103367511432038939215151126) (lf 140748629082150) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 17249067257) (lf 139654620758083)) (node (node (lf 93696104730989123407855638) (lf 17180876808) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 827459) (lf 3506497) (lf 112156629106718)) (node (node (lf 1441187619047702584) (lf 101158827950088) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 16040960235) (lf 98966985793588) (lf 136351656099884)))) (node (node (node (node (lf 1597573) (lf 136353132675116) (lf 1597573) (lf 1597573)) (node (lf 117111747289221) (lf 1062940778772611080) (lf 117111747289221) (lf 117111747289221)) (lf 8523735087) (lf 10939531294)) (node (node (lf 12282159239) (lf 1144031961552699438) (lf 12282159239) (lf 12282159239)) (node (lf 7449747531) (lf 8560036937906308562980) (lf 7449747531) (lf 7449747531)) (lf 140204310323383) (lf 16643547200)) (node (node (lf 59926403964941) (lf 139646433230912) (lf 59926403964941) (lf 59926403964941)) (node (lf 1810643) (lf 1153049060304551992) (lf 1810643) (lf 1810643)) (lf 3195157) (lf 139646432804894)) (node (node (lf 136901614297269) (lf 140754334040102) (lf 136901614297269) (lf 136901614297269)) (lf 7315693605) (lf 3359067) (lf 6442827816))) (node (node (node (lf 1006706695) (lf 1144052852273938476) (lf 1006706695) (lf 1006706695)) (node (lf 44535120453701) (lf 1044943972181000200) (lf 44535120453701) (lf 44535120453701)) (lf 16577880275) (lf 116559171977256)) (node (node (lf 1288081174635470862) (lf 900818887963639860) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 14295916691) (lf 891802891542118436) (lf 14295916691) (lf 14295916691)) (lf 1153058410315186360) (lf 963882476215304227)) (node (node (lf 16308953267) (lf 9298122895628379537484) (lf 16308953267) (lf 16308953267)) (node (lf 8389369941) (lf 1044943972181147718) (lf 8389369941) (lf 8389369941)) (lf 3473695) (lf 963869282075574302)) (node (node (lf 1466539) (lf 1130533262130511942) (lf 1466539) (lf 1466539)) (lf 7986864231) (lf 3211625) (lf 117654187327528))) (node (node (node (lf 111062084173963) (lf 100062001020974) (lf 111062084173963) (lf 111062084173963)) (node (lf 57730333810761) (lf 91264834125836) (lf 57730333810761) (lf 57730333810761)) (lf 139104933028021) (lf 16643375139)) (node (node (lf 1026919682161262724) (lf 1144014369366474806) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1098999269653364884) (lf 1153049058962374692) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 9445872513899808129212) (lf 136353803845699)) (node (node (lf 9002857885867424759972) (lf 90170355646472) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 778271) (lf 3424565) (lf 16643522590)) (node (node (lf 4362592303) (lf 134148673929304) (lf 4362592303) (lf 4362592303)) (lf 13282128667113555558440) (lf 3416479) (lf 98960341893164))) (node (node (node (lf 5704687637) (lf 136352864206894) (lf 5704687637) (lf 5704687637)) (node (lf 1053954476615417994) (lf 17180590094) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 69826975031351) (lf 1135006073083625524)) (node (node (lf 57727112241189) (lf 954875276826345536) (lf 57727112241189) (lf 57727112241189)) (node (lf 1108007568553951430) (lf 9003056034351061729318) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3187075) (lf 4295295006)) (node (node (lf 135802102669479) (lf 138004279394318) (lf 135802102669479) (lf 135802102669479)) (lf 106994141370981130044981282) (lf 3195205) (lf 116554675683358)) (node (node (lf 175926223011896) (lf 127550328258568) (lf 175926223011896) (lf 175926223011896)) (lf 9224444023324234301610) (lf 10939072542) (lf 116553870213164)))) (node (node (node (node (lf 1597575) (lf 136353669611564) (lf 1597575) (lf 1597575)) (node (lf 8412670172895966150788) (lf 891813885987192840) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1958125) (lf 16643547166)) (node (node (lf 12416376981) (lf 138555109113902) (lf 12416376981) (lf 12416376981)) (node (lf 7449698319) (lf 1153012775078117412) (lf 7449698319) (lf 7449698319)) (lf 136905775554793) (lf 139646432993344)) (node (node (lf 11068532865973856059404) (lf 7822338331533634011208) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1827027) (lf 891820483728162884) (lf 1827027) (lf 1827027)) (lf 3277079) (lf 109955994992670)) (node (node (lf 516157) (lf 140754334187576) (lf 516157) (lf 516157)) (lf 15638241445) (lf 3318163) (lf 918834384642424872))) (node (node (node (lf 1543626759) (lf 918833285130780718) (lf 1543626759) (lf 1543626759)) (node (lf 48933703852103) (lf 129749620490248) (lf 48933703852103) (lf 48933703852103)) (lf 68727329415221) (lf 4295327779)) (node (node (lf 319523) (lf 9298077846437966217268) (lf 319523) (lf 319523)) (node (lf 48933972369429) (lf 1153030367264423972) (lf 48933972369429) (lf 48933972369429)) (lf 2072827) (lf 136353133649996)) (node (node (lf 29140480991253) (lf 1144026463994642508) (lf 29140480991253) (lf 29140480991253)) (node (lf 1024093) (lf 17180590160) (lf 1024093) (lf 1024093)) (lf 3309863) (lf 100059853537310)) (node (node (lf 4362575917) (lf 1130538759688732742) (lf 4362575917) (lf 4362575917)) (lf 16040927463) (lf 3482023) (lf 139646433230888))) (node (node (node (lf 9887797121270128132100) (lf 109955995140142) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 128106595147973) (lf 140750776483852) (lf 128106595147973) (lf 128106595147973)) (lf 139104664461525) (lf 138546787147822)) (node (node (lf 25841275035655) (lf 1117004869988352054) (lf 25841275035655) (lf 25841275035655)) (node (lf 48934106587159) (lf 1153052357497307172) (lf 48934106587159) (lf 48934106587159)) (lf 141304358953183) (lf 16644333664)) (node (node (lf 1499191) (lf 138001863180296) (lf 1499191) (lf 1499191)) (lf 12986944728738600517712) (lf 3391803) (lf 954873077803057182)) (node (node (lf 4228309023) (lf 140753058619496) (lf 4228309023) (lf 4228309023)) (lf 16712016103) (lf 3359103) (lf 98962489376812))) (node (node (node (lf 14295408773) (lf 963882476215304238) (lf 14295408773) (lf 14295408773)) (node (lf 44535388872717) (lf 828743701202665492) (lf 44535388872717) (lf 44535388872717)) (lf 140204444672243) (lf 954863187500105782)) (node (node (lf 31338833158153) (lf 1135019264605519936) (lf 31338833158153) (lf 31338833158153)) (node (lf 53332287348821) (lf 7305793459875714990136) (lf 53332287348821) (lf 53332287348821)) (lf 3260675) (lf 6442778654)) (node (node (lf 9076653869361651925158) (lf 1130504672546062372) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1876131) (lf 3457357) (lf 136353803845662)) (node (node (lf 680003) (lf 747687700647411720) (lf 680003) (lf 680003)) (lf 68726792429613) (lf 98960543219742) (lf 138546787123244))))))
set_option maxRecDepth 524288 in
private def p16986 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18ec2478630805308945018ac3009e29ec01485130aca16ec05282f515920ec41ed404f809e039c04f81791592039c0278ac1140629ec10f8ab702ea2a4c01d8a0302f22b2453d8ac307620db4014421f807a0eec5d5802882f3039c0278be1009e039c0bc8a031586087c55b83cd008e12845c38ac715260e3c1da803b17a1087e01e857b0051039e542804f043e2a4c5018ac10072039c5f142fd96ce07b2073cac3076a144c28885650b3e16ec29f83d917960e3c56480e7158d087e560804f15860f4c2d78ab704d20b8c3d440e79586039c54983b50a2614442b2859f0afa14fc28f815f09420f3455b81fb0ab9039e1e781770941013e073809d009d064e0158bc91745013e501821f152600ec56183b5044a2a8c53d80290a22167c29f804f15920f340c940e794062a8c5618a850072087c54983b50b6a039a001c2e50005087e2878224832714442cf855b0a2615942dd8ac307b20e641c5838f158a2b1c2198acb093a133c24d819308d100ce0198ac307b20e641c5838f158a2b1c21982d1179a087c2038bb908cd08965018ab7007a089454282fd0af72b0c1d9836d8a2615942dd83da844b2adc56082e30449000e0b2800307620db2073c0bf076a039a112cac3076607ec501803d044a15ec2e7850d0001064e0af819286db16ec2e5836c8a472b0c12e80c70b1e05d40af85d1150a000e2b285130a46000a2e8c5cb0b762b0c0af817715920ec41b64175818e05d22d7c0c70b1e05dc56482e50f7100a6014804c85fb0bf4026455d85c6089228dc03b0a36031c549451b807600e45498a8502eb05d42c7450f80922dca27cc203008e0bd4118447d86820b5a1b9c34b171500261db8008811f17842ae81a680130fac23e85c50b9617442b285af0a460ddc004809080c700a4034804b0a1a173c28d85130aca15f428785d109f207ec112808f06e6018c0064be7818e163a16dc48f03050b6616c831705b52f7e24782fa843b080410e4161864a0c8417b40e782c2039a027c0bf009d058e0b1816117be2b225f2c06901212f8e051804d005229ea5f0c09f14f52f6e23f838881e3031c0784bb18786097c1ce83e880a302fc01d804f877a2ec2000c04f00020142561cbdb15852f7e17a8a8497bb2d94299420f8056083a5edc42b15951ee60cc87b8877707ec1dd82e104492f6601980a4832704ec0c94bd78b720f525eac25d15812f460148bd097a7028c5514bd1809a144c2b285bb07ad0e661c683d885fb00a404e8a7a841f07e41cc82c1041d0bee17d831f05f92de60248b78979f0acc17c4bcd88660e9c1c44b5584022d52001c0390122000c0264bcb82d2147a5e4c5b9009a06162cf85108307060c0d881848a3f02fc28f45b58b6a0f6a28fc3b50082039a250c4330942126a115c203045505762de851e82b705740d5815a978f12f41a581e709b62f162ef80b48b1f01242c74bc3978222c40e687d69783070c0de81bf0fc52efe18d831503d213925dec489059d11be0ec834d061d11ae237837d08d52eee2ec85498b7e15225dcc49d159503661d580d8976f10cc234417388660e9c234417182e605c40dc45e7825212f42f34bb5898212fc2794563834e15cc2b145e582de17942acc5cd0ab12ece15a84388b8317442e04bb182c6039a5d7c01d07112eb606383cb071116d629e85b4975715ec2e7850c8b1717342c544378712130c21b832a9753069c2b385e10ab917560eb81ee8a07175428185a306c508360fc820c974f173c2bd4435898610d25d2c1f9072209341064435886a0caa5d1c39104a20f625d0c46309a90c3e1878362973f0d04108828e973b13041ad849909c92e6e0f18067016d2dfe0eb8b7e9733117c2278388972f073420084ca972b0d94187c1f3050f169c2d4856e850b0a14187828685df0bbc282c5050a692e4e1b182c30159135e1a284d6972312fc26a84d708660e841c44b8f8a1e13ee00684fb09f108ce0238232971b130423f84e5063e10e25c5c36509ba2e2629685a08467080c17a83cd04652e1e063817501e12e160cc84b6859f07a427142cb85960b3c195436d88fa0db41ec4b8386820a4a5c0c12f02fd2dfe0e181f289d3130427445178ba2145a5bec3ab006a086a5bdc3c3045d015e0548056845b080c116422f840608ba5bcc20316f514c65bc853085430a84283c5070a6d2dee1e8822e96f317842d0407f80f601fc0124b7786820b525bac20304652dce10183d1046514662de851896e312fc26b45778ba215da2c7c3d101e116362f0858c8b032d942d145078a0e16022a3c5d70a8d1416282858e96df155c2e685288a4f140c29380ac89c713042714b6d8aee17442db4b6b83ee176a5b4c0c9019606e25abc4bb16ad2d9e2b48b658bae149a5b1cb5b03dd15562eb855496c30814103832a96bf01bc21d82d696bb0cfc0564b5b96a215a25acc1d703aa213a5abc33f09912d561d3821c8a7b173c29e45ad8ace07ba2b8c1ef0a17142c2b845518a16154227bc4f70b5a0dda2f3c4dd0bce15362df854c8a9717842a54b5385660b5a5a8c5d70ba92d3e0f98b4d816e2d2e2b38b498bc214c25a3c0b70bbf17a429cc5a90a7114b62f085de8a13177c2f0856683ef142429641f586920d920cfc1f7033e07d25a2c333038202b21b4c34d03b202d21b3c27105190c361b4830d06cd) (ReplayFast.packedGroup 6 0xe361da838c96e70ebc29f45e183d217822cac3590b2904b6061812c822303040884b2983962ac2559c35916510cd60f08334930307444c0497d839e25f22dac3a915650a5619b85b4841f094c1074035806a0a521e8c04907a1036601a80d896db079c5a4852d16af0d6459480b508e2021417c4ab1867a2ac25a3c33d03e22d9c5584b2f8bba142c5bf4b2983ce136a2ccc1cf067e2d945a880ad0b32058a19ac35106692b4e0df81ec93370d645a4852d016a059426d498f868e0ccc1b142ef85de02d227cc053005a13e24c1c3631712136a2cfc45d0b3d260622b821892fb0cfc0574965890e12ca145c48517b50a26144828b0655257622a821a803f007c5d745d7806a175a4acc98112ca256407d895c92af25f44ab896493032b4c4c1497d92fa263c07a898092fb03f4081897c9307266c07e898292af256407b895695a7041407c898e87af0d6405b438d871a03f41eb49e5867e073c26549cf8a9215b24bcc42912f2107c4f289ce92f310a44bc4acb867e16a24f2c29d13c916b60538b490b5913e627c80789593121c17b4ac78332026c2478180958b13ac10d4ac388920db2133c2010406099a560c38108212af61a68a8695770f1401b4ab783b207c2270c34303a21382559c14f01a52ac602e80ae955f101420583888ad70e8c1d082d282d707540b581f10ab315642b54aa3898a0fd61fa832a84c310341a282b304220984169836717312a4e1a584bd06660fda230c40908060e22228c45108c20e221f0c26b04c60f0c5ba426187c2089c1304a8b864a0c8417c4a87816e2a16298836295070d2c1a6875a94f7093c1268a4a94632ca4518825b165d29a60df811e9407282456980fd15310e161c2846c8f73121c1ad82768f531034146463b856210ca2f0c4990bc104a60338417025118c628484da879f0f3c07645e18136060224dc1e706b2137209ec13d011d052e24d814a8baf0e9406a459980de1662266c1cb0162110c26b85dd0999151604785450239171e2e381288ba3011407545cf874a034a2e6c48904ed171e29c854e823f043c08f44cd88020cec26644e5867613922dfc45704350e661cc83768b7b10ec0b145bb83b6136a2dac1c9088613222d9c321052516c65b184c88b5f11c404281828b5307bc5ad84ca8b4f0b5c19282928b3f020416b45358ab214d22cec3cb01d90ade29684dc80db0adc036459b839e0cfc1fc84ca8b3310ec0ac42a38a0e0a8a2cbcbbb023916560f38b4709b5163e1e6822a8543105c26e422386ae022c11182a101710cd623b84da8163071419a805d00ee02c22c4c3a901a516160428471030115fe1cf80d28afb034c0688379001e00da2bdc047045915462a883128a2b023c2a2811e82a7159c0f940d780620ea40a980d6873b0e7428a4573810205622b2c271043d158609781808a2b097c077405f8a2a017a1d5c31505f10ba60408b5285c70e7c06a429587560352148c29106320a52170c2e105c60ba22afc069011915761b183f70b45156e09781548aaf0f3c01b42d185a2055a2a9c137071d147e28f8a828a872db41ea454184fa2e9229fc38d07a914ee21985248a2300bc28842e985d22b3a170ca8705c22a2a297c29b1541148e427808b10e5148616a8325051d147e17182e51579146e13980568a03140455d824d155d144e1c883d68a2309fc5d24501848208dc55944ff874603ba27ac4f51572090456644fd879600da27cc519001913d612b823f15750f461e8817889cf0ccc5c944e589762e5a270c4bf1741133625d84cc841707e410540e9817e03a226dc4bd09b5132625d84c8899712ec26544dd897a137226cc5730a75135e2b9852e880f16a420344d58b52169a269c5650a250e662cf839889a3167c2ca44cf8b3e1482250c5bf0afd12762df8540893717342ab43f78bae0fda1eec5d707b910ce2f08432825b16f409641118b8e0442233c5c70b090f662e783d886ef16cc1bb44398b620dda189c59d062510ce2cb8312880f166c18943f78b320c4a0d3c561034d0f762af81a6825b154c09641118a860442006c4ff00190f6e27e800c87b313d400643998a02003206cc0c501b10e3e2618bb2871712fc26b40a786ae2e6a036c0a700d90db6261843882270324089436b8982138213bc4c109c908c626084e681db031c0764225840a09da06bc0c501ad034e06280d281ab031406a40eb818e03aa10fc4c507ed086e25f84d4843312fc2694193897e13420bcc203046104e6065813881a303140684175897e13620b1c1cf16ad03be100821a81cf080410c409f879a13e204ec1e9173900f61008b7c80530f2411740019586280c0008105154600a401e851b156d018e135822e805300045018ac301fa2a4c014804f80920f4401b40299586280c0008105154602840144033818e00ca014ca85005229ec5618a03000204145e94037818e03ba014cac314062adc00080fd1526031c0828aa300522b24019c177079e03b2014cac3140629a412482e900c500065018ac317aa0002001c5d70b1100060018a9315860ed400083da80070894001804f05ba2b042918a028007280c001803714d1000e014809d009e2b0c5608aa3044a280c54280031592027c1e6802904060004019836b07b900ce561819300662ac2000ca030b72167c2888000813f2a8c0638a9302c6)) (q (ReplayFast.packedGroup 6 0x2653c4f1027d299e0e380ac93e727cc5334ca583ca260a610c1971841300e0408c0297c3065c5f04c8d83823232059c1df01652d5e0f38b56994707844264c9b8382326a597cb2f09c90ade1a582b706c53286516824d1485327e0e684c8993b072c0574bdf81362f7a5e9c08108ba2f4c6074c8d83963232362c6c50d4a0bfc3514c0f8336303a362c303060a1b1264dc2fd015d32661a5834d068e1e0a584c84d10da2f144324a1f8b460d9250ec88f05fe2252484c90905fe24423f3c7e7178a1fe211dca1d0476287a581cb03047a2c22643cc85190d325e0e08b94990f28b46438a42992b0c9418c82d69927072c056417583a205d215bc2b70b4116ee1a585ba99230d2c0ed8b94991f076c1b94c8d839e1ffa645c255164932260e080ae990b3214595823d166d321e11d8a34990b092412a8b2081cb070c07243a5874a1042641c331065a2422640cb4b186931fe3bc82ff0efd260e1a5898298fb1d3c63dcb290e0d2d360f1879295830de45604af183b207ca572c1b1071d1ff647e8b290ff92b365b28b28954b2cc459d82491475039e1d180e6950b0d3454280b4942707645a64a0f942603ec55280f70206283a07dca13020a03ec5074aa5940203f45484a1394262a9407980ff141d2a9657280f51445284e5528a9701f2281a502cacd140a03dc0818a12940b281407e8a94959b2b3452180f515e131be637890e98f30cc4197877298ef0cc419788fe82632da409881b896b72d6c0cf4c75869a0d925cdc1c31736304a639c34d03b214c61b28531016d1bce379818f0e3531c60eb8b7f186a1c52637c2ff120d2a1e1a681d9150d0bae1a382ea98db1f140e6886a88b331045ee8b968037006c00780828897112c22c4c6b965231a65b38c34827f0d0c09f4c6783b607643c448c3972e230a539c10f024d06360c687a10f3a062c3d24a6b8322244a4f9c9f3020a29aa533ca6714e6040c4f94c65825605be0ef816e98c70d0c1694c6196b617522f2c08b0bc92f465e880b496df04ac5b74437879a10da62fc5330ab3043c0e283dc823b151c1ee8141023905b609581d5187215640b64c43969630e25aecc4316b92dbe0e38b6f188131762438bce82e705cc16b449989322f3a62bc91318ae239a0b5c12b031605aa62dc1c103e531465ae816300de31425b5cc4116d60a52627cb65189d15c60e785e30bd605142b84c59891e12da4aec34312b92dbe03b8b6e9897312c2b34c57831623120d3c117011d052e0a581a6881f0d142074c5588aa12ca207c40f08a7114c0c94c1183d23042629c3c3071104fe22a8192823704fc08d4c5188762d4a627c56901c9313609588d0828b073c0a24ad383ae2b4a2f2c1e108ee179419a4c4b96920f5a624c48f01360b6c02782fa94d703fc5354c4796ee0c945cf4c4587da0442621c14702c531060e3833900ee02b25cbc1df172d29f60a38a7c8a6b040c58b414596ca2d445ae814502c505be045835302de14d405a4c2b985607b20c6c18d114e0644468418d831a063c4564b6f96de053222cc459071130c66188566987f06fc08e499b83c2266c2924c3d86b2079c05a4c3b83a2118c1a1817487af079c1eb4a1b81f6286a53ac29b14e930e60ea81ec986f00d41484bc985662dde1088b7681ab05545e480d482cf07841ac8ab302ce02d2562c1d108ae2b1261ac1bf03e516161ac81e7169214b42c245cd83d217325e4c155075205620abc157074a2f22619c345081a05d2618c52d156503960ed81f281c703940718398854307941504c2f821e046a616c489030112e61f384b898572d6c0b14bcb979614925c7c1f70bd101365c7804c97d72fac08d4a1587420e6c2164a0f941e27fc0808a149853106c2714327864e0c6c16a42ef85620d4c1774c278826126a60ac1cf16b90f6e15c8481089a04ca088c11107b527de0428c2493eb305450d49f393e627d408089f6978b0d4c0f3833501162f12612c06f0149308e5758a1b01fe2a7a610c12f091205fa60fc59d079e138a60ec2c30991306e0f985670a5a0a8260cc33b0502132a60bc3cf17ce03ac02282fa982b283407b8a4a8b4f0d042d34c1383861322608c49909d1149e2938568981f1174606c08102b5302e1f38268981313ac2448bbf0435301e1f98112980b0374087812496c32d845c84c0388c62df2600cbcb0acd2d1e0e08b46871710341c542a186aa0a825ffc08502f91616559858501692ff60ed8bfc8b670c542d94bfd8ba617745fdc99b0ae112d61f384b497f3043c08e4bf797b62d725fac4ef17792fce045835317e307b45f7cb4b01692fb619f81cf015a2dac0b14a6994d22fae2a4852a97d31eec0c788e697c7011401b4be187ce13bc24484b697b72d9c0f94bd582b62f4e01a82d897a302140524bcd83ae07643934bcb9692029a2ccc12f0b3104ce099836c9793055c0ac803101a92eee2658b9b97361772098c13100492e4e1a0821117260b4a2e3c0a703c6171a558c1cd0676100426585db03ee2ac25d1c49717452ebe0eb8bae97732d9c0cf4bb389de244a5d7c1d510ad02ce04580b2975708441464ba586ae02da5d1c49307112e8621d84b4973b058c037843b05b12e6e28581f2972f022c1a980b497270c941464b8b84222e1e04082d896fb084416c448d890612341c4422383be088a1b9c4bd06e5) (ReplayFast.packedGroup 6 0x8140e080490d8a0ccc35286a1068e0aa41b085a316ca0e44057405181ae012402843ad894216921d4c28703e1082e0eb81f283eb0aa41b2414f829e0ccc1d48b490402168410581f487531884053865a80a301443574201868a080211dc23b1606288a1d2c10f00ce171a124c12f03d230b211dc23b0492095457f439f838616c214ac1c916c60a521cac04901ae1a9a1c8c6a100ba190a1c6c1db13050d7e0c8819e865307a46104327810a0da2161c45d170d0b065c4835e847b2d444f242058092035c3434201840a08043d4414f829e1bb211ccc85048e09741298b22841b08e41228a2e840f1154103404980920832103c201040e318a11bc35b058508361018201041a28b451a8237147508361018201041a080c1008b25047a2cc2024c04904060804193414f80a2080c100814f05820c9e1868a29047e28aa186c24b047228ca160ca3b04060b0411b8a3485830804516414f80a2080c10082c1029e168c024830d041b093c1218b208093094c024414f839e08045a8820d13ca0fe4148860d0d160d3457882f3029d0b060e782010c361a4c578856916a227941fc820d05221aea106c05104020834160804916490c6e06080c307b90b0e101820715910b065b28b5112fa0a0c4f2414f829e1ad2028c0d700a10a3e1a483628443076c0f8420d839e2d945a88c1912f9082e15486be829f2d945a88b9d1829035e100820304c50146353833f01ae01441b2834d0c11014610085a316ca2d440288c1502c601bc21d82d90d46082c59240d78d4e0cfc1018207041a178c29985a306920aa41b186a1029e035c18a82f70d56121c3048b570d6508360e7820116ca2d444be89e518320fe414886a084172d945a88c15058a058a0a7c20504020a3a06bc20504021b141a0828e80a32d445b2820102c6305421d806f05860b6435140498406080412c8247163d010e2318572805f185c03386528057073c5654017806a005c015858f04d62de2015c0170b1e00bc015804308462782021c977053a2772015c02b009200bc021898701fa0144140897080a3005c2c7831b05820e42021c02f0056012416085410aee16dc1c68051020a261406b89950086082c4c6405185820124015802f0a8215dc2db838d0a26010e1d784a2805700bc0158579135209fc4ba402b802e163c13580170b1e012418d82c10f4e0e944ed80fd16f2264200bc31b0086005c1d289b6802f010c4d08017136a00bc024826506360b0426284c104fa15043d3857701fa16dc4c4841d16e626e200bc043134200bc19389b704fa012401582c1072a08342ba853d073e07e426284c3018a15fc171801707120f041e28221137e26244dd8051029e2662193c0430b1e10944e140498092010c2c789608093010c4b0831b00920e944b4420b864e082a024c329040600bc16084c5098603144b3896b12be0f241c483a912da012429f85b70aee082c4b1404992ce0ed44ad804909f90e4613587a6865300bc160896712be0ebc4aa8511064f15dc2db853e84430eb41df83c1078a26e44df898907d610bc05f84f681af130c25f80d6805f010c4d8858f138e0c6c1608973074a27244d18391005e15dc2db8b730441010e24f804312e508864e5842313a5010e18d8329093e010c4e383a513920ecc16083910a8600ba021c49f064e0e7c24f832904420b0426284c3018a27242eb838907820f144e6804312e60e540178575174e0eec4e245d7802e0b8a24fc49f08460a6c4bd441d879610722bcc31b0749127e18d8299093e0e944f1449f85320ca4160839504fa25ac015820d0aee16dc24f842b13cd127e4ee83b30a7d0e9626284bf07490ca64d189af08460a644d5402f805e15e2193c42513a5099e1f3826681af0ea406b814f064e11b2028c0f900a10b0611a849f0bae00f4160431b86520c6c14745d786520c6c01a828e893f262c24f858f046a264c4d3803d06520c6c2eb82929327127c12e80351349262e24f803512bd127e24f825504a2258a24fc58f093e259a2c7c0c5073e163a2a0c02b0a81163e26284c30406314a21bc203086d15e6141820c8947264c2118996893f094c4ea42c18582258c4d9823d13490b06160895f048e2682160c23904a62582021c98b008626c2105c393058209f41054225803208921e8c49f176d0e760ec834d17290bce2b4856f059b2d945a884d50513139c0b1421d86062cfa107c21d0512083c59c4289848e096459a421d948a290411f8a3881e7308c07c80f31419083e1218b3e803f128c253801f161629d4587401f841e0f8c12f84a3093e129c1e88bd9043a0f041ce8579059a0d044ce899f003e0a24179822a803f0f8c1e082930b1e2dec1388481003d15e65ec821d06822d4c11543d1841e129c25183d11616097c04f43d18946129c5128b0e841f128c2538b071626127c58e8a27041e15e4269802b07a22a64547803900952a6625184a7161e2a6411982629533027c5858a2588420a6458d43d1894e128c58383d1162518c65ed8b4486a30bfc4c740e583b60d4431880e487a3094c513417d835206ac04f83d102f928460798a1085a70c9418c82d294132a645048a2501e6285a54ccaa701fe03e454c4aa7954e03d45734caf86820b4a625cc4b033d15ce09781950ae505d622b8174995b10346534cab881a13b40c94ca9819e))) (q (q (ReplayFast.packedGroup 6 0x1bc3cd818b0a250ef61d887b3178a1eb40e083bd156e062c5e9879a877b0acc2b3856916da0c5428843b18c6a07641a683b10f62070c27783d10f3e0ef45f8818903161e6c22e84b900790f462778bf50332122420c841b089612ca1dec085011615cc3d643b18c6a0ea6275847f073711542804287850e30d21ccc34117550e1e04d8498863313b418c437f868615d2021c1d1008504761cd83d0802f005c4bf40e3838a047205fc0bf01c50c9e25f8b6085f3071c5ae40fb831203ea16fc19918b10b6e1ad849104ed09ee275895c82db13b41c5416b87520d8a0b4c1d91699051e19e8c9a8287070403b86308243062c5a34111838218c2083c0a305a902ee2b38c5a81070cc4293405583323122026c2ff1509010604186648073063c0f8401f8666070430084bb031207c464d8c2b0056159c2b48441087e2d945a88b4516ba01d40388143011e01541f680a1003e00e415983ab0a21007e0c480c70176031400f84a515a22a3456b8a9f141a010402640398312031c0628039095a2b845468107153d00e630080c7018a00e430d8a81151227f407e85f68073031c05d80c502222a5c54a8a9d13fe0ec417280390bea0e62088c0bb018a01040838acf15aa282c026c0fd04ba17b40264107808202ec1de81690be20e62043c19905b5020e01182bb0ce219dc33a8107010616842d18b4916ca2d445a2860d00de10ec090866f068e17bc05d85fd03b202dc1b4803f0112128a041c1070576021c041843b02221832043c0c700de2d140cc852505b617f45a4852d0cde07641b48577131e0b940f4851e8107041c25d83330382020c057852509ae2d242ee812113ca19bc1a3898f06ca0c0c3348b7d0bfa19ac1b4827b05be10ca041c1070382020c29284d716921774043812185662d4c24785fd062a0c9c17c4083820e0aec0e0811101062792088c5ef018e02ec2e98b4903320b6c2fe866f03b20d3405b8369007e022426141078666070433181d5173607cc2938631087615a42b7806f16ca2d4426a897d0107020c043c0870cdd0386181898e810f0ccc1a3898f06060d943348c1916fa19aa041c33318a20d0433585fd050231d2011c62106fe0e1c23681c1018e18ac01186cf0cee31045b285690b460d4436c862303e206240c582db0d05008e011866d0bfa014e0e081d9069a0bcc0f94023804600540418b6b01c2014c33f81990221014e5b5861103b212ec19981c1018e03140c58c390256186c0158c9b0ace15a40438b6516a22d145ae807500a62a7a070cb6b01c2041a088cb6b020f18dc0c8810702222ee45a2411183222dac25d81c1018a01d403881111556050c0cf85670ad22d945a8897d13ca014e5a485f3017618440ec834d0c3602dc04780410242014c08b8c44822306440a38b5b0c19041e06380c5152229f457440e196d617cc25d83330382031c05d80c5031212b40cc86370cfe075461c812b005630ac64d85670ad215b40478393087e2d945a8849d022e01541f68b4516ba00b403880e102da05ac0838a9700720ec41cc40e181ba0384088462b8dc619c45b586c68c47076431146218dd219d45b586ca8c370d345f8461785fe0c3a306c331182518261a28caa8c0307640ea86008bbf029c32e45d786620d8a2e3c34b09b916fe1988b9a8b6f07a42d8c6050b4b1a7410286508b1f159c61a4221986208822bcc18b033d147e559867a85c30b8428f8ab885b7026c16d457786a6031c0658b97016a2ffc331457588aa2d4a2b9c35b18b91216509819e88ff121423f8461194d150e0c58c648633100c18c8231062a0c845b881ad043d0c660d481b316e20c6410f4495893e0b3a186c49509910ba60c58b6e8587118c174423981de083611c8c87061a0834514403d858600f4607454189760cdc1fb453f83ae31aa248c49509220a0a293c1c31775144e0e08527044114465b28b5118a1140e5a4836889930d6c1b543c796ca2d4460a8b5f09910c7610d8315063a09dc5b4828a85f70f1c5b883ef05f510d61f783c905050b2e21a82cb08d914064ae8ca7035606a45c684e30836118227cc489170913de0e18af0898b0cb41b144c38ba6176c5a481f7016e128e60a84f912f904c6167819c80930124098444b8092112a24fc04917450a2e024828a891b0124246407f809201fa230c04908c10986024826088a3012455743bb809211421cac04917590e260248b9885f701245c8428380920e22012c049004909fe1ad848706d509f6198834b0775099e5d481ee849315642b441b797b602ba0aac1b7035a0552101c50100010146028820314c209f452e420385020a0c5924051967a299413f8b2c80930e54028804881af0ccc12440498406035c02486aa8493070418742058542177c05342038406159c1028425093d080e0248205093e076c1ca824904062d2429685bb08e2099c1b4808505f60ccc0e080d70d4a0b9418742678092099c30444a1853e10ca24fc0d70d6608143158395085f0aac100442583b6316a110c1c1044110764fa80f502062be21f5c105020228321e2c3e7096d0efe52080f515dd0eee28184ca876b295c07b8a628767076461a43af94f628c21c8c1d10b7d09261a5834d0c5508de0ec8c5a840f062c0de8c43172d080619981c10739053e0cc824880a3053c0288207029e035c11b80510402) (ReplayFast.packedGroup 6 0x115415d84c706ea001c002836f09d627a422285c309a6012c4b74447884a0e6c36e400b8176109419985770916002c15d80bb066615dc0d0834d06c606942d0858d098e10941ba81ff06e20dbc0fd845105d611ec2e285c1088a111c1878696888f11544eb400b81760ccc2bb81a1069a0d8c2d18b65015a000c2d0858d098e10941ba81ff06e207ec249845105d611ec2e285170b82002c62086d309021b32005c0bb06660dd40fc800b000a07fc1b78079088e0b1a249c42509171b7436b848189d62762230c3df0191109605d81ff03fa2a4c2b4842501760d2c19981ff03fa2a4c2d183650a66178c24a860688a70d0c0208192886f02ec19981fd03fe10cc292843701760ccc270837f0cce01bc53344378d1a31041aa8666826f12242e6831f026e2efc5de841b08320324229802e826f04dc561435587b6260422b819b0192122c259431d897e2b144c081d108ae0c5c18a840908060c740c381b106da0dac20d80c8859302ec62080770a52162c16442f1802a102420181618916120401740bb8dc20d5435c80bb06720cfc3648cad0dc902ee34882f102c21b9c0fe81ff097a02ea1aac69105e207f40ff81610dce12f419e80bb8866076c05d42d583fe07f416a42f182c20d5437341618dc2186424986c908c21b940b08681086e19cc62085251692029c32a416185e2118437284eb02c21b5430c84930d9211643398457033612ca178c1610daa18641a981ff03f611c424482f10d01124e23086e507361b82090c1d502410fc60e08bf2836b07a424984e882c3058423084ed0dc90586282835b04ee06a4348865502c21184372821b068a1ae410c83f90932191a0b0c1610d921a4404e868108c21b9421d82e90ce6115c37041618a0a0d6c13b81b50352132423086e509820acc1a1821b16e20cac22f844f064e0582117c4c10462130c0d4822f06560fc45b8431988320c62282c4870dc1118630c84610d210bc60458b970a0a0bc22efc035141d16de10883d08b4b169402545b18dba0bfc36945af8dae0bfc36645a5830a2f5a2cbc61505fe184a26ec68f05fe1a32248c49109b90b260fc81ff065a0b22283c41b0619123e0ff81fd069a165c2ae42a58dca07ec0fe84ef04fe197c24784130c4a0d2403382a50a0e02da2cbc1a108dd164663084e48aef07fc0fe834d0ab915d620d827e8a77168c2eb451f82da18a2289c1ff03fa0d8c28985a1034210ca289c1ff03fa05ac0d2855c893f07c434b44958936124614e83d684e309c401742d5982a0cfc29d407f80fe009410b82d481df003c077448f83ae07642fd448d825e06542f04435842210d421d82d3173d0d9e1b38040890b070c55b4483987a02d40ec869e88c30cfc0ff81fd09760d5c189850b09ed11460ff81fb01160bb42c884d9172d10de0e884571811099e0ed84bd021e06fc13340f9962e292c07c8af887ef07f40ff83f6886b0d045f6806f0a410f461f3826a877723144a28443129d0ea61b2834b069a1e320d1c1a3022e06da1c7c1bf1921005600a838e873700541d442db802a0b6a1ccc01507a10e2600a8494870700541cd4327802a10d217dc01509210a2e00a82fa8507005421b4261802a127a117c015064d061e00a828a81970054246407f802a01fa064c01508c1031e00a8260818b00542284049802a0eea020c015071100be00a8282804b0054012402383d203b2010c08107320c945bb401f882e0e9200ec1e50bcd005600a8639069218cc31781d70c5a06fc2fb8067169d005600a8429084e123a00ac015018e007400f842b15f5007600a801d0842008401180f513f20a745264023818a29b414e8ad88043031c0628aed000203d451f401f802a007606380c51406007457a80f5148d007608180f7142d0056117801f097e031c00a80c9003a0314010842b09e213b44ab80fb141e008c0e8819503d60122011c5b10142031c065819d005e06a40c38471033e1b7c2b38b490a5a16ec011402f897e2da42db819f0ace2d24296802305421962011c661014e189a00fc01f0c3a0314117842b018e03ec27785f90c0a067c2b3852d0542189a00fc22f070613bc2d2842b018e0314507835701f6067c2428567005e2d242ef819b0332008c00f8040870708bc21580c5018e03ec34a819f0ace2d240538658845f08bc2418421091d08be0628513045e0a74538422f8a26147c1c1801d045e083c32082990232297a28fc0c5018e10741f3864b023227c407a8a588a27031c06283bf000114066008b7e898706d41918230894b06445a3449980ba29a459443af94b62c3c1408b1884ab28c41d78b4104aa2902079c0f315d62ab407a8a26891f031c062841c8907031c0628afd15be03d4527447f839a13942008596883b10744fa8a9f01fa2b5a236c52d16920d6423680b4849b2c1458a824d161911b62d78ab2806300d401882d8889716741e7836a888301a401f83d887db120c09b8180871f0d0c22a84f1194e1024201821b095e06ac1ef838f05050ef60e0833308dd0e1e1ad838687630ec43d983bd0f3e06641f687b1088214b42dd847109e23152220c1d907da1ec41de879f00861e6c0de815287db0ec40ec81c307da1eb40a987b306662d2429683690b760b9423743ed877a01543cf43bd87621ecc1998bc50f5a0fb41de87b087db0acc1a1837f0b3e)) (q (ReplayFast.packedGroup 6 0x75c61a42f185e2329a1eac1c30b210f360758a0e85830b0415043ad87b6116c01741c7838e2f0a1d5cc8d015d0e7602a8c1686ff0fac525437786b63042082c001020a288407a8ae2820b03fc50840f981f2041451380fd15d50dd62998b4905132d945a885a105110dc65e58c4086df0c6417d802f08361322128c25d04a228aa166c1cf05990c9e03382ea859b178c16685e885870d0c161431d81022f2217bc3cd078209a2023c2b305ee011c5e7431383b607543a540998ea23104397402985660d6c243857309de132417b809900510c36427818b10790a8e2d185ab0a160a8a176c5331692159c15142eb869a14c2043cbdf16f2021a16ac1db0b422fec2d542c9862e0eaa10fc21f005d041608280f8858f076c0f28ca2854b0acc1a0859e850b104c1d24209865e0c141048361075a0a120dbc1c1036d046e2a381bd03ae043c08d8558812302440aec15d00190a8e0e18145156d0a2e0e380ae84bf13bc25c420b89a2082a082c1051435000e0018440845f000c25140bf800602fa006c0030019085e00183d88013000c004420b80060dda0ffc003087107f600184fa83f707640eb872483f30fe424c41bb86960aa413780a700ce105c15141a583b606fc60d41a18552105c6474185980207ca0c1c56909ed059e0ec8c81014d05960f384bd169214b40b3808e82b311c45d04147867a079c0a3899b191102ee0d485848017017408f40078682085c290400589d60c72001c005084a02ec19981ff03fa18a400180070c2a165c1a383030c3e002c2b38433097611143124007800e002e00286070382082c2fd4007884a001431480bb066607fc0fe856f0a1613541a481f50626182c25d86250a3e13b40d487b90c3d000e00280bb066607fc0fe80070c2a000c31284bb0015001e0028607084a02ec1998375000e07fc1b881fb068e263c28985a10b4616345b282ed05d62d140b2855f099e172423d400381760ccc001828f000a181c05d85a316ca2d14037837f0c3d000e00284250c5213b40028613059217fc0e880bb00060d242624003800a181c2128629013a180c0ea82c90bfe070405d833303f207fc2d185ab16ca000c2858b45058e07c4037843b0312187c0ac81b10f71002e1a4855c800b02ec199800b0aee12ec002869b01760ccc247800b81760d3419981ff03fa060c00584bb039e0c4c20383f709ae176c2d1816309ce0614346400b8306002c00280bb0da20bfc37581a10db5060e00281bb0976060c37580050db6002c0d0c2a50d35060e0dd81a10976001405d834d06660c0c35681830a662d245b285a1015a01bc623822e830706ec25d800501760b7437581a500160d340fd80b5172e02141728685033212240c1850f137906ee005800501760d3419981ff03fa0c4c20384d90bb6097c0dd843b02c60a2c5cb86eb07321a12145c1fd03fe02ec199834d080e176c12f81bb0876058c18984d90016001436d828b06d202142b986ea851700140fe81ff01760ccc1a684070bb6097c0dd843b02c61a6a12fc0bb069a0ccc0fe81ff0626135c002806f05aa299c0408678837700140dd81c1039e1a6a0ddc2d903fa07fc05d8333069a101c2ed800503760fe44f2825f0d82084423e86ad05660c0c36d425f81760ccc1a683f70b4607d20ddc0bb06660d340fe81ff192a0fdc2d184070bb600145c181bb13ca08be0fa86c0837702ec199834d03fa07fc18984d7015e0fdc2d1836505021a240c2c1fd03fe02ec199834d0626142c578400b800a02ec1a68425066607fc0fe86f10976073c16a8313080e0fdc03784d70bb6168c057816309960d9460c843b09ce0fe436185a70da50016005800505660d0c0c281bb06b608dc2b5825f0436113c14584c9061a08ba145c28b064e0bda12fc35b035206bc1188aa305b508de1ad82b3068612fc0c98b7108be06a40d782db07ea08c20ddc185084a1bbc212800509c219f40e3800b01760dfc34f806f03b218c2002c005030b13c4276825e800b02ec199800513b215da002c0bb069a0ccc00281fd03fe0c4c285800b046e10dc34b400593a207ec4e081f9135a002c05d8007000a0dc41b781850d9a0c140dd86a884bf1094377418583f627040fc89ad084a02ec003800506e20dbc0c286d3060a1ac40ddc25f12de16944ef418585ba10941ba8007000a0dc424389eb08f2172c269896f04b2012a005c0bb001606ec26e800b017606ec228844706660e7405d85af07de13ac4b78007000a096402581850b7207ec4e081f9135a0dc41b783d513be0f0c12f822a88a3111c05d834d066607fc0fe83130a162bc405d800b03761372223c00b017606ec0e084dc87df10942d880ba837702ec1a6833303fe07f40dd844707de01bc056852516ca10cc2b481a503e61a5a223c1c10d2d0fbe0dd80bb00161b5c18186a9069a111c2d583ee888f06ec05d800b0dae0c0c354834d066607fc0fe84d90a160fbc2d08433034a02d404280a50312127a1f7c0bb06660d9462382a90d7906ee05d834d084a0ccc0ff81fd088e0c4c26c850b09ae06ec34f8483038207640f88b45010a062461241bb88aa0d0c05d833309d609ec09f81a9037602b403782d905ae0e8c18f827704620fbc0c34447801602ec2238303084a111435884f1084a1a7c0d281f909c226b433e82110c7a193425286c2888b) (ReplayFast.packedGroup 6 0x1ed43d58443049902ce00d842908d6038c0f480b281c7006c3dd8429083e130c21380c389c6173c2608a0f183e155c0bd801903a6301c0dc40b98046283a059c18d07762c72058c7bd0f221e743d784cd0f69017e45d812d1101000e001805e80e7072c08783d90ace059419c81cb0ace15a45a48b6507ae30f464480ad007e016c02c80728037006c0588345081a05d43c280b3003602c41a2840d02ea081444c40b380360744058816d081a0d140ba8950816302c400d84d5027e13c405981e108ae066c25c835503a22574061876f125a24cc05c89208187006c26a80b1027e13c405981e108ae066c25c835503a225740618755121a241447780b9811611dc11740b391a2030c46e40b189aa006c002823680f7081448b401b80f6006c3fd80b1195a1162058c01b0ff6030c40a401b80f6006c05880c9108a232400f8738816322b406188ba803701ec00d801508e2329c1fc8cad073608dc27880cb05e202c43aa88fb11a2219c09581e7097a0714087814c8163030c3b789330a86237200dc1c500f613c405984bd01620d1420681930876006c163818d0172234443387a50256043c067814a81730b1c25e80b910ae0ba444540b98786238c17e87a0803701ec058834509e210341c581a9035602cc25e8ac7003624143aa8867121a0ce41ac810f05620a4c13685510251006e0cc81db0036222c17e879680370b6c26780cf0322007c3bb8077082e29e4554801b0842055a058c1c50172241447d81f1016214ac2a487a5019e30bc43340b98166030c496876f06e20582059c07b09e202cc1a2840d032610ec05c80c9067a245a064c34509e210340c98449071606a42078319030e30a401740b980f604dc4a4891718ce0bea059c07b09e208dc09b80e3120a1d5447d886711a2078c1ab8067016214945a480b30172243404284870f72111c16481b1035203245b840e3838a030c23c88dd125a1dbc440818b025601dc05380e30a6508de48b80c3127d01ee41688c512260ae403d82370782239c44c826712a10f0620684ed063205b422981a90836138c1e0842c80f701ec44c42db81b20a42086c259021904d626b879680f70ae4020847480db04d403d806c8573231444c82b91226315c16d42b98572226226bc29d195113564898237846e24ea15cc2b908eb254400f8784857313b418c82b90c1211d420983a50f0911d650a838885b72b4c2b3856916922d9462080a70eed0ae649d80c31225058643382db1101032620184090192058415c404189da0c6423a8040899f007c37f44598fbe1f3c3c8881d03ae0bf2227c0670f2d04a60f2812886231e7409587a0829b1fec0f88514829303642e782908237075c0c585ac822b033c37f40ab83de17540ed889c81232d9464e80ab0622046a039c0730121038e2aa8b65015a02ac0a4814d0622046408a80e287b7230c4534383899e23121b7c10f07b2273c61f433d91d60ba44a4412d837a04b217dc2fd0f7d04b6600812c846f20b41ed87848187030c11b889d0f9e076c63542db83b60b6c3e74237818614fc4188205067904fe278813e8187030c11b87cf05f62114002889885f72ebc16dc4a50f2d08de06182db0fda1c4411b87df000a20b211bc2fb104a08dc1b8881c846f0c64276823685f7150c22c8471105a0e0c40e42db81862ebc26a4237846e0dbc16d82fb089e2b9226ac4d5000a2fa45a344d5831a2d1a061c137105a226409b84d480830c6427684530082102406180c889ab0c043c2404989da141c024433d8a7e1c420c2c1c103b206120dbc33d036d0bf60e082fc89a31bfc0c78746899f29ac3dd44c9821e13221e5c1e9170215841e584e8846f0acc11b43db83b231aa0f8c05d0ff504b655b81f103ae1c9a061c2610aa501e61ed807881830304061808e801b04b4006401d86b20072264c47f027a174a1a7c34f0c75007620b8067003912fe27785cc8073075c01c43c7839e0f1a17ecc4103220bf2111c2a7044512ce02e8beb16510f0e0eb818b025609261248ad284cf062c095826686032f2c59442ef867a3222129cb271676094c51e426384d60f0c131422f86020bba034c069045d11d61bc841b071107fe25e81e5194a158c239847503fd12b60cb859886532ef419483cb029d055e27e8a0e827f074422b8981032e04bc0ab40cb819604fa251c0cf17f1127e5ee87fc893320a41ec8894892712b4502432785520c9a247c7f107b22172245c71707b21cb2241c43b0c1907fe09681fe890313c427040cb802a102420180ca830312dc0c0817f07be2f8a23dc3350e91068e0ed858f03862ff40b281a313c907560ed81d511c111e60ea81d90e8508de1a1856b046d117e209837685730ae4561445b89aa153a22ac1dd01ba29ca1b9c41705560dca0fac3490b0207d21e5c3cb17c511461a481f483430cbc0d043f183be0fc20fac32f03e90dbe276836e86ab13c41aa438389d60e0a189c1d90625111e2778574826f13b409b42cb874e0b2a222c1cf0a2111060ec8bf085e7073c1794439838211ba21bc1d703b21c82212c1d703b60764396440780ce2af2024c4ed063207442038049062e086420480c905f604ca093c127053a0492203c1d10092086a1fbcb2910010fd63a782051201020e0eb808287df142c1ec43db8a320032193c1e3064d020e200808287b3)))) (q (q (q (ReplayFast.packedGroup 6 0x167420e40278322006c5e0801307f2107c214840b080a0e245d781ef0ad2151c013882f0946226a013c19100362f04009840b0852107c2028389175e07bc2b48b510b35008e37f87bb050a2fd200cc01b0f0e226c0f48013105e0a142d98230802f16cc25f40138036004c21584270afe005c3de87910f3a1ebc37f879702d203dc25d81c909ca100408785d3027a2b6a00bc0130afe1084213842b004e006c00c801701fe2904527829d13f5006607e805e8027006c00980190f7a1e443ce87af0dfe1e5c0b484bb039213242724019802e033407d804f01fe040451b8a3d04d2008c11f8a42802f02c40c888c70fbe22ec04e88448027009c00c801b00be03dc0318c67178207bc2b3852d006e005c01880d901a603442be837d06f20dec008801312b203e408984f30076006c007805504d605e411d8022807707ac09c80f4806f033c0914031941e013c55680011542108c14c8aa8804f062400c801b00620f4c2158427084215fc02f80f700c6319c5e081ef0ad215b42a3849d006e057c0cc882d019e0004506810901b6009c121824f157e2ec455a4027819e2b6c5068adf153e043401d83b90b06161c29e84d301d2012c0138c2e806f15fc1e98189033a0f9c1ef80e301da00dc1df80cf0f9e1fb406e810b04b22bca01bc001141a09645684031803200c401b801b009e06642798269041e008a031c7fb019e02c201bc031009e006c07680eb06f2003c134823901c500c600c8031006e03640cc806281631fec05888fa80c7006c279825504d6008a028c10500c500de018801b03120064081819909e500c601b8019003602f4068858901b2062402f826b01c600c40828051127a23ec0ea8295125902f600d818901ee00dc00c819d0036062408184a900be124c08381150036017c1898bc103de159c296811d01c6046405e83970186033c0198141105e20543f6883109362acc2f2829507f610fc1db820b060d0466000825902310476189801b046a04742c98467021a048e3e782a11061043600d80cf00020abc140810c823b0c2c184829512a60cd447441158ff6045447d4037803610a4560811d009e00dc0078269004613fc12a411d8036173c21481890205046612b8a068207107407bc7bd0f221e943d783d50f2d03d60e981b88187030c07b81031431030e57b80f5149102e650789f3009e030c06780b8821b07140678401122a043444d411588022452086cad3139e30ba083ca03019e00cc41788150ff60cec0e481d90b510416082825104a50416125825704b228ba073ca3d154a09145194063994228ea019c1150e21008e494880910ea248459788ee8033006400d8033004610ac2bf80630f76039c53580fd955a0ebc067881480c7008c210857f085600cc00c801b07ce0f7c5fa827f031a038c076822b00c61ebc37f87a10f6e113c137822280c70414504806301fa046452a80f513dd03f6153881480c728041218aa0804700cc00d802301b2034c2c480d106f2003c07e87bb01ce29ac03182650476249a07ec4ef0962121c2448b75031a099411d80e281cf0e0c02f40238066008c00d87bb141e013c4f980b9016629ac06780c38a5e0002011c033003213bc21684190836104c083812913e6283c05c804f01da2f8c01180cf09120fb400084b1072a14bc1d381910406099447740b190ce245404ec10f08fd017e46387df117621141ea88ac8067039c0f4801b006610ac2bf842104620b3c5fa831f062a05dc08e80c3077620b4058805f11762114180873880bf033c56e8a9b14de048c09a403381ce006402f84130846106c04e810d020e04a40cc80a1105a00cc06c826b01f904a63ef8845074a1ce2086c8150ede0e94440405f81ce006400d8bf506ee02840c480b300be20b43dd803301b2034c135837901fb249c115820c8067033c07e804f006604c413482e1124903f6067814b14060a045288a5301fa27b2073c01901cd041e3c886ff074a1e5a073c19d09de062400d80a1025a108420d810d01ce167408340e781b216d40738487095d04363ef88bb108a22b445381dd168d041e00d81c7021a041c3fd88fb10ce033c08784b2820f281400d81c709de2ebc0f685670ad22d245b2814d01c6041c0148129045604c20a6ca0512ae130400d823504d60534243835b15160b2416584ae829b2ebc094800114063104185859308ce0abc14082ee825b13bc21684ab094e0f7c1f184e306d606c40d9831f06420db410f405f8ede017c47d40b3918e211445685010e71006600d80b31582107c2148019004600cc2714019803204b4059414b800201741da412d8852066421385cf0312107408641298252033c096413189ea0002096c71101722e92094c3db0e7104363c887a50f5e2ebc5a3410788b207b4067856d0002127412b810c81cf09ac115820d01c724a440488b711b221d447784bb078500660598429083e13040ce8131013a0062061c0a302e6041a00cc19d12f2109c00d8ac103a605c41f9841102260e8c00c826b16ea083449340b98e22019c3e740b38036173c2148427083e2b0405980b9073209fc0c680ed096e11c450786ff0f420c440b787b68173006c2e78429084e107c56087bb0172130c06140b38036107c56080b317ea063407680e307420e1420840e38036173c21484270972039c50787bd0f3a) (ReplayFast.packedGroup 6 0x31cc2998b4905562d442b38c1307b2203207ec0a703820d342998b4916ca2d442b385a107b220cc30684e7103d03ee02480f5840a029c5a4856707b220d2019c0e3006200cc102891a81d30814485403381c600c4024803306660d041598919014e0f1c29940338092320c1a68067014e14cc29b8b4916ca2d442a685a1091a323405680af1232058c27388cf0fee2d440b189e5072612ec01681e3021e01641ee83fd024a10c4019402786921cfc3a686f70e0e0aac013845481c700c407180e90ea6008c3c08b7f0ace152c29681d70662149c1fc81c306920a845ca8783055613bc3b08be107ce1bf43a2842d01ba104c539870e81d300c407182a50062038c01880e900460274075c0eb0ace14b407a82a10ef903d62b3852d05420d24179878e81d70d241ec80eb0e2a0b3438640ed8b4216ac296850b01d70a8424540e98ea2008c3ac8349059a0a843ad809d89de0272071c77f01d20acc3ab80e301020c7423e843b0666075c0e083490b7e2e54155876681d3038c3ab83490f1631c4179877881c71d5c024878d034a1c4a06dc2a90692325a06bc5d30bb62d240fb80b513ee305205ec1e30179034e199805f83c6101a02ec7130a7e1dc2018c009107600243e08719069a193c0ec81bf00be21241988ab10b1e20fc5a48369016e017442180e9108201a421a8b65006220f202ec0090e321f040ec805f1092163c5a48369010a0cc4558883f00ba034c4208573086a212c0d180871071034e00487190f82076402f8849069a03aa02fc0090f82002438c81d900be31ac41f405f80121c640ec805d0192036c425405d8012211a029c2e506d1002602f8bd301a6017c02e80d701c607641a6819b00a600243e5889111122f14429812f0b1e2d24296858506d22acc0d482e5095a14ea004c1c30662002407a87cc80130764198805f033603a444b8009060a21cc1f382690b1e068c42a850f08d903a60e1833101e9014e198805500a61f2c44881a310a500260ec81c3069a0cc42eb8a87150a09f41c682b70b460b5401f83ff16a2002421e860c81c721b407481e7098e31b43e2834d066212ec071886505fe0d4415882b7157a12842d040e38336015442680e3060a217c1f3826b04d22f9c2ef879281c70d34198827d06c616842d1816516ca045c4be40d380be017406b871d0e021cb421280d3069603aa06bcbd301ae038c0e1834d033613bc04e80f701da2224429808b0882063c3ca40f789de04bc24481e9030103b60e1833101da03d617f846e81db07641a687cd01d70bcc61a40e381c603a65e9886281c713bc04e886506a216845a48b970652213206bc71d01a613bc04e872506a216ac28583290de6067a069cbd30e45034614f855c80bb017c5e9805c813b066c223896504fe10641d6405d80be034c02e886b03b207041a68333013a228c0688055143a035a068c1d9069a216c16a83650186054a04ec1d9069a017c0cd84ef01a2035a02ec45703a20d340cd8c3306aa13c409f8005097226041fc8b0901c601745e2809d0f862b34428405d8faa2244443887b00ba0ab410440e390fe225c3e6885500ba051a06dc3b30402030c2b340d38e56115c0e8870118660d5409f80050e421c943968b2916ca0272068c88f060a287443c84870789026e03480b680bf1ca443487d10136070c0ec8657069a0cc42c78ab11692220c1b480b700a62234034843516ca017c43b40c785560d9205fcb65030501a601f80690159026e05f8729113e026c44982ff111a02cc02188a1178a216204dc86900921094161834d111a228419680c710b2065404d80a500de2d142928b65169214b42d180b709360a741d440c78382223419688a1084a0b541d480c30ace30d43e840c3869a2d242968490817f02fc3944079805a01e205fc3bd10d102f61a680d681730d6c25f40b389da1382058c1dd024902ae487830311e101ae0f284bd021e072c199898f056e329413e85a10b4616ac20a847707fe023c5b2831b03fe01ac056409d8bc6168c19a835110a501fe063889e80c70a5c2e3405f8556287a01dc1c1066606dc2938281172900de0eb80d6806701ac05f40318b460382015c2ff01ad009e22d8360804713c41a28390803f0cfc25d858f0056069c64d4019868201fa00bc3f91705004e00c80130eaa005c48b87fb003e219a009c01700261e443cb84cf0f7d004e00d8bc1002e064405585670a5a004c4a982a11135004e00b819100362f0405585670a5a048c0c8801700362f0405585670a5a004c28082a10f11004e0c8801700362f0405585690ace004c44e8727047a0fe416d852d0936064409a8c4a802f005c00cc01b0165005e00b879700361ef425d879100461e940eb818d0622092200bc0130036005c3fd8867122a1d54067810f0976078c00c8bb300260b6c3aa886700ce29c200cc1c507f2107c214840b080a15141c48c4c802f006c00b801909de253a00cc0270036005c41780cf0322006401840178026009c16d8191006613bc211803703d2004c0c8801703ae0a542d984e9036a125c4a28291170608541384037885613bc0ce80b88067009c01980370f9e1404388403783d2004c16d8191019e2ab42d98277046205dc210841c802f005c44c4033804e064400d8bc10062033c01987cf02361fb2018c01305b62ab40ce812d0842)) (q (ReplayFast.packedGroup 6 0x70c00481d7022a00ca006c13b00120014021800d0e0e075c019834703a209ec015870c801b0014021813b00660024383800d00772f4c386400d81da0d42002c33300760034094813b00660bfc18180050012010c0cd834705ba32345e981e3007a04640b1843b010a097c476403d83c601e4484400d8076001409d8009006600f40af800d027600cc17f8303001200140f18347191a017c558811902c610ec042813b001208144858901171623d202fc13b006600240f1804303360d1c02f807987b204442b3806f16922f4202fc13b000a002402dc205123900361a383630b56142c1ec85a316a22d942d081e3150a022455e806500c2043c64683ab00f2016c02f891d0976058c21e800c80bf078c5428089157a018425e8103194900f601d8005008604ec019800917a6017c17f804d0382013401e808587b22d9c08d405f83c60d1c5428363011616ac28583d911ae01ac46a403b827600240f1804300660d1c16e805f0076053c0428a85016a2d242b38c5b17a6042201dc005027600240f18043033600cc1a382dd01560c0c17f808f03822f4c08588051042191401d408f827600cc05582ff0606001400481e30086066c1a387ff0c7e20043f981cf0077023c01d40ab80be001409d8043033600cc1a383630872168c2d0812f0ffe200404dc0bb0959017e002813b0012078c021819b00660d1c16e809b17a613bc02f830305fe04244028821038212e408c84828137010c09d803305ba035c0e08bd3015611ba002c3330086115c09d8009033600cc04d8481000a13c4011813f09720b74061835101c202cc02640c38b560fbc08040b38a7e247a026c04d119d026e02184570276066c019809b06060bfc24084f109722012055c2dd021a042a04dc13b0012078c021819b00662a140458005018604fc2388ca50fe1010e021809b01a604ec019834700120ccc055878b039a2ac43b8875703ae047418740438666034c231809b02760204019800900860c0c16c8765042201743ab40438156034c09d8043013600cc1a3800906c616842d5852d0a1611ec1ec80b30eb502ae389809b866604ec0198123019a00240f180d305ba045c09684bb039a026c055412d82ce246204dc3d90ace030404d40ab81562ac421a88fc822f04ec01981230606033400481e301a6020415d8347025a202c21d8b7d064e205a03ccc8d022e324c64e869900f104b641981cf0232058a094c13b00be0022066c13b0012078c069803308c630ec02183f902460c0c094812d07b20dbc2b380cd169230345cb818911b62d1c60188de825b010c16e80ab11a6300c24f8b96825304ec01980d300861fbc5e280b31069034e09d803305ba034c63f898f0b56142c004812907b21d5a094c13b00660d1c00480370e0d034e09d800900660b74069812302ce31ba081c4730019034e09d803305ba040c06941238276034e0698008823b0c0c3c584350ec904062d085a30a5a2d94594810111f104662e985db169207dc08c40698c9201a208dc33103b20d342c781170a05046605a8117969212ec05b80c100d104561a38616809b077c5e2808b009a242a086c2ff178a1faa085c82305fe20aa084c7f705fe1fe206bc7e71001030e0e884f108ae086c18b8219096204cc23040ad869a0ccc16a836503b2030a047c47101ad00fe0e78b6516a23074056400d869a0d8c2d185a1150a2af418d808f007e003206bc4b501ae16f201dcbc70b2a00ec5594103904e0bfc40f40ff81fe0dfc51340ff81fe14d455640ff81fe0fac56b410192020cd446640f987ee2402068c3630b422d240f382b713060f5c61e82e701a103161a08caf05a60a3415a80c481e7090c59b40eb81f20b8c07940e383960ccc056408394ee2ce414d8b3e80e70a7414d8b4307922ce201ec94b178a239201dcb8f00d100be1ef8421084e15940174033806200cc01d803d01c601cc024808303a2115c278821903f21c3a039c031006600ec01e80e30eda1adc1998073126e204c04dc1c1069a075c1ec858f0ad20bcc5a48b6501360da2039c6b709e200142708813127201cc49540e38ea6012447c403d807600c401e80e3009203aa07dcb4b0071020e3c080830e1d03ae29f870e81c700ec018803d00921d4a01ec03b006624d201dc033006200ec07d80e3065e0c9c1aa809d007a03aa07dc0e30092027454183550eb21d6c01e8751065e0aa413782a10582178c5a88541057a058a071c0fb02060d5404e803d01c608141a68101128100f60cd845d007a02041f380a5096a0bd41344103813a1dd407d81a50e1503ee04e83f480930cbc193403b807601240c2803081c714044974049806601241618c77007623f406dc32700610126019803100760d340248101120d012648c88fd009206ec48d403b806600c43ab80db0ee2075c1a4803a81b7038c3b98c7903ae036a071c0490ee206843c640338062038c01980fb0206140401180a71692159c24c410787ce09a425b82330149040e5e9802312220d344818101814e03f60e7837481f700cc071803101f603f4280894c81fb07440b680f481f7243c019c0fb0066008c0718031013a14041028167106d03ee019803101c6008c152809d01d20d3410280a7123a20042998b49039a0a22019c03101c600cc07d833301fa0acc1a08081063a0b5c21d8067014e) (ReplayFast.packedGroup 6 0x22f422881d9069a00142d085a316922d941b480b7165201a43f1404386660d344018043103100f6199834d0086250201bc333117e230445a81a30606229404388b880670d2401982ab0eba2ac43b3403386ca168c5b28b29071e1dd2011c00d000a00f41e081c70046076401982110b6e09ac13180c507ca11a415a8b7700de10d45a28c69106500ce01183c1006600dc035807100e6059c40540738666012a038c1d910ee0c0c44987d1113e0e1c00f885880d70ccc1a683630b420a8c5a480a7113d00de1a6800500520e641de803700d6059c40382070fd101ae1868523088100de199830300960232019c33307820014018804b02ce00ca016c0bd0061008e1e080230b6e10d43c540238666008c01b8063069200b41b240638b4616ac2858c7100d6067a01bc0050e75008e014839909de0d24011803700c60c0c0fd870f0f02007c3a240638e121d9c5ac801f0e8100de53b8b3f010601cc1154023800a00c40118036807b003403880630b6e03d401e407f82ce1f9201ec4350b6e0ef4450803d00fe224a01ec031069a00f40c8879880c7018c044820506660212044c42f10ed018e2128cad01120814029c03100c6014c0478873010e213a047c03106660d3404680870086216a046c03106660d34021889480a700c404687c710f20ef42b8858f0b762d24029408d86060ef2044c33300f202160258167101d01e6199834d0062228c021887a80cb3264032878280e301c403ac78d0e260694394407180c20d2400681c1066610941a08cad0b6e01c403a8077010e2e54155871f0e12099c3a040778e4a0694387407589161e0c3c784450ad101c60308349084a0194038871f034a1c22038c1c106660c0c070816b006e168c035c1450e5501963968769060600da030c0050e0600c40d2873c805b0aac3b24003869a0ccc1b185a316ca001431f87d70f8a0a2c53381e3005a2af454280610005017e18187f2809b07d4594402b815200aa01ec1c10079010e15180c6807b1104172822080671f8c21a87d880471cc41818736801b0034199803d0066008c3fb886303c6010c48180e9014e019c29b854d0f4630141d2845f119d012e0f1806705560baa021c00505ba0c0c63788ed07ce09ac13480d90f46013c507841d033213bc02640238066003401e8005060a010c011852516ca168c5a480a708a22182021c005008631045b585251692012c053886a809714b45a480a7081a21a442f83e7019213c44368c270859010e1a688af0062029c10280fd116603244584033801a00f41a6833306c616845a4805f001a00f41a6833306c6168c5b285a116923104019403d800a1cbc3a8809916d62d943ac87570b4613c41a8875306921314182874d07ce302c13582df044e08a406c86f701e21072011c06b00ed0036011800d0086012c01e82050f95012e01e88230f96207c199804b064e2042025c0c910420bb40534043800a1f7402187e5040a00c2021c333000a010c06d87da80870d340028031014e03f43f180c90fc100360ec8043007a0ef4025800d00b221f42528794801b01940068167111900360b3887d001a2ac409b888e80cb24c429f889080970ef401e804b00b201e4446405980c612f40e0833303b20d341ec8c4f0ace04440578b490a5a030403a807100b20da405b84db05ca01940ae8be480f3012c031803d077a0764429858f03b20d345a4852d06d2136c17280551111018e0e08579015a159a025c03d02ce2244446833303b20d3406484ef111e0a8c00f836510a60aac27c83e710e1007e0e0812b003d010e0b38030807b07640a140238046018c021803d08a21c2a01ec043007a11443b5403d98822d942b4845107b21c82011c0790666001401181bd007a010c042870d0c1e0d241b282ab0e460f6408781d70ace15a4088854b012201d4038812700b2052437d8191019e037c06e821703fa143428e804b011a280405089fc810b31045b582ff16ca15a42bc808507b21c4c0648714810b1c9439480b90e3500f603c8023007a021438681a50e4502160ed814280470ccc00287350e060bfc18281bf0e6e1cc439d83e707a2036437a80230e7a13bc1ce841c8047008c6484079866601e4021828e80f30d2401b803080ef31043eb406b9652038c47b80771155018e00287030e6614fc018405f814e218a021c5a30b562d942858c4106be1bea01ec77d18822d942b4848a8067029c018402b86820cac1398018804f1fd42ac8860803f062c00f402383b60d2c25e81c1065a04440f982bf0ace10cc2968062801b1f2c429812110f9002619a85090af1001619980050276010c0cd8033001200ac006830305fe008c5e9804280471d443af81d7022201bc2778106801b008c015813b0012003408780050086066c019834706c616842d185ab0a962d4428583d90eb212ec64f843b17a613bc3a884b9069e0ca437b80270e7e037414f80b08077168c2d58b650a160f6463e402b801a001409d8043033600cc004802300762f4c17f802a80770d1c09d83630b56142c1ec875900d61d6a011c0050276010c0cd803308ae008c18182ff09e2120425c875e804704ec0068005008600cc1a3800906c6168c2d58b650a160f6463d80230e9d00ae18187510efa1d7c3bd81d701ca2e6c1f38158801b0014021803b000a04ec383800d0e2a))) (q (q (ReplayFast.packedGroup 6 0x3c00b83cb092e0fa40bc80b4802f130419181b9045a044c1c083e90169002623281e9025e0544004801702fe15840278045157601d200bc4df092e0fa407f4009879605f424b83e9141e155c07780b4800f00e40038013085210ac00d84f3176a0084040800900ea02942bd809f06b60062003c039002602040048017016e04bc00180a5000e025c06a801f0049005e0098081161e289c623802d162500260c481950096015404780170012013200bc04b002e175202ac0b1007e121400bc0170ad10126097803505a2156a01cc0390026011c00d805517a601fc043805b0112023404a807a8073004c00d8039032e03dc013819701ee03440e08bd303e601fc03d809b011900e6009803917a6021a01cc0370096023c5e9808d010a02240248039015101de01b804300d602640208073007201da045c03700a20174059806500f2018401cc35301162fbc01c400980ba024c038803f00ce00242a78539017902de05b8022813b152c0338008805b09640164095867e068a023c09d002500a605e807080330acc0238bcf012a0062006c02904d600b2002cb65182a01bc0cd8bd302b6016c01a800d000901d61348075005902d6132820d0059005e1a0833f16a20f1c4f28325002d00b600d802c814f02e4035408f8386073402e404b803600ac01d80af011e012c0e080fb014d01d603a80cb016a033451a40d380960144558804281a3109401f81e50065033e04d8b7e819b032c1208a42819701d405a8257047e28da05ac25b04b203ca03ac0e7154a09741238b3280d309841e54037816a00fc0f18070805b01d403480370a0200b2064c01b00c5026e0cb812f0ace026c2b440c7986e056a062c0010187070c2d440c18132063c02140bf817e305205ec0a7007d00060008bcc8037000400d40bb8002134205cc00103e102de0008be8816b00045d740b380021f3a058c0010e4d02be000889a815b000449e40ab800224ea054c0011285028600088568133000446e409380022342048c00111cd023e00088e8811b00043bb40898002238a043c00112090216000888a810700044a2407f8002251a03dc001129101e6000882480ef0004499407580021d8a039c0010edd01c6000875480db00043c2406b800223ea034c00111dd019600087ec80c70004417406180021c4202fc0011029017600087fa80b7000440e4059800220b2029c0010f2d01460008790809b00043d2404b80021ef2024c0010f69010e00087ae80830004440403f8002219a01ec001113100ee0008786806f000449440338002245a018c001127d00be0008830805b000443a402b80022452009c001002500a602881050052094c1278b2a8053096c64540278002219c03d875480470004489401f835a146a00cc02b003100561f1802e801b0cfc01f400983ba3012002cb0116220b1453f4003812601b2000c001002a002400683330006001400f80290fe9007e00f85a10b462d245b280a716522182002c333000a0e6c1cc80230976009c5588029864e1f12013c8ab10c223340f180a70256009c299402391fe0c9c435401f88a223f2001c33300020054004800d04f20f0401185b70052007c3fc805f0005008e01188f10666012c434401f878216dc1cc84ef0052007c25d802d0062217c46581e3014e04ac62f403180960aac10e8864805b0014018804b1151007e435804b11e500060048333000a1cbc00a800d069200b41e08759086a1d3415583650b462d945a8814905f2000200ac009002a007c016803d040a0134430402d8e0e1c743a7803b08a1007e07c81f512010056004800d005a007c0198435002a016c4354033866600dc019403d840a1f1201bc20510d1007e0068009005a16dc1998a83006616dc656833306820814435885f0556007c1b28865088a168a019c86d009623d2016c75b0e3a1d5c19985b70e9a07941b94023886a246200fc4bd0606034200ac21104c60d0420683671725002600680230012005400f80490062013422885ab0546142c3e9857900821f0a00fc18503b200c43e4888307360e64442801f10a100560048023001a00b400280330a7e1c0c22885ab0a1615e400a870480670134380402d8046002400687210e1600ec385872107b2159c2a5810f086e0ccc1a48365024e1be406e8743002b0e6402e4009884a008c006800900660054199802d006e010c193845105460a1c3e94037806e0ec41af8567169214b410080a7092a221a016c061005a018c2284033806601cc01e40438666036a01ec88302ce081440d4037800a00c43ed81a5118100ce039802c802b0d0c00a84f1194e0bc460582f712ba1024201835d16ea06bc1128282805b1c8438581a50ee90026011800d0576001400481c7066600cc016806900d601c2016c333006600b4193842500a601e2016c42500ca00b4021803d077a0164029402d800a00b401b87da806700cc385870103421c5a004c023001a002403a807100e711442d18b65165220d40d087d080e30ccc032804b1105019643782051245002600a84f105e211c4065800900ca01cc228807080e716842d5852d0a1616ec2bc848e80e3329c27880cb002a001421383cf0b9e10741d8406586660014018804b00fe06ec45a4009866601840328077071a0024181874080d711442d182a316ca2ca44194069800a) (ReplayFast.packedGroup 4 0x1f4037808f00060cdc00584cb07f2003402680270046028c07b84ef01d616cc225400d83ae2fda002c01300060cdc0068015032a0014036833703c6006401140058026000c19b8005001a00540ca810f01ee007c038801d0065007e0098003066e003400a819501ee034400c40158126075c048800f83360062006c0030026007c011804d02be003c01a800d084e0a42007c0130336008400182bb02aa056c2268015001e2d54507804f0169003e00783cc80430f4405283e7006a1744507401f866e007c0cd850100d9007e0ee80198a4e2e6c1fc843b018d0016009808f00060cdc02e805103ae016400b8065031e0e7c2ea843b000a15a200bc19b00ba023c07b802f00c2026c578400b8bba142c2e98b4916fe00a2001c0030072020a004c01b005602bc29f8062800f023c2f185eb16a2142c27281ef00b9000e01c8013000e000c055800900160162004c0d1091a00da001c039000e002400180d100b202ac005c01b001631ac015400b811e139420085d90a92002c01e4009809602dc047833f00ee002427284010bb20314008c549007e029c08f400980ba019403c83f100c1000e00980810036034c0ca8bd500260654001808108ca0024052809707c200d41098155004a015c190827500d1002623281e9025e002402480d50022)) (q (ReplayFast.packedGroup 3 0x2c0008003066e149a006c0070026016400b80c88017001400d802b00d60174047840109ca00442ec4007800e01c400380bb000e002c002807300c20f54058400b803600ea003c00700160014025800d00d6024c02684e5013a174a006c04b001a2cbc060400d8096073408781e307aa175402180990ace03742a580670249002e00380050006012c029803f000201040508337031e10040614007816601740ec80c900ca001402f8051031e0164003800b008e0a84017400b819201740e1808a800b006c002803b015e006c002806302ce00aa002c0030026001401f83370162000405f806f001e00f2002c013000a) (ReplayFast.packedGroup 1 0x2801b000200240564001801a00140018001080202aa001c013000e0654006800b000a000420080f700e6010406780308003)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16986 : (runProg 6 (evenMask 217) (s16986,get4 s16986 0) p16986).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1.H4 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3947 := (m.poolC true [41] [16, 32] 1 0 (by decide))
  have Z3951 := (m.poolC true [42] [16, 32] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 58] [60] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6643 := (m.poolC false [43, 57] [60] 0 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6671 := (m.poolC false [51, 63] [60] 0 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6707 := (m.poolC false [57, 63] [60] 0 0 (by decide))
  have Z6711 := (m.poolC false [58, 63] [60] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  intro h14 h24 h39 h60 h64 h72 h76 h80 h88 h103 h108 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u71 := (R u88 (R u80 (R u72 Z387 72) 80) 88)
  have u70 := (R u88 (R u80 (R u72 Z393 72) 80) 88)
  have u68 := (R u88 (R u80 (R u72 Z396 72) 80) 88)
  have u104 := (R u88 (R u80 (R u72 Z399 72) 80) 88)
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u79 := (R u80 (R u76 (R u72 Z808 72) 76) 80)
  have u96 := (R u80 (R u76 (R u72 Z820 72) 76) 80)
  have u112 := (R u80 (R u76 (R u72 Z821 72) 76) 80)
  have u87 := (R u120 (R u88 (R u72 Z1237 72) 88) 120)
  have u86 := (R u120 (R u88 (R u72 Z1243 72) 88) 120)
  have u84 := (R u120 (R u88 (R u72 Z1246 72) 88) 120)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s16986 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5463 u86 86) u96 96),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6795 u68 68),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2754,(R Z4206 u79 79)⟩,⟨⟨(R u76 Z501 76),(R (R Z5554 u87 87) u112 112),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1940,Z7307,Z1940,Z1940⟩,Z3028,(R Z4495 u112 112)⟩,⟨⟨Z1004,(R Z5724 u96 96),Z1004,Z1004⟩,⟨Z2244,(R Z7690 u108 108),Z2244,Z2244⟩,Z3325,(R (R (R Z5208 u79 79) u86 86) u87 87)⟩,⟨⟨Z1409,Z6378,Z1409,Z1409⟩,(R u113 Z2511 113),Z3684,(R Z5301 u79 79)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5492 u86 86),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1765,(R (R Z6831 u68 68) u104 104),Z1765,Z1765⟩,(R u120 (R u88 Z2873 88) 120),(R (R Z4244 u60 60) u79 79)⟩,⟨⟨(R u80 (R u76 Z597 76) 80),(R (R Z5585 u60 60) u87 87),(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u39 Z1999 39),Z7513,(R u39 Z1999 39),(R u39 Z1999 39)⟩,Z3082,Z4556⟩,⟨⟨Z1160,(R Z5756 u112 112),Z1160,Z1160⟩,⟨(R u109 Z2319 109),(R Z7734 u108 108),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3428,(R (R Z5226 u79 79) u87 87)⟩,⟨⟨(R u29 Z1472 29),Z6536,(R u29 Z1472 29),(R u29 Z1472 29)⟩,(R u113 Z2553 113),Z3758,(R (R Z5358 u84 84) u112 112)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z5514 u87 87),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1824,(R (R (R Z6862 u64 64) u68 68) u104 104),Z1824,Z1824⟩,Z2964,(R Z4330 u86 86)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5624,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z2150,(R (R Z7539 u104 104) u108 108),Z2150,Z2150⟩,(R u109 (R u93 Z3147 93) 109),Z4615⟩,⟨⟨Z1316,Z5816,Z1316,Z1316⟩,⟨(R u109 Z2360 109),(R (R Z7807 u64 64) u104 104),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3512,(R Z5248 u79 79)⟩,⟨⟨(R u29 (R u14 Z1503 14) 29),(R Z6599 u64 64),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,(R u113 Z2603 113),Z3843,(R (R Z5418 u86 86) u87 87)⟩⟩,⟨⟨⟨Z314,(R (R Z5533 u87 87) u96 96),Z314,Z314⟩,⟨(R (R Z1865 u104 104) u108 108),(R (R (R Z7009 u70 70) u104 104) u108 108),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,Z2990,(R Z4418 u87 87)⟩,⟨⟨Z944,Z5679,Z944,Z944⟩,⟨Z2197,(R Z7566 u64 64),Z2197,Z2197⟩,Z3258,(R (R Z4699 u60 60) u112 112)⟩,⟨⟨Z1368,(R Z5996 u68 68),Z1368,Z1368⟩,(R Z2457 u16 16),Z3593,(R Z5271 u79 79)⟩,⟨⟨(R u29 Z1566 29),(R Z6672 u64 64),(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u120 Z2660 120),Z3881,(R (R Z5440 u60 60) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5468 u86 86) u112 112),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1723,(R Z6801 u68 68),Z1723,Z1723⟩,(R u120 Z2771 120),(R Z4216 u79 79)⟩,⟨⟨Z525,(R Z5566 u87 87),Z525,Z525⟩,⟨Z1956,Z7314,Z1956,Z1956⟩,Z3032,(R Z4519 u96 96)⟩,⟨⟨(R Z1011 u24 24),(R Z5736 u96 96),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R (R Z2267 u12 12) u60 60),Z7699,(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,Z3337,(R (R Z5212 u79 79) u86 86)⟩,⟨⟨Z1413,Z6416,Z1413,Z1413⟩,(R u113 Z2521 113),Z3708,(R (R Z5306 u79 79) u112 112)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5497 u86 86),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1800,(R Z6839 u68 68),Z1800,Z1800⟩,(R u120 (R u88 Z2881 88) 120),(R Z4251 u79 79)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5598 u96 96),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u39 Z2032 39),Z7518,(R u39 Z2032 39),(R u39 Z2032 39)⟩,Z3091,(R Z4579 u60 60)⟩,⟨⟨(R Z1172 u24 24),(R Z5781 u112 112),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u109 Z2325 109),(R (R Z7747 u64 64) u104 104),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3454,(R (R (R Z5232 u60 60) u79 79) u87 87)⟩,⟨⟨(R u93 Z1484 93),Z6552,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u113 Z2557 113),Z3763,(R Z5376 u84 84)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5519 u87 87),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1828,(R Z6871 u68 68),Z1828,Z1828⟩,Z2973,(R (R Z4357 u60 60) u86 86)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5646 u112 112),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z2158,(R Z7544 u104 104),Z2158,Z2158⟩,(R Z3181 u64 64),(R Z4655 u112 112)⟩,⟨⟨Z1328,(R Z5846 u112 112),Z1328,Z1328⟩,(R u45 (R u39 Z2384 39) 45),Z3531,(R (R Z5255 u60 60) u79 79)⟩,⟨⟨(R u29 Z1507 29),(R Z6612 u104 104),(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u113 Z2613 113),Z3856,(R (R Z5422 u86 86) u87 87)⟩⟩,⟨⟨⟨(R u1 Z408 1),(R (R (R Z5539 u60 60) u87 87) u96 96),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R (R Z1869 u68 68) u104 104) u108 108),(R (R Z7087 u71 71) u104 104),(R (R (R Z1869 u68 68) u104 104) u108 108),(R (R (R Z1869 u68 68) u104 104) u108 108)⟩,Z2994,Z4430⟩,⟨⟨Z962,(R Z5700 u112 112),Z962,Z962⟩,⟨Z2209,Z7585,Z2209,Z2209⟩,Z3263,(R Z4722 u60 60)⟩,⟨⟨Z1380,(R Z6012 u68 68),Z1380,Z1380⟩,(R (R Z2461 u16 16) u64 64),Z3615,(R Z5276 u79 79)⟩,⟨⟨(R u93 Z1592 93),(R Z6707 u64 64),(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R Z2678 u84 84),Z3885,(R Z5444 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5474 u86 86),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1749,(R (R Z6810 u68 68) u104 104),Z1749,Z1749⟩,(R Z2785 u86 86),(R Z4226 u79 79)⟩,⟨⟨(R Z536 u12 12),(R Z5571 u87 87),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R (R Z1973 u70 70) u104 104),Z7490,(R (R Z1973 u70 70) u104 104),(R (R Z1973 u70 70) u104 104)⟩,Z3037,(R (R Z4535 u96 96) u112 112)⟩,⟨⟨Z1065,(R Z5741 u96 96),Z1065,Z1065⟩,⟨(R u45 Z2300 45),(R Z7715 u108 108),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3357,(R (R (R Z5217 u79 79) u86 86) u112 112)⟩,⟨⟨Z1424,Z6432,Z1424,Z1424⟩,(R u49 Z2525 49),Z3724,(R (R (R Z5322 u84 84) u86 86) u112 112)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5502 u86 86) u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1815,(R (R Z6847 u64 64) u68 68),Z1815,Z1815⟩,(R u49 Z2902 49),(R Z4266 u84 84)⟩,⟨⟨(R u14 (R Z696 u13 13) 14),(R Z5606 u96 96),(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u45 Z2084 45),(R Z7523 u104 104),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3100,Z4587⟩,⟨⟨(R u93 Z1286 93),Z5801,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z2332 45),(R (R Z7769 u104 104) u108 108),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3460,(R Z5237 u79 79)⟩,⟨⟨(R u93 Z1489 93),(R Z6572 u104 104),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u49 Z2577 49),Z3771,(R Z5388 u84 84)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u12 12),(R Z5523 u87 87),(R (R Z167 u8 8) u12 12),(R (R Z167 u8 8) u12 12)⟩,⟨Z1832,(R Z6946 u70 70),Z1832,Z1832⟩,Z2979,(R (R Z4378 u87 87) u96 96)⟩,⟨⟨(R (R Z930 u84 84) u86 86),(R (R Z5658 u96 96) u112 112),(R (R Z930 u84 84) u86 86),(R (R Z930 u84 84) u86 86)⟩,⟨Z2182,(R (R Z7551 u64 64) u108 108),Z2182,Z2182⟩,Z3205,Z4667⟩,⟨⟨Z1351,(R (R Z5867 u60 60) u112 112),Z1351,Z1351⟩,(R u45 Z2394 45),Z3543,(R (R Z5261 u79 79) u96 96)⟩,⟨⟨(R u93 Z1533 93),(R (R Z6627 u64 64) u104 104),(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u113 Z2617 113),Z3868,(R (R (R Z5428 u60 60) u86 86) u87 87)⟩⟩,⟨⟨⟨(R u14 Z465 14),(R Z5544 u87 87),(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u109 Z1905 109),(R (R Z7094 u64 64) u71 71),(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2999,(R Z4450 u112 112)⟩,⟨⟨(R Z986 u84 84),(R (R Z5714 u60 60) u96 96),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z2215,(R Z7612 u108 108),Z2215,Z2215⟩,(R u120 Z3301 120),Z4731⟩,⟨⟨Z1390,(R Z6064 u70 70),Z1390,Z1390⟩,(R u49 Z2497 49),Z3619,(R (R Z5282 u60 60) u79 79)⟩,⟨⟨(R (R Z1629 u16 16) u64 64),(R (R (R Z6730 u64 64) u68 68) u70 70),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R u113 Z2713 113),Z3927,(R Z5453 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5479 u86 86),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1759,(R Z6815 u68 68),Z1759,Z1759⟩,(R u120 Z2815 120),(R (R Z4235 u79 79) u112 112)⟩,⟨⟨(R u76 Z547 76),(R (R (R Z5578 u60 60) u87 87) u112 112),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u39 Z1983 39),Z7496,(R u39 Z1983 39),(R u39 Z1983 39)⟩,Z3044,(R Z4545 u96 96)⟩,⟨⟨Z1114,(R (R Z5750 u60 60) u96 96),Z1114,Z1114⟩,⟨(R u109 Z2315 109),(R Z7726 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3417,(R (R Z5222 u79 79) u87 87)⟩,⟨⟨(R u76 Z1449 76),Z6500,(R u76 Z1449 76),(R u76 Z1449 76)⟩,(R u49 Z2530 49),Z3735,(R (R (R Z5337 u60 60) u84 84) u87 87)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z5509 u87 87),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1820,(R (R Z6855 u64 64) u68 68),Z1820,Z1820⟩,Z2942,(R (R Z4294 u84 84) u112 112)⟩,⟨⟨(R Z750 u13 13),Z5619,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R u109 Z2121 109),(R Z7532 u108 108),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R Z3104 u108 108),(R Z4603 u112 112)⟩,⟨⟨Z1304,Z5806,Z1304,Z1304⟩,⟨(R u45 (R u14 Z2336 14) 45),(R (R Z7781 u64 64) u108 108),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,Z3465,(R (R Z5242 u79 79) u112 112)⟩,⟨⟨(R u93 Z1499 93),Z6588,(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u49 Z2588 49),Z3799,(R (R Z5405 u60 60) u84 84)⟩⟩,⟨⟨⟨(R u14 Z255 14),(R (R Z5529 u60 60) u87 87),(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1836,(R (R Z6970 u64 64) u70 70),Z1836,Z1836⟩,Z2986,(R (R Z4410 u60 60) u87 87)⟩,⟨⟨(R Z934 u86 86),(R Z5667 u112 112),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R Z2186 u108 108),Z7557,(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3209,Z4686⟩,⟨⟨Z1356,(R Z5978 u68 68),Z1356,Z1356⟩,(R u45 Z2398 45),Z3575,(R (R Z5266 u79 79) u96 96)⟩,⟨⟨(R u29 Z1556 29),(R (R Z6651 u64 64) u108 108),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R Z2652 u60 60),Z3877,(R Z5433 u86 86)⟩⟩,⟨⟨⟨(R Z483 u12 12),(R Z5549 u87 87),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1924,Z7204,Z1924,Z1924⟩,(R Z3020 u60 60),Z4463⟩,⟨⟨Z997,(R Z5719 u96 96),Z997,Z997⟩,⟨(R Z2238 u108 108),(R Z7622 u64 64),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3319,(R (R Z5199 u79 79) u84 84)⟩,⟨⟨Z1396,(R (R Z6166 u64 64) u71 71),Z1396,Z1396⟩,(R u113 Z2506 113),Z3641,(R (R Z5295 u60 60) u79 79)⟩,⟨⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6743 u68 68) u71 71),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2734,(R (R Z4198 u79 79) u87 87),(R (R Z5458 u86 86) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5464 u86 86),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6798 u68 68) u104 104),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u120 Z2762 120),(R Z4207 u79 79)⟩,⟨⟨(R Z510 u78 78),(R (R Z5556 u60 60) u87 87),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1943,Z7311,Z1943,Z1943⟩,Z3029,Z4506⟩,⟨⟨Z1005,(R Z5732 u96 96),Z1005,Z1005⟩,⟨Z2247,Z7691,Z2247,Z2247⟩,Z3331,(R (R Z5209 u79 79) u86 86)⟩,⟨⟨Z1410,Z6406,Z1410,Z1410⟩,(R u113 Z2514 113),Z3689,(R Z5302 u79 79)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5493 u86 86),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u39 Z1770 39),(R Z6833 u68 68),(R u39 Z1770 39),(R u39 Z1770 39)⟩,(R u120 (R u88 Z2875 88) 120),(R Z4246 u79 79)⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R Z5586 u87 87),(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨(R u39 Z2001 39),(R Z7514 u104 104),(R u39 Z2001 39),(R u39 Z2001 39)⟩,Z3083,Z4564⟩,⟨⟨Z1167,Z5760,Z1167,Z1167⟩,⟨(R u109 Z2321 109),Z7735,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3430,(R (R Z5228 u79 79) u87 87)⟩,⟨⟨(R u29 Z1474 29),(R Z6540 u104 104),(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u113 Z2554 113),Z3759,(R (R Z5366 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5515 u87 87),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1825,(R (R Z6863 u68 68) u108 108),Z1825,Z1825⟩,Z2965,(R Z4332 u86 86)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5638 u112 112),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z2152,(R Z7540 u104 104),Z2152,Z2152⟩,(R u109 (R u93 Z3150 93) 109),Z4619⟩,⟨⟨Z1317,(R Z5838 u112 112),Z1317,Z1317⟩,⟨(R u109 Z2361 109),(R (R Z7829 u64 64) u108 108),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3521,(R Z5249 u79 79)⟩,⟨⟨(R u29 Z1504 29),(R Z6600 u64 64),(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u113 Z2604 113),Z3849,(R (R Z5419 u86 86) u87 87)⟩⟩,⟨⟨⟨(R u39 Z315 39),(R (R Z5535 u87 87) u96 96),(R u39 Z315 39),(R u39 Z315 39)⟩,⟨(R (R (R Z1866 u68 68) u104 104) u108 108),(R (R Z7010 u70 70) u104 104),(R (R (R Z1866 u68 68) u104 104) u108 108),(R (R (R Z1866 u68 68) u104 104) u108 108)⟩,Z2991,Z4422⟩,⟨⟨Z953,(R Z5688 u112 112),Z953,Z953⟩,⟨Z2198,(R Z7580 u104 104),Z2198,Z2198⟩,Z3259,(R Z4702 u112 112)⟩,⟨⟨Z1369,(R (R Z6004 u68 68) u108 108),Z1369,Z1369⟩,(R (R Z2458 u16 16) u64 64),Z3596,(R (R Z5272 u79 79) u112 112)⟩,⟨⟨(R u29 Z1567 29),Z6676,(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u120 Z2665 120),Z3882,(R Z5441 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5470 u60 60) u86 86),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1733,(R Z6804 u68 68),Z1733,Z1733⟩,(R u120 Z2772 120),(R Z4219 u79 79)⟩,⟨⟨Z531,(R (R Z5567 u87 87) u112 112),Z531,Z531⟩,⟨Z1967,Z7318,Z1967,Z1967⟩,Z3033,(R Z4520 u96 96)⟩,⟨⟨(R Z1014 u24 24),(R Z5737 u96 96),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R (R Z2268 u12 12) u60 60),(R Z7704 u64 64),(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,Z3339,(R (R Z5213 u79 79) u86 86)⟩,⟨⟨Z1414,(R Z6420 u104 104),Z1414,Z1414⟩,Z2522,Z3710,(R (R Z5310 u60 60) u79 79)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5498 u86 86),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1812 u103 103),(R (R Z6840 u68 68) u104 104),(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R u120 (R u88 Z2884 88) 120),(R Z4252 u79 79)⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),(R Z5599 u96 96),(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u39 Z2035 39),Z7519,(R u39 Z2035 39),(R u39 Z2035 39)⟩,Z3093,(R Z4580 u60 60)⟩,⟨⟨(R u29 Z1255 29),Z5796,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2328 109),(R Z7748 u108 108),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3455,(R (R Z5233 u79 79) u87 87)⟩,⟨⟨(R u93 Z1485 93),Z6556,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u113 Z2558 113),Z3764,(R (R Z5377 u84 84) u112 112)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),(R Z5520 u87 87),(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨Z1829,(R (R Z6873 u64 64) u68 68),Z1829,Z1829⟩,Z2975,(R (R Z4358 u60 60) u86 86)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5653 u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z2170,(R (R Z7545 u64 64) u104 104),Z2170,Z2170⟩,(R Z3182 u64 64),(R Z4662 u60 60)⟩,⟨⟨Z1329,Z5852,Z1329,Z1329⟩,(R u45 Z2385 45),Z3536,(R Z5257 u79 79)⟩,⟨⟨(R u29 (R u14 Z1508 14) 29),(R Z6616 u104 104),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,(R u113 Z2614 113),Z3857,(R (R Z5424 u86 86) u87 87)⟩⟩,⟨⟨⟨(R u1 Z414 1),(R (R Z5540 u87 87) u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R (R Z1870 u68 68) u104 104) u108 108),(R Z7089 u71 71),(R (R (R Z1870 u68 68) u104 104) u108 108),(R (R (R Z1870 u68 68) u104 104) u108 108)⟩,Z2995,Z4434⟩,⟨⟨(R (R Z983 u84 84) u87 87),(R Z5701 u112 112),(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨Z2210,(R Z7587 u64 64),Z2210,Z2210⟩,Z3291,(R Z4723 u60 60)⟩,⟨⟨Z1381,(R Z6016 u68 68),Z1381,Z1381⟩,(R u49 Z2490 49),Z3616,(R Z5278 u79 79)⟩,⟨⟨(R (R (R Z1604 u79 79) u87 87) u96 96),(R Z6711 u64 64),(R (R (R Z1604 u79 79) u87 87) u96 96),(R (R (R Z1604 u79 79) u87 87) u96 96)⟩,(R u49 Z2682 49),Z3886,(R Z5447 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5475 u86 86),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1753,(R (R Z6811 u68 68) u108 108),Z1753,Z1753⟩,Z2787,(R Z4227 u79 79)⟩,⟨⟨(R u76 Z541 76),(R (R Z5574 u60 60) u87 87),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R (R Z1974 u70 70) u104 104),(R Z7493 u104 104),(R (R Z1974 u70 70) u104 104),(R (R Z1974 u70 70) u104 104)⟩,Z3038,(R (R Z4536 u96 96) u112 112)⟩,⟨⟨(R (R Z1091 u86 86) u87 87),(R (R (R Z5744 u60 60) u96 96) u112 112),(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨(R u45 (R Z2312 u13 13) 45),(R (R Z7717 u64 64) u108 108),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,Z3359,(R (R (R Z5219 u60 60) u79 79) u86 86)⟩,⟨⟨(R (R Z1437 u12 12) u60 60),Z6436,(R (R Z1437 u12 12) u60 60),(R (R Z1437 u12 12) u60 60)⟩,(R u49 Z2527 49),Z3727,(R (R (R Z5329 u84 84) u87 87) u96 96)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5506 u60 60) u86 86),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1817 u103 103),(R (R Z6848 u68 68) u104 104),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u113 Z2921 113),(R (R Z4270 u84 84) u96 96)⟩,⟨⟨(R (R Z745 u13 13) u16 16),(R Z5607 u96 96),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u109 Z2110 109),Z7525,(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R Z3101 u108 108),Z4588⟩,⟨⟨(R u93 Z1287 93),(R Z5802 u112 112),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z7770 u104 104),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,Z3462,(R Z5238 u79 79)⟩,⟨⟨(R u93 Z1490 93),(R Z6576 u108 108),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u49 Z2578 49),Z3773,(R Z5389 u84 84)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z5525 u87 87),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1833,(R Z6953 u70 70),Z1833,Z1833⟩,Z2983,(R (R Z4402 u87 87) u112 112)⟩,⟨⟨(R (R Z931 u84 84) u86 86),(R (R Z5660 u60 60) u96 96),(R (R Z931 u84 84) u86 86),(R (R Z931 u84 84) u86 86)⟩,⟨(R Z2183 u108 108),Z7552,(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3206,Z4671⟩,⟨⟨Z1353,(R Z5868 u112 112),Z1353,Z1353⟩,(R u45 Z2395 45),Z3559,(R (R Z5262 u79 79) u96 96)⟩,⟨⟨(R (R (R Z1552 u78 78) u86 86) u96 96),(R (R Z6628 u64 64) u104 104),(R (R (R Z1552 u78 78) u86 86) u96 96),(R (R (R Z1552 u78 78) u86 86) u96 96)⟩,Z2628,Z3873,(R (R Z5429 u86 86) u87 87)⟩⟩,⟨⟨⟨(R u14 Z466 14),(R Z5545 u87 87),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u109 Z1906 109),(R Z7122 u71 71),(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z3011,(R Z4451 u112 112)⟩,⟨⟨Z991,(R Z5715 u96 96),Z991,Z991⟩,⟨Z2232,(R (R Z7617 u64 64) u108 108),Z2232,Z2232⟩,(R (R Z3313 u96 96) u112 112),(R (R (R Z5194 u79 79) u84 84) u87 87)⟩,⟨⟨Z1393,(R (R Z6072 u70 70) u104 104),Z1393,Z1393⟩,(R u49 Z2498 49),Z3620,(R Z5283 u79 79)⟩,⟨⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z6734 u68 68) u71 71),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,(R u113 Z2714 113),Z3947,(R (R Z5454 u86 86) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5480 u86 86),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1761,(R (R Z6817 u64 64) u68 68),Z1761,Z1761⟩,(R u120 Z2818 120),(R (R Z4236 u79 79) u112 112)⟩,⟨⟨(R u76 Z548 76),(R (R Z5579 u87 87) u112 112),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u39 Z1984 39),Z7498,(R u39 Z1984 39),(R u39 Z1984 39)⟩,Z3049,(R Z4547 u96 96)⟩,⟨⟨(R Z1116 u24 24),(R (R Z5751 u60 60) u96 96),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u109 Z2316 109),(R Z7729 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3422,(R (R Z5223 u79 79) u87 87)⟩,⟨⟨(R u76 Z1455 76),Z6510,(R u76 Z1455 76),(R u76 Z1455 76)⟩,(R u113 Z2550 113),Z3739,(R Z5343 u84 84)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5510 u87 87) u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1821,(R (R (R Z6856 u68 68) u104 104) u108 108),Z1821,Z1821⟩,Z2946,(R (R Z4302 u60 60) u84 84)⟩,⟨⟨Z830,(R Z5620 u112 112),Z830,Z830⟩,⟨Z2136,Z7533,Z2136,Z2136⟩,(R u45 (R u29 Z3115 29) 45),(R Z4604 u112 112)⟩,⟨⟨Z1307,(R (R Z5808 u60 60) u112 112),Z1307,Z1307⟩,⟨(R u45 Z2337 45),(R (R Z7797 u104 104) u108 108),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3467,(R (R Z5244 u60 60) u79 79)⟩,⟨⟨Z1500,Z6592,Z1500,Z1500⟩,(R u49 Z2589 49),Z3800,(R (R (R Z5409 u60 60) u84 84) u112 112)⟩⟩,⟨⟨⟨(R u14 Z264 14),(R Z5530 u87 87),(R u14 Z264 14),(R u14 Z264 14)⟩,⟨Z1837,(R (R Z6991 u64 64) u70 70),Z1837,Z1837⟩,Z2987,(R (R Z4412 u60 60) u87 87)⟩,⟨⟨Z936,(R Z5669 u60 60),Z936,Z936⟩,⟨(R Z2188 u108 108),(R Z7560 u64 64),(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R Z3234 u64 64),Z4687⟩,⟨⟨Z1357,(R Z5980 u68 68),Z1357,Z1357⟩,(R u109 Z2420 109),Z3586,(R (R Z5267 u79 79) u96 96)⟩,⟨⟨(R u29 Z1557 29),Z6656,(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R (R Z2653 u56 56) u60 60),Z3878,(R Z5434 u86 86)⟩⟩,⟨⟨⟨(R u76 Z489 76),(R Z5550 u87 87),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1927,(R Z7207 u104 104),Z1927,Z1927⟩,(R Z3021 u60 60),Z4466⟩,⟨⟨Z998,(R (R Z5720 u96 96) u112 112),Z998,Z998⟩,⟨(R Z2239 u108 108),(R Z7626 u64 64),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3320,(R (R Z5201 u79 79) u84 84)⟩,⟨⟨Z1401,(R (R Z6168 u64 64) u71 71),Z1401,Z1401⟩,(R u113 Z2507 113),Z3642,(R Z5296 u79 79)⟩,⟨⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z6747 u64 64) u68 68) u71 71),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2742,(R (R Z4199 u79 79) u87 87),(R (R (R Z5459 u86 86) u96 96) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5466 u86 86),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6799 u68 68) u108 108),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u120 Z2763 120),(R (R Z4210 u79 79) u96 96)⟩,⟨⟨Z512,(R Z5557 u87 87),Z512,Z512⟩,⟨Z1947,(R Z7312 u104 104),Z1947,Z1947⟩,Z3030,Z4507⟩,⟨⟨Z1009,(R (R Z5733 u96 96) u112 112),Z1009,Z1009⟩,⟨Z2253,Z7694,Z2253,Z2253⟩,Z3333,(R (R Z5210 u79 79) u86 86)⟩,⟨⟨Z1411,Z6408,Z1411,Z1411⟩,(R u113 Z2515 113),Z3691,(R (R (R Z5304 u60 60) u79 79) u112 112)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5494 u86 86) u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1789,(R Z6834 u68 68),Z1789,Z1789⟩,(R u120 Z2877 120),(R Z4247 u79 79)⟩,⟨⟨(R (R u76 (R Z615 u68 68) 76) u108 108),Z5589,(R (R u76 (R Z615 u68 68) 76) u108 108),(R (R u76 (R Z615 u68 68) 76) u108 108)⟩,⟨(R u39 Z2003 39),Z7516,(R u39 Z2003 39),(R u39 Z2003 39)⟩,Z3085,Z4568⟩,⟨⟨(R Z1169 u24 24),(R Z5774 u112 112),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u109 Z2322 109),(R (R Z7741 u104 104) u108 108),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3451,(R (R Z5229 u79 79) u87 87)⟩,⟨⟨(R u29 Z1476 29),(R Z6544 u108 108),(R u29 Z1476 29),(R u29 Z1476 29)⟩,(R u113 Z2555 113),Z3761,(R (R (R Z5368 u84 84) u96 96) u112 112)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5516 u87 87) u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1826,(R (R (R Z6868 u64 64) u68 68) u108 108),Z1826,Z1826⟩,(R Z2967 u60 60),(R Z4341 u86 86)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5644 u60 60) u112 112),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z2156,(R Z7541 u104 104),Z2156,Z2156⟩,(R u109 (R u93 Z3151 93) 109),Z4652⟩,⟨⟨Z1323,(R (R Z5844 u60 60) u112 112),Z1323,Z1323⟩,(R u109 Z2363 109),Z3527,(R Z5252 u79 79)⟩,⟨⟨(R u29 Z1505 29),(R (R Z6604 u104 104) u108 108),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2605 113),Z3852,(R (R (R Z5420 u86 86) u87 87) u96 96)⟩⟩,⟨⟨⟨Z317,(R (R Z5536 u87 87) u96 96),Z317,Z317⟩,⟨(R (R Z1867 u68 68) u104 104),(R (R Z7017 u70 70) u108 108),(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,Z2992,(R Z4426 u96 96)⟩,⟨⟨Z954,Z5691,Z954,Z954⟩,⟨Z2199,Z7582,Z2199,Z2199⟩,Z3260,(R Z4703 u112 112)⟩,⟨⟨Z1370,(R Z6006 u68 68),Z1370,Z1370⟩,(R (R Z2459 u16 16) u64 64),Z3613,(R (R Z5274 u60 60) u79 79)⟩,⟨⟨(R u29 Z1568 29),(R Z6698 u64 64),(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u120 Z2666 120),Z3883,(R Z5442 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5471 u86 86),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1735,(R (R Z6805 u64 64) u68 68),Z1735,Z1735⟩,(R u120 Z2774 120),(R Z4220 u79 79)⟩,⟨⟨(R Z533 u12 12),(R (R Z5569 u60 60) u87 87),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R Z1971 u104 104),(R Z7319 u64 64),(R Z1971 u104 104),(R Z1971 u104 104)⟩,Z3034,(R Z4527 u96 96)⟩,⟨⟨(R Z1015 u24 24),(R (R Z5738 u96 96) u112 112),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R u45 Z2297 45),(R Z7709 u104 104),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3351,(R (R Z5215 u79 79) u86 86)⟩,⟨⟨Z1415,(R Z6424 u108 108),Z1415,Z1415⟩,(R u49 Z2523 49),Z3716,(R (R Z5311 u60 60) u79 79)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z5500 u60 60) u86 86) u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1813 u103 103),(R (R Z6841 u68 68) u108 108),(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u120 (R Z2887 u104 104) 120),(R (R Z4254 u84 84) u86 86)⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R Z5603 u96 96) u112 112),(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨Z2041,(R Z7521 u64 64),Z2041,Z2041⟩,Z3096,Z4583⟩,⟨⟨Z1278,(R Z5797 u112 112),Z1278,Z1278⟩,⟨(R u45 Z2330 45),(R Z7749 u108 108),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3456,(R (R Z5234 u79 79) u87 87)⟩,⟨⟨(R u93 Z1486 93),(R Z6567 u64 64),(R u93 Z1486 93),(R u93 Z1486 93)⟩,Z2575,Z3765,(R Z5384 u84 84)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z5521 u87 87) u96 96),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1830,(R Z6874 u68 68),Z1830,Z1830⟩,Z2976,(R Z4367 u86 86)⟩,⟨⟨Z883,(R Z5654 u96 96),Z883,Z883⟩,⟨Z2171,(R Z7546 u108 108),Z2171,Z2171⟩,Z3183,(R Z4663 u60 60)⟩,⟨⟨Z1330,(R Z5860 u60 60),Z1330,Z1330⟩,(R u45 Z2386 45),Z3540,(R (R Z5258 u79 79) u96 96)⟩,⟨⟨(R u29 Z1509 29),(R Z6624 u104 104),(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u113 Z2615 113),Z3861,(R (R Z5425 u86 86) u87 87)⟩⟩,⟨⟨⟨Z455,(R (R Z5541 u87 87) u96 96),Z455,Z455⟩,⟨Z1871,(R Z7090 u71 71),Z1871,Z1871⟩,Z2997,Z4442⟩,⟨⟨(R (R Z984 u84 84) u87 87),(R Z5710 u96 96),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨Z2211,(R Z7607 u104 104),Z2211,Z2211⟩,(R u120 Z3292 120),(R Z4724 u60 60)⟩,⟨⟨Z1382,(R Z6020 u68 68),Z1382,Z1382⟩,(R u49 Z2492 49),Z3617,(R Z5279 u79 79)⟩,⟨⟨(R (R Z1627 u16 16) u24 24),(R (R Z6717 u68 68) u70 70),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,(R u49 Z2688 49),(R Z3911 u84 84),(R (R Z5449 u86 86) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5476 u86 86) u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1755,(R Z6812 u68 68),Z1755,Z1755⟩,Z2802,(R Z4231 u79 79)⟩,⟨⟨(R u76 Z542 76),(R Z5575 u87 87),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R (R Z1976 u70 70) u104 104),(R Z7494 u108 108),(R (R Z1976 u70 70) u104 104),(R (R Z1976 u70 70) u104 104)⟩,Z3042,(R (R Z4542 u60 60) u96 96)⟩,⟨⟨Z1101,(R (R Z5745 u96 96) u112 112),Z1101,Z1101⟩,⟨(R u109 Z2313 109),Z7720,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3372,(R (R Z5220 u79 79) u86 86)⟩,⟨⟨(R u76 Z1442 76),Z6440,(R u76 Z1442 76),(R u76 Z1442 76)⟩,(R u49 Z2528 49),Z3730,(R (R Z5333 u84 84) u87 87)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5507 u60 60) u86 86),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1818,(R (R Z6849 u68 68) u108 108),Z1818,Z1818⟩,(R u113 Z2927 113),(R Z4278 u84 84)⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z5608,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u109 Z2115 109),(R Z7530 u64 64),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R Z3102 u108 108),Z4596⟩,⟨⟨(R u93 Z1292 93),(R Z5804 u60 60),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 Z2334 45),(R (R Z7775 u64 64) u104 104),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3463,(R Z5240 u79 79)⟩,⟨⟨(R u93 Z1491 93),Z6580,(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u49 Z2579 49),Z3793,(R (R Z5398 u84 84) u112 112)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z5526 u87 87),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1834,(R Z6960 u70 70),Z1834,Z1834⟩,Z2984,(R (R Z4403 u87 87) u112 112)⟩,⟨⟨(R (R Z932 u84 84) u86 86),(R Z5661 u96 96),(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,⟨(R Z2184 u108 108),Z7555,(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3207,(R Z4675 u112 112)⟩,⟨⟨Z1354,(R (R Z5956 u68 68) u70 70),Z1354,Z1354⟩,(R u45 (R u39 Z2396 39) 45),Z3564,(R (R (R Z5263 u79 79) u96 96) u112 112)⟩,⟨⟨(R u29 Z1554 29),(R Z6632 u108 108),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R (R Z2649 u56 56) u60 60),Z3874,(R (R Z5430 u86 86) u87 87)⟩⟩,⟨⟨⟨(R u14 Z476 14),(R (R Z5546 u87 87) u112 112),(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u109 Z1917 109),(R (R Z7127 u64 64) u71 71),(R u109 Z1917 109),(R u109 Z1917 109)⟩,Z3016,(R Z4458 u60 60)⟩,⟨⟨Z992,(R Z5716 u96 96),Z992,Z992⟩,⟨Z2235,Z7618,Z2235,Z2235⟩,Z3317,(R (R Z5195 u79 79) u84 84)⟩,⟨⟨Z1394,(R Z6084 u70 70),Z1394,Z1394⟩,(R u49 Z2502 49),Z3632,(R Z5284 u79 79)⟩,⟨⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R Z6737 u68 68) u71 71),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,(R u113 Z2719 113),Z3951,(R (R Z5455 u86 86) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5489 u86 86) u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1762,(R Z6829 u68 68),Z1762,Z1762⟩,(R (R Z2839 u87 87) u103 103),(R (R Z4242 u60 60) u79 79)⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R (R Z5580 u87 87) u112 112),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u39 Z1987 39),Z7499,(R u39 Z1987 39),(R u39 Z1987 39)⟩,Z3079,(R Z4550 u96 96)⟩,⟨⟨(R Z1117 u24 24),(R Z5752 u96 96),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u109 Z2317 109),(R Z7731 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3424,(R (R (R Z5224 u79 79) u87 87) u96 96)⟩,⟨⟨(R (R Z1461 u84 84) u96 96),(R Z6530 u64 64),(R (R Z1461 u84 84) u96 96),(R (R Z1461 u84 84) u96 96)⟩,(R u113 Z2551 113),Z3741,(R (R Z5347 u84 84) u112 112)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5511 u87 87),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1822,(R (R Z6857 u68 68) u104 104),Z1822,Z1822⟩,Z2952,(R Z4311 u84 84)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5622 u60 60),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z2139,Z7537,Z2139,Z2139⟩,(R u45 (R u29 Z3121 29) 45),(R Z4611 u60 60)⟩,⟨⟨Z1309,(R Z5809 u112 112),Z1309,Z1309⟩,⟨(R u45 (R u14 Z2338 14) 45),(R (R Z7798 u104 104) u108 108),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,Z3498,(R Z5246 u79 79)⟩,⟨⟨(R u29 Z1501 29),Z6595,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u49 Z2590 49),Z3823,(R (R Z5410 u84 84) u112 112)⟩⟩,⟨⟨⟨(R u14 Z267 14),(R Z5531 u87 87),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1838,(R (R Z6994 u70 70) u108 108),Z1838,Z1838⟩,Z2988,(R Z4414 u87 87)⟩,⟨⟨Z941,(R Z5675 u112 112),Z941,Z941⟩,⟨Z2189,Z7561,Z2189,Z2189⟩,(R Z3235 u64 64),Z4691⟩,⟨⟨Z1359,(R Z5986 u68 68),Z1359,Z1359⟩,(R (R (R Z2433 u79 79) u103 103) u112 112),Z3589,(R Z5268 u79 79)⟩,⟨⟨(R u29 Z1564 29),Z6660,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R (R Z2654 u56 56) u60 60),Z3879,(R Z5436 u86 86)⟩⟩,⟨⟨⟨(R u76 Z499 76),(R Z5552 u87 87),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1936,Z7216,Z1936,Z1936⟩,(R Z3023 u60 60),Z4467⟩,⟨⟨Z999,(R (R Z5722 u60 60) u96 96),Z999,Z999⟩,⟨(R Z2240 u108 108),(R Z7629 u64 64),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3321,(R (R Z5202 u79 79) u84 84)⟩,⟨⟨Z1407,Z6350,Z1407,Z1407⟩,(R u113 Z2508 113),Z3651,(R Z5297 u79 79)⟩,⟨⟨(R u49 (R u1 Z1678 1) 49),(R Z6765 u68 68),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2743,(R Z4202 u79 79),(R (R (R Z5461 u60 60) u86 86) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z5467 u86 86),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6800 u68 68),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2768,(R (R Z4211 u79 79) u96 96)⟩,⟨⟨Z524,(R Z5558 u87 87),Z524,Z524⟩,⟨Z1950,(R Z7313 u108 108),Z1950,Z1950⟩,Z3031,(R Z4516 u96 96)⟩,⟨⟨(R Z1010 u24 24),(R (R Z5735 u60 60) u96 96),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R (R Z2265 u12 12) u60 60),(R Z7696 u64 64),(R (R Z2265 u12 12) u60 60),(R (R Z2265 u12 12) u60 60)⟩,Z3335,(R (R (R Z5211 u79 79) u86 86) u96 96)⟩,⟨⟨Z1412,Z6412,Z1412,Z1412⟩,(R u113 Z2519 113),Z3696,(R (R Z5305 u79 79) u112 112)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5496 u60 60) u86 86),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1799,(R (R Z6838 u64 64) u68 68),Z1799,Z1799⟩,(R u120 (R u88 Z2879 88) 120),(R Z4250 u79 79)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5593 u112 112),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u39 Z2031 39),Z7517,(R u39 Z2031 39),(R u39 Z2031 39)⟩,Z3087,(R Z4572 u112 112)⟩,⟨⟨(R Z1170 u24 24),(R (R Z5780 u60 60) u112 112),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u109 Z2323 109),(R Z7742 u104 104),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3452,(R (R (R Z5230 u79 79) u87 87) u112 112)⟩,⟨⟨(R u29 (R Z1483 u13 13) 29),Z6548,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,(R u113 Z2556 113),Z3762,(R Z5373 u84 84)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5518 u60 60) u87 87),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1827,(R Z6869 u68 68),Z1827,Z1827⟩,(R Z2968 u60 60),(R (R Z4351 u86 86) u112 112)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5645 u112 112),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z2157,(R Z7543 u104 104),Z2157,Z2157⟩,Z3158,(R Z4654 u112 112)⟩,⟨⟨Z1327,(R Z5845 u112 112),Z1327,Z1327⟩,(R u45 Z2383 45),Z3528,(R (R Z5253 u79 79) u112 112)⟩,⟨⟨(R u29 (R u14 Z1506 14) 29),(R Z6608 u104 104),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,(R u113 Z2612 113),Z3854,(R (R Z5421 u86 86) u87 87)⟩⟩,⟨⟨⟨(R u39 Z320 39),(R (R (R Z5537 u87 87) u96 96) u112 112),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R (R Z1868 u68 68) u108 108),(R Z7084 u71 71),(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,Z2993,(R Z4427 u96 96)⟩,⟨⟨Z960,(R (R Z5699 u60 60) u112 112),Z960,Z960⟩,⟨Z2205,Z7583,Z2205,Z2205⟩,Z3261,(R Z4707 u112 112)⟩,⟨⟨Z1376,(R Z6008 u68 68),Z1376,Z1376⟩,(R (R Z2460 u16 16) u64 64),Z3614,(R Z5275 u79 79)⟩,⟨⟨(R u29 Z1569 29),(R Z6700 u64 64),(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R u120 Z2671 120),Z3884,(R (R Z5443 u86 86) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5472 u86 86),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1736,(R Z6807 u68 68),Z1736,Z1736⟩,Z2777,(R Z4225 u79 79)⟩,⟨⟨(R Z534 u12 12),(R Z5570 u87 87),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R (R Z1972 u70 70) u104 104),(R Z7352 u64 64),(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,Z3035,(R Z4531 u96 96)⟩,⟨⟨(R u29 Z1044 29),(R (R Z5740 u60 60) u96 96),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u45 Z2299 45),(R (R Z7711 u64 64) u104 104),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3352,(R (R Z5216 u79 79) u86 86)⟩,⟨⟨Z1418,Z6426,Z1418,Z1418⟩,(R u49 Z2524 49),Z3719,(R Z5312 u79 79)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5501 u86 86) u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1814 u103 103),(R Z6842 u68 68),(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u49 Z2895 49),(R (R Z4258 u84 84) u87 87)⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R Z5605 u60 60) u96 96),(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R (R Z2056 u8 8) u56 56),Z7522,(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,(R Z3099 u108 108),Z4584⟩,⟨⟨(R u93 Z1281 93),Z5800,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z2331 45),(R Z7758 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3458,(R (R Z5236 u79 79) u96 96)⟩,⟨⟨(R u93 Z1487 93),(R Z6568 u64 64),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u49 Z2576 49),Z3767,(R (R Z5385 u84 84) u112 112)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u12 12),(R Z5522 u87 87),(R (R Z166 u8 8) u12 12),(R (R Z166 u8 8) u12 12)⟩,⟨Z1831,(R (R Z6880 u64 64) u68 68),Z1831,Z1831⟩,Z2978,(R Z4369 u87 87)⟩,⟨⟨Z894,(R Z5656 u96 96),Z894,Z894⟩,⟨Z2179,(R Z7550 u108 108),Z2179,Z2179⟩,Z3195,Z4666⟩,⟨⟨Z1348,(R (R Z5866 u60 60) u112 112),Z1348,Z1348⟩,(R u45 (R u39 Z2393 39) 45),Z3542,(R (R Z5259 u79 79) u96 96)⟩,⟨⟨(R u29 (R u14 Z1510 14) 29),(R (R Z6626 u64 64) u104 104),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,(R u113 Z2616 113),Z3866,(R (R (R Z5426 u86 86) u87 87) u112 112)⟩⟩,⟨⟨⟨Z459,(R Z5542 u87 87),Z459,Z459⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z7092 u71 71),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,Z2998,Z4446⟩,⟨⟨(R (R Z985 u84 84) u87 87),(R (R Z5712 u96 96) u112 112),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z2212,(R (R Z7611 u64 64) u104 104),Z2212,Z2212⟩,(R u120 Z3295 120),(R Z4727 u60 60)⟩,⟨⟨Z1383,(R (R Z6027 u64 64) u68 68),Z1383,Z1383⟩,(R u49 Z2493 49),Z3618,(R (R Z5280 u79 79) u112 112)⟩,⟨⟨(R (R Z1628 u24 24) u64 64),(R (R Z6720 u68 68) u70 70),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,(R u113 Z2708 113),Z3923,(R (R Z5451 u60 60) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5478 u60 60) u86 86),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1756,(R Z6813 u68 68),Z1756,Z1756⟩,(R u39 Z2807 39),(R (R Z4234 u79 79) u112 112)⟩,⟨⟨(R u76 Z546 76),(R Z5576 u87 87),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u39 Z1980 39),Z7495,(R u39 Z1980 39),(R u39 Z1980 39)⟩,Z3043,(R (R Z4543 u60 60) u96 96)⟩,⟨⟨Z1105,(R (R Z5746 u96 96) u112 112),Z1105,Z1105⟩,⟨(R u109 Z2314 109),(R Z7722 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3413,(R (R Z5221 u79 79) u86 86)⟩,⟨⟨Z1443,(R Z6448 u64 64),Z1443,Z1443⟩,(R u49 Z2529 49),Z3733,(R (R (R Z5335 u84 84) u87 87) u112 112)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5508 u86 86),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1819,(R Z6850 u68 68),Z1819,Z1819⟩,(R u113 Z2933 113),(R Z4286 u84 84)⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R Z5612 u112 112),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u109 Z2116 109),(R Z7531 u104 104),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R Z3103 u108 108),Z4597⟩,⟨⟨(R u93 Z1293 93),Z5805,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 Z2335 45),(R Z7776 u108 108),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3464,(R Z5241 u79 79)⟩,⟨⟨(R u93 Z1493 93),Z6584,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u49 Z2586 49),Z3794,(R (R Z5403 u84 84) u112 112)⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u71 71),(R (R Z5527 u87 87) u112 112),(R (R Z244 u70 70) u71 71),(R (R Z244 u70 70) u71 71)⟩,⟨Z1835,(R (R Z6963 u70 70) u104 104),Z1835,Z1835⟩,Z2985,(R (R Z4409 u60 60) u87 87)⟩,⟨⟨(R Z933 u84 84),(R Z5662 u96 96),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R Z2185 u108 108),(R Z7556 u64 64),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3208,(R Z4683 u60 60)⟩,⟨⟨Z1355,(R Z5974 u68 68),Z1355,Z1355⟩,(R u45 (R u39 Z2397 39) 45),Z3566,(R (R (R Z5265 u60 60) u79 79) u96 96)⟩,⟨⟨(R u29 Z1555 29),(R Z6643 u108 108),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R Z2651 u56 56),Z3875,(R (R Z5432 u86 86) u96 96)⟩⟩,⟨⟨⟨(R u14 Z478 14),(R (R Z5548 u60 60) u87 87),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R Z1920 u103 103),(R (R (R Z7157 u64 64) u71 71) u108 108),(R Z1920 u103 103),(R Z1920 u103 103)⟩,Z3018,Z4462⟩,⟨⟨Z993,(R Z5718 u96 96),Z993,Z993⟩,⟨(R Z2236 u108 108),Z7620,(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3318,(R (R (R Z5197 u79 79) u84 84) u96 96)⟩,⟨⟨Z1395,(R Z6148 u71 71),Z1395,Z1395⟩,(R u49 Z2505 49),Z3633,(R (R Z5293 u79 79) u112 112)⟩,⟨⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z6742 u68 68) u71 71),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,Z2731,(R (R Z4190 u79 79) u84 84),(R (R Z5457 u86 86) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5491 u60 60) u86 86),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1763,(R Z6830 u68 68),Z1763,Z1763⟩,(R u120 (R u88 Z2870 88) 120),(R (R Z4243 u60 60) u79 79)⟩,⟨⟨(R u76 Z594 76),(R (R Z5584 u60 60) u87 87),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u39 Z1993 39),(R Z7500 u64 64),(R u39 Z1993 39),(R u39 Z1993 39)⟩,Z3080,(R Z4551 u96 96)⟩,⟨⟨(R Z1119 u24 24),Z5754,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u109 Z2318 109),(R Z7733 u104 104),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3427,(R (R Z5225 u79 79) u87 87)⟩,⟨⟨(R u29 Z1468 29),(R Z6532 u64 64),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u113 Z2552 113),Z3756,(R Z5354 u84 84)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z5512 u87 87),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1823,(R (R Z6858 u68 68) u104 104),Z1823,Z1823⟩,Z2953,(R (R Z4325 u86 86) u96 96)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5623,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z2140,(R Z7538 u64 64),Z2140,Z2140⟩,(R u109 (R u93 Z3141 93) 109),(R Z4612 u60 60)⟩,⟨⟨Z1315,(R Z5810 u112 112),Z1315,Z1315⟩,⟨(R u45 (R u14 Z2339 14) 45),(R (R (R Z7802 u64 64) u104 104) u108 108),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,Z3505,(R (R Z5247 u79 79) u96 96)⟩,⟨⟨(R u29 Z1502 29),Z6596,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u113 Z2602 113),Z3830,(R (R Z5411 u84 84) u112 112)⟩⟩,⟨⟨⟨(R Z270 u8 8),(R (R Z5532 u87 87) u96 96),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1847,(R (R Z7008 u64 64) u70 70),Z1847,Z1847⟩,Z2989,(R Z4415 u87 87)⟩,⟨⟨Z942,(R Z5677 u60 60),Z942,Z942⟩,⟨Z2193,(R Z7563 u64 64),Z2193,Z2193⟩,Z3243,(R (R Z4698 u60 60) u112 112)⟩,⟨⟨Z1360,(R Z5992 u68 68),Z1360,Z1360⟩,(R Z2456 u64 64),Z3591,(R Z5270 u79 79)⟩,⟨⟨(R u29 Z1565 29),(R Z6671 u64 64),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u120 Z2659 120),Z3880,(R (R Z5438 u86 86) u112 112)⟩⟩,⟨⟨⟨(R u76 Z500 76),(R Z5553 u87 87),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1937,(R Z7241 u108 108),Z1937,Z1937⟩,Z3026,Z4486⟩,⟨⟨Z1003,(R Z5723 u96 96),Z1003,Z1003⟩,⟨Z2243,Z7688,Z2243,Z2243⟩,Z3323,(R (R (R Z5203 u79 79) u84 84) u112 112)⟩,⟨⟨Z1408,Z6360,Z1408,Z1408⟩,(R u113 Z2510 113),Z3675,(R (R Z5300 u60 60) u79 79)⟩,⟨⟨(R u49 (R u1 Z1679 1) 49),(R Z6793 u68 68),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2752,(R Z4203 u79 79),(R (R Z5462 u86 86) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16986 ok16986)
