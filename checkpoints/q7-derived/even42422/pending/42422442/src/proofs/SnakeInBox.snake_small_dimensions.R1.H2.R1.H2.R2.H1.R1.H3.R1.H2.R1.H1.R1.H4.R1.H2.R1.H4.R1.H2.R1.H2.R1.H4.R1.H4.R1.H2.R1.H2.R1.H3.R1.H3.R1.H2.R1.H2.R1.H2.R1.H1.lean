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
private def s17690 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 1135023665269669972) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1482805) (lf 1135043453861691470) (lf 1482805) (lf 1482805)) (lf 119311441649815) (lf 16510599358)) (node (node (lf 43433863667727) (lf 112161729380396) (lf 43433863667727) (lf 43433863667727)) (node (lf 136351858475188) (lf 8560081958509419560968) (lf 136351858475188) (lf 136351858475188)) (lf 15101305037) (lf 3440973)) (node (node (lf 10537312397) (lf 14227767374) (lf 10537312397) (lf 10537312397)) (node (lf 12953559225) (lf 7305703369191469744150) (lf 12953559225) (lf 12953559225)) (lf 136905372803301) (lf 16644333688)) (node (node (lf 59926672416805) (lf 1116991671687872552) (lf 59926672416805) (lf 59926672416805)) (node (lf 15906611405) (lf 8707908156658962727000) (lf 15906611405) (lf 15906611405)) (lf 68727597867093) (lf 819754099167117364))) (node (node (node (lf 11074117765) (lf 1135043453861691459) (lf 11074117765) (lf 11074117765)) (node (lf 9002857885867424759956) (lf 747682760361295894) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 53332287332425) (lf 3547567)) (node (node (lf 46732801187861) (lf 123156980039726) (lf 46732801187861) (lf 46732801187861)) (node (lf 1564851) (lf 6789068428839538032652) (lf 1564851) (lf 1564851)) (lf 1843423) (lf 3473755)) (node (node (lf 123158188507292) (lf 136354475212896) (lf 123158188507292) (lf 123158188507292)) (node (lf 56630687948871) (lf 8560036937906308562980) (lf 56630687948871) (lf 56630687948871)) (lf 68726792233005) (lf 85767142006812)) (node (node (lf 8707709976289488486540) (lf 7379517380278345973806) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 62127843434573) (lf 9298276040563618513108) (lf 1080963977066709046))) (node (node (node (lf 7305658333200028598407) (lf 95668115193886) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 135801968418983) (lf 1098979474550980664) (lf 135801968418983) (lf 135801968418983)) (lf 1008925627905638600) (lf 3440927)) (node (node (lf 47832447049751) (lf 109963377180726) (lf 47832447049751) (lf 47832447049751)) (node (lf 8389107741) (lf 6494001589552452780046) (lf 8389107741) (lf 8389107741)) (lf 1925349) (lf 3416479)) (node (node (lf 127005875364007) (lf 1134993975837786142) (lf 127005875364007) (lf 127005875364007)) (node (lf 48933703852041) (lf 9076590809066900946982) (lf 48933703852041) (lf 48933703852041)) (lf 9298240007368016167084) (lf 900806791725080606)) (node (node (lf 792729753094504590) (lf 7822320306140008218676) (lf 792729753094504590) (lf 792729753094504590)) (lf 5839167571) (lf 16577880247) (lf 1008911876090257472))) (node (node (node (lf 11476787339) (lf 12214255656) (lf 11476787339) (lf 11476787339)) (node (lf 66524816023607) (lf 7969669054559328321544) (lf 66524816023607) (lf 66524816023607)) (lf 1827019) (lf 3473719)) (node (node (lf 1261038683465875464) (lf 136352327729216) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 4228309023) (lf 7969786154746709934100) (lf 4228309023) (lf 4228309023)) (lf 15906676901) (lf 12885450816)) (node (node (lf 26940786647049) (lf 9150449838557864919070) (lf 26940786647049) (lf 26940786647049)) (node (lf 128656552321162) (lf 8560181064089500958776) (lf 128656552321162) (lf 128656552321162)) (lf 7584161873) (lf 123156241842216)) (node (node (lf 132503030849709) (lf 9298276005921082507318) (lf 132503030849709) (lf 132503030849709)) (lf 14564368533) (lf 136904835801273) (lf 1080976068271767619)))) (node (node (node (node (lf 1335429) (lf 1135024764781297750) (lf 1335429) (lf 1335429)) (node (lf 93091568025198314593337380) (lf 747682759421771784) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 9076798002144061571222) (lf 8389533793)) (node (node (lf 95668115988614) (lf 123156845821996) (lf 95668115988614) (lf 95668115988614)) (node (lf 499755) (lf 8560117987306438590472) (lf 499755) (lf 499755)) (lf 14832803997) (lf 3539279)) (node (node (lf 10551816850382935736334) (lf 16643981390) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 581699) (lf 7305739397988488773654) (lf 581699) (lf 581699)) (lf 1117020816129425608) (lf 734173611149213724)) (node (node (lf 90673421238059478307651620) (lf 1080969471201902632) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 61028331806791) (lf 139104933028083) (lf 954862087988478004))) (node (node (node (lf 1351813) (lf 100066027552796) (lf 1351813) (lf 1351813)) (node (lf 31339772796967) (lf 972859988789911574) (lf 31339772796967) (lf 31339772796967)) (lf 8120901717) (lf 3244301)) (node (node (lf 99516339626117) (lf 100067638165556) (lf 99516339626117) (lf 99516339626117)) (node (lf 1400987) (lf 7305649320498383061004) (lf 1400987) (lf 1400987)) (lf 1843297) (lf 3408225)) (node (node (lf 1351843) (lf 138555109113976) (lf 1351843) (lf 1351843)) (node (lf 117661167575174) (lf 7969786163542802956324) (lf 117661167575174) (lf 117661167575174)) (lf 139104127639757) (lf 1008892084880957468)) (node (node (lf 26941189349415) (lf 7822284274044454305838) (lf 26941189349415) (lf 26941189349415)) (lf 62127843418185) (lf 9298262528114529304756) (lf 1135007169977540662))) (node (node (node (lf 4899282953) (lf 109961766567966) (lf 4899282953) (lf 4899282953)) (node (lf 9076653869361651925158) (lf 1044943973456347206) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 778333) (lf 3326247)) (node (node (lf 963870385950048390) (lf 117659958689846) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 16980123837) (lf 828740404144177166) (lf 16980123837) (lf 16980123837)) (lf 1990887) (lf 10469531676)) (node (node (lf 1035927981061849222) (lf 783713201815928862) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15638012103) (lf 8560118009296671146032) (lf 15638012103) (lf 15638012103)) (lf 61029808201775) (lf 954849988058832926)) (node (node (lf 1450033) (lf 864791189248278582) (lf 1450033) (lf 1450033)) (lf 1089988771796639890) (lf 9150697582724241866934) (lf 1116998268757762112))) (node (node (node (lf 9887797112474035109892) (lf 639016) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 4362543157) (lf 6789140484234552836104) (lf 4362543157) (lf 4362543157)) (lf 1810525) (lf 3391803)) (node (node (lf 1261056277933621256) (lf 116561655005256) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 12953575583) (lf 9076626827968315326484) (lf 12953575583) (lf 12953575583)) (lf 7986864231) (lf 13690830915)) (node (node (lf 57727112224777) (lf 9150503881753393463326) (lf 57727112224777) (lf 57727112224777)) (node (lf 12249124497688531386380) (lf 936849884945449016) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 132506990739664) (lf 1008900880973979692)) (node (node (lf 131953275027628) (lf 9298077853035035983936) (lf 131953275027628) (lf 131953275027628)) (lf 16443416725) (lf 2072701) (lf 117658683621454)))) (node (node (node (node (lf 1204363) (lf 1117015860944044099) (lf 1204363) (lf 1204363)) (node (lf 134702322573461) (lf 1044920334828765192) (lf 134702322573461) (lf 134702322573461)) (lf 53332287348821) (lf 8121098305)) (node (node (lf 14161191059) (lf 98967723868206) (lf 14161191059) (lf 14161191059)) (node (lf 1007679) (lf 7969885227341442498568) (lf 1007679) (lf 1007679)) (lf 1826911) (lf 3539285)) (node (node (lf 86441664369572064459407374) (lf 131955623329876) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 15369609417) (lf 9002839852772854530070) (lf 15369609417) (lf 15369609417)) (lf 15906726059) (lf 783712101566103580)) (node (node (lf 97318390292645) (lf 116553870327848) (lf 97318390292645) (lf 97318390292645)) (lf 61028197523471) (lf 139104933028069) (lf 1135006073083625524))) (node (node (node (lf 9597689991) (lf 116558702215196) (lf 9597689991) (lf 9597689991)) (node (lf 65424633159703) (lf 1107970730551590934) (lf 65424633159703) (lf 65424633159703)) (lf 123709622509781) (lf 3424537)) (node (node (lf 954848892909928580) (lf 12080234548) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4362575917) (lf 8560117989505461846028) (lf 4362575917) (lf 4362575917)) (lf 12986944728738600517712) (lf 3309923)) (node (node (lf 29140078370853) (lf 954848888546983964) (lf 29140078370853) (lf 29140078370853)) (node (lf 1646665) (lf 8707691955289546227748) (lf 1646665) (lf 1646665)) (lf 132507057823949) (lf 89620801191966)) (node (node (lf 25841409253391) (lf 9150503890549486485550) (lf 25841409253391) (lf 25841409253391)) (lf 132505178579145) (lf 16712130803) (lf 918839882200670272))) (node (node (node (lf 109960357789828) (lf 117658348077086) (lf 109960357789828) (lf 109960357789828)) (node (lf 9076653868811560468630) (lf 6493920521460625080328) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1007711) (lf 3440943)) (node (node (lf 3825393685) (lf 138550679928886) (lf 3825393685) (lf 3825393685)) (node (lf 12684992669) (lf 6493929535256949604372) (lf 12684992669) (lf 12684992669)) (lf 1990819) (lf 11544059948)) (node (node (lf 57727112241189) (lf 9150395795362336374814) (lf 57727112241189) (lf 57727112241189)) (node (lf 14027399305) (lf 8560181059691454447664) (lf 14027399305) (lf 14027399305)) (lf 62129856946225) (lf 1008893184392585246)) (node (node (lf 35737416622121) (lf 9150503894947532996662) (lf 35737416622121) (lf 35737416622121)) (lf 102762974726248130400632852) (lf 136905775554793) (lf 109962102161480))) (node (node (node (lf 112711552966797) (lf 16107044904) (lf 112711552966797) (lf 112711552966797)) (node (lf 4362543145) (lf 6494001586253917896712) (lf 4362543145) (lf 4362543145)) (lf 6510321693) (lf 3375425)) (node (node (lf 1286299) (lf 138551887888456) (lf 1286299) (lf 1286299)) (node (lf 1564855) (lf 6493992586751244533782) (lf 1564855) (lf 1564855)) (lf 15638257831) (lf 14227767363)) (node (node (lf 3154485291) (lf 9150539910550412492830) (lf 3154485291) (lf 3154485291)) (node (lf 130306155323595) (lf 8560226107782356140102) (lf 130306155323595) (lf 130306155323595)) (lf 132506722107568) (lf 810743594935025710)) (node (node (lf 1466419) (lf 1117004865827618892) (lf 1466419) (lf 1466419)) (lf 103367511432038939215151174) (lf 139104597409980) (lf 136347495546947)))) (node (node (node (node (lf 872488965) (lf 1117024657037197379) (lf 872488965) (lf 872488965)) (node (lf 134702859460757) (lf 828747553519894548) (lf 134702859460757) (lf 134702859460757)) (lf 6510288983) (lf 3260675)) (node (node (lf 3557007381) (lf 112161863598126) (lf 3557007381) (lf 3557007381)) (node (lf 1564861) (lf 8560226073697495678984) (lf 1564861) (lf 1564861)) (lf 6376054863) (lf 3539287)) (node (node (lf 15101075613) (lf 131955757547606) (lf 15101075613) (lf 15101075613)) (node (lf 125358554284164) (lf 9003056025554968707094) (lf 125358554284164) (lf 125358554284164)) (lf 68727060930637) (lf 819740898585133084)) (node (node (lf 130303739076749) (lf 1135043453861691432) (lf 130303739076749) (lf 130303739076749)) (lf 100949364644899552838074382) (lf 136905641074869) (lf 963870386754863158))) (node (node (node (lf 11208351879) (lf 136349911810076) (lf 11208351879) (lf 11208351879)) (node (lf 93696104730989123407757334) (lf 792724804284579878) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 123709622493385) (lf 3473693)) (node (node (lf 1237015) (lf 131953475846196) (lf 1237015) (lf 1237015)) (node (lf 4094074909) (lf 6493929531958414721038) (lf 4094074909) (lf 4094074909)) (lf 1013431976714764496) (lf 3252619)) (node (node (lf 1026919682161262724) (lf 9150449837458353291292) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 57730333745223) (lf 7305703377987562766374) (lf 57730333745223) (lf 57730333745223)) (lf 132507057627309) (lf 819744752982736926)) (node (node (lf 91277957943850287122169870) (lf 9298276001523035996206) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 131955422757064) (lf 16712130743) (lf 954868679756505152))) (node (node (node (lf 1006739467) (lf 138549069316126) (lf 1006739467) (lf 1006739467)) (node (lf 3825655861) (lf 6493929528659879837704) (lf 3825655861) (lf 3825655861)) (lf 1810643) (lf 3522869)) (node (node (lf 3825377289) (lf 116561118134336) (lf 3825377289) (lf 3825377289)) (node (lf 4362592311) (lf 6493992585651732906004) (lf 4362592311) (lf 4362592311)) (lf 1908965) (lf 12080930868)) (node (node (lf 31338833174537) (lf 8264961087021922041886) (lf 31338833174537) (lf 31338833174537)) (node (lf 8560262142083443769480) (lf 936845486898937904) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 62129722695729) (lf 1134993975838007326)) (node (node (lf 62125695672361) (lf 9150539923744552026166) (lf 62125695672361) (lf 62125695672361)) (lf 16443416787) (lf 136905775456441) (lf 112155421147203))) (node (node (node (lf 918828892453707914) (lf 98967589650476) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 136901614297269) (lf 9002758780282980319240) (lf 136901614297269) (lf 136901614297269)) (lf 8389369933) (lf 3547567)) (node (node (lf 10478020865789331144716) (lf 123158993305676) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1581121) (lf 6789149499130388987926) (lf 1581121) (lf 1581121)) (lf 66528037642313) (lf 15033720928)) (node (node (lf 15772000427) (lf 9298275992726942973982) (lf 15772000427) (lf 15772000427)) (node (lf 14832771277) (lf 8560262142076933308496) (lf 14832771277) (lf 14832771277)) (lf 16443662515) (lf 1008901984982138926)) (node (node (lf 12148170899) (lf 9298276018015710412876) (lf 12148170899) (lf 12148170899)) (lf 103367511432038939215052822) (lf 2015454) (lf 1008922871206674499))))) (node (node (node (node (node (lf 1106053) (lf 1008923970718318659) (lf 1106053) (lf 1106053)) (node (lf 31339638464533) (lf 9150548947436481200212) (lf 31339638464533) (lf 31339638464533)) (lf 135804250415255) (lf 8389599345)) (node (node (lf 783713206178758790) (lf 11543363628) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 136352328261814) (lf 9002803816279254106120) (lf 136352328261814) (lf 136352328261814)) (lf 16980386013) (lf 3457357)) (node (node (lf 12684861589) (lf 14362001486) (lf 12684861589) (lf 12684861589)) (node (lf 12953559217) (lf 7969786155846221561878) (lf 12953559217) (lf 12953559217)) (lf 136905372803273) (lf 16643981379)) (node (node (lf 59926672416781) (lf 864791188308672552) (lf 59926672416781) (lf 59926672416781)) (node (lf 15906480269) (lf 1062977062791118952) (lf 15906480269) (lf 15906480269)) (lf 68727597867061) (lf 900818892459933748))) (node (node (node (lf 1155205) (lf 10469310492) (lf 1155205) (lf 1155205)) (node (lf 9002839869819446395028) (lf 828747553654112278) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 66526963769429) (lf 3383707)) (node (node (lf 83418980840616371454885892) (lf 131953073193006) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1564843) (lf 7969669056758351577100) (lf 1564843) (lf 1564843)) (lf 15101321375) (lf 3539291)) (node (node (lf 15033958558) (lf 138553498501216) (lf 15033958558) (lf 15033958558)) (node (lf 47834057990151) (lf 9002758795676143108132) (lf 47834057990151) (lf 47834057990151)) (lf 139104396091627) (lf 954852741669879836)) (node (node (lf 8707709974640019669132) (lf 8264961095818015064110) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 53331750412361) (lf 9298276040563618513076) (lf 1080963973643788342))) (node (node (node (lf 1122313) (lf 98966650126366) (lf 1122313) (lf 1122313)) (node (lf 135802505322663) (lf 1107986673805738040) (lf 135802505322663) (lf 135802505322663)) (lf 1117015867454570708) (lf 3473695)) (node (node (lf 819742003734659206) (lf 112162400469046) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12953559221) (lf 6789149494732342476814) (lf 12953559221) (lf 12953559221)) (lf 1990885) (lf 3383707)) (node (node (lf 819750800901554310) (lf 9150359766565317345310) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 57729796874249) (lf 8560118003799113007142) (lf 57729796874249) (lf 57729796874249)) (lf 8855504637150434525356) (lf 918821190502998046)) (node (node (lf 855780697969082510) (lf 1116991671688085556) (lf 855780697969082510) (lf 855780697969082510)) (lf 7718232147) (lf 16577781975) (lf 1080969474624847936))) (node (node (node (lf 7453250302387237781643) (lf 12885426216) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3825655849) (lf 8559964864919107715080) (lf 3825655849) (lf 3825655849)) (lf 1826971) (lf 3506487)) (node (node (lf 1261056275651919880) (lf 138551351017536) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 4228243487) (lf 9002803822876323872788) (lf 4228243487) (lf 4228243487)) (lf 2007269) (lf 13423108168)) (node (node (lf 57727649128485) (lf 9298023791147809767454) (lf 57727649128485) (lf 57727649128485)) (node (lf 1679437) (lf 891813888671662136) (lf 1679437) (lf 1679437)) (lf 62129454063665) (lf 138549404860456)) (node (node (lf 132504104607919) (lf 7822338327135587500096) (lf 132504104607919) (lf 132504104607919)) (lf 134704738771093) (lf 1121531563521933528) (lf 1117004865827602499)))) (node (node (node (node (lf 1138823) (lf 1135024762163740739) (lf 1138823) (lf 1138823)) (node (lf 93091568025198314593337364) (lf 792718755695558664) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 9076770979996205891734) (lf 8389533761)) (node (node (lf 783713206178758790) (lf 131952938975276) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1007677) (lf 9002839845076273135624) (lf 1007677) (lf 1007677)) (lf 16980353229) (lf 3375445)) (node (node (lf 10551960965571011592206) (lf 16912449614) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 614467) (lf 7674674279463350894614) (lf 614467) (lf 614467)) (lf 1117024664621465800) (lf 711654507528044572)) (node (node (lf 90673421184014633310388236) (lf 1116998268757737512) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (lf 44535523106831) (lf 136905641320629) (lf 1080962874132160564))) (node (node (node (lf 1006706695) (lf 105563585773596) (lf 1006706695) (lf 1006706695)) (node (lf 31339772698647) (lf 972862741730230294) (lf 31339772698647) (lf 31339772698647)) (lf 6510288969) (lf 3277077)) (node (node (lf 117108525670533) (lf 105565196386356) (lf 117108525670533) (lf 117108525670533)) (node (lf 855787295240175770) (lf 6494001588452941152268) (lf 855787295240175770) (lf 855787295240175770)) (lf 6510338137) (lf 3490145)) (node (node (lf 1368227) (lf 9150296715071022415900) (lf 1368227) (lf 1368227)) (node (lf 126457260597382) (lf 8560081973902582349860) (lf 126457260597382) (lf 126457260597382)) (lf 139104127639725) (lf 1080949679992627228)) (node (node (lf 26941189349391) (lf 8855301942174068244526) (lf 26941189349391) (lf 26941189349391)) (lf 62128917192781) (lf 9298276040562678857908) (lf 900825489529700416))) (node (node (node (lf 9740205152082650513412) (lf 112160789856286) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 9076653869361651925142) (lf 1044953871208480856) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 761939) (lf 3375405)) (node (node (lf 963870386419851398) (lf 123157516910646) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 12685058221) (lf 7969885230639977381902) (lf 12685058221) (lf 12685058221)) (lf 1892515) (lf 10940039198)) (node (node (lf 26940786663461) (lf 9150368773764572102686) (lf 26940786663461) (lf 26940786663461)) (node (lf 128107132035271) (lf 9002839867066505691184) (lf 128107132035271) (lf 128107132035271)) (lf 13503521126143666995246) (lf 963859941058854942)) (node (node (lf 26941189365801) (lf 9150449851752004452406) (lf 26941189365801) (lf 26941189365801)) (lf 1744981) (lf 2039929) (lf 1135012670153392192))) (node (node (node (lf 112710479093899) (lf 14227767336) (lf 112710479093899) (lf 112710479093899)) (node (lf 66524816023605) (lf 7969732104954111623176) (lf 66524816023605) (lf 66524816023605)) (lf 6510321749) (lf 3440955)) (node (node (lf 237595) (lf 123158724870216) (lf 237595) (lf 237595)) (node (lf 1581247) (lf 7674737328758622568468) (lf 1581247) (lf 1581247)) (lf 6912794663) (lf 1335374)) (node (node (lf 57728186064937) (lf 9298077834343338311710) (lf 57728186064937) (lf 57728186064937)) (node (lf 100344827939109294114947084) (lf 9076734934150581715000) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 132506990739632) (lf 1080958476085649452)) (node (node (lf 1080969475564880044) (lf 1116998268757852224) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 9003002018649834406036) (lf 8389566573) (lf 117653516173379)))) (node (node (node (node (lf 1335435) (lf 1135030262339436640) (lf 1335435) (lf 1335435)) (node (lf 103916265447573) (lf 675618017685717006) (lf 103916265447573) (lf 103916265447573)) (lf 66526426882133) (lf 8120967233)) (node (node (lf 14161207443) (lf 100067235512366) (lf 14161207443) (lf 14161207443)) (node (lf 417835) (lf 8560181037701221892104) (lf 417835) (lf 417835)) (lf 6510338135) (lf 3359063)) (node (node (lf 12953313437) (lf 136353669906516) (lf 12953313437) (lf 12953313437)) (node (lf 125358554317000) (lf 7969885235038023893014) (lf 125358554317000) (lf 125358554317000)) (lf 129758144315562) (lf 810737553593761820)) (node (node (lf 95119232770189) (lf 117653516173352) (lf 95119232770189) (lf 95119232770189)) (lf 100949364644900102929465414) (lf 139104933028053) (lf 864791194952532022))) (node (node (node (lf 10134560903) (lf 117658213859356) (lf 10134560903) (lf 10134560903)) (node (lf 93694038668630720082395158) (lf 747687708499165220) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 136903762043093) (lf 3375389)) (node (node (lf 954862087519248530) (lf 116560312827956) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 4362575901) (lf 8707754992490189996044) (lf 4362575901) (lf 4362575901)) (lf 15101321433) (lf 3162479)) (node (node (lf 810742502000967812) (lf 9150368772665060474908) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 48933703852103) (lf 828752498772082724) (lf 48933703852103) (lf 48933703852103)) (lf 132507057823917) (lf 783713201077731358)) (node (node (lf 61026049777679) (lf 1116988373153202222) (lf 61026049777679) (lf 61026049777679)) (lf 132506252353741) (lf 136905775538359) (lf 105564055650368))) (node (node (node (lf 109960357789828) (lf 123155906297886) (lf 109960357789828) (lf 109960357789828)) (node (lf 1515577) (lf 7305577260705321746440) (lf 1515577) (lf 1515577)) (lf 680011) (lf 3457327)) (node (node (lf 5972877333) (lf 109964048269376) (lf 5972877333) (lf 5972877333)) (node (lf 16980091053) (lf 6789077440436839301140) (lf 16980091053) (lf 16980091053)) (lf 1089999768121016482) (lf 11543273516)) (node (node (lf 31339370061863) (lf 9297969747952281223198) (lf 31339370061863) (lf 31339370061863)) (node (lf 15638143177) (lf 8707755012281399296048) (lf 15638143177) (lf 15638143177)) (lf 7584211049) (lf 1080950779504255006)) (node (node (lf 62125695688745) (lf 9298077847537477845046) (lf 62125695688745) (lf 62125695688745)) (lf 12544308438262509879316) (lf 136905775554777) (lf 109956397858883))) (node (node (node (lf 774704907278172292) (lf 16643981352) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 8120705081) (lf 6789149491433807593480) (lf 8120705081) (lf 8120705081)) (lf 6241820749) (lf 3408193)) (node (node (lf 1302683) (lf 13690847308) (lf 1302683) (lf 1302683)) (node (lf 12819226783) (lf 7969732112650693017622) (lf 12819226783) (lf 12819226783)) (lf 16577781959) (lf 14362632278)) (node (node (lf 3154468875) (lf 8265105202209998159902) (lf 3154468875) (lf 3154468875)) (node (lf 15906480331) (lf 8560262136579375169606) (lf 15906480331) (lf 15906480331)) (lf 1085497268139327664) (lf 864786796906020910)) (node (node (lf 3691421747) (lf 9150539935839179931724) (lf 3691421747) (lf 3691421747)) (lf 103366625961301253300994070) (lf 139104597278908) (lf 138549404860494)))) (node (node (node (node (lf 10000343173) (lf 1135039058432458864) (lf 10000343173) (lf 10000343173)) (node (lf 134702322458773) (lf 972862741596012564) (lf 134702322458773) (lf 134702322458773)) (lf 66526426882121) (lf 3293443)) (node (node (lf 5704491029) (lf 11677581358) (lf 5704491029) (lf 5704491029)) (node (lf 1548467) (lf 8560262102494514708488) (lf 1548467) (lf 1548467)) (lf 6376054815) (lf 3359067)) (node (node (lf 12886196380) (lf 136353804124246) (lf 12886196380) (lf 12886196380)) (node (lf 125358554316932) (lf 6494001601647080685604) (lf 125358554316932) (lf 125358554316932)) (lf 68727060930605) (lf 864780749122306076)) (node (node (lf 6936768500368374268044) (lf 9150368781461153497132) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 1712209) (lf 139104664461525) (lf 963870381587324982))) (node (node (node (lf 11208417415) (lf 138548935098396) (lf 11208417415) (lf 11208417415)) (node (lf 93696104730988573316399126) (lf 828753601303609382) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 136904298930389) (lf 3522845)) (node (node (lf 3691241495) (lf 136351522422836) (lf 3691241495) (lf 3691241495)) (node (lf 8389107765) (lf 6789077437138304417806) (lf 8389107765) (lf 8389107765)) (lf 876611) (lf 3449251)) (node (node (lf 1368103) (lf 7822320292945868685340) (lf 1368103) (lf 1368103)) (node (lf 48933166964745) (lf 7969786164642314584102) (lf 48933166964745) (lf 48933166964745)) (lf 139104127590605) (lf 819741998096760862)) (node (node (lf 97318524510351) (lf 7084369478396991160372) (lf 97318524510351) (lf 97318524510351)) (lf 131956429430988) (lf 136905775440055) (lf 963875884313002048))) (node (node (node (lf 80396297311661228071944203) (lf 11543085096) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 66524279136309) (lf 6789077433839769534472) (lf 66524279136309) (lf 66524279136309)) (lf 1810635) (lf 3359031)) (node (node (lf 5972860937) (lf 117660629778496) (lf 5972860937) (lf 5972860937)) (node (lf 4362592303) (lf 6494001592850987663380) (lf 4362592303) (lf 4362592303)) (lf 15638241445) (lf 12215148598)) (node (node (lf 57728185999399) (lf 9150404802561591132190) (lf 57728185999399) (lf 57728185999399)) (node (lf 5302231115) (lf 8560262124484747264048) (lf 5302231115) (lf 5302231115)) (lf 7584194641) (lf 98966985670696)) (node (node (lf 62126769446957) (lf 9298113876334496874550) (lf 62126769446957) (lf 62126769446957)) (lf 14295916693) (lf 136905775325369) (lf 954875276826345539))) (node (node (node (lf 7527046286980775231620) (lf 100067101294636) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 136902151184567) (lf 6789194527430081380360) (lf 136902151184567) (lf 136902151184567)) (lf 6241755165) (lf 3342663)) (node (node (lf 10478164998020038606868) (lf 131955086458956) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 11806208975238779568176) (lf 7674593214670058078230) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 66528037642281) (lf 15033172035)) (node (node (lf 15772016811) (lf 864785690750451752) (lf 15772016811) (lf 15772016811)) (node (lf 15906513101) (lf 8707908152260916215888) (lf 15906513101) (lf 15906513101)) (lf 16577880243) (lf 1008901980485607470)) (node (node (lf 16308936883) (lf 1117009263874179150) (lf 16308936883) (lf 16308936883)) (lf 103367511432038389123694614) (lf 2015422) (lf 1080980466318344259))))) (node (node (node (node (node (lf 1138821) (lf 1080981565829988419) (lf 1138821) (lf 1138821)) (node (lf 64324987297813) (lf 698140414741495816) (lf 64324987297813) (lf 64324987297813)) (lf 9076798002144061571270) (lf 8389599329)) (node (node (lf 86871016292486) (lf 116559775957036) (lf 86871016292486) (lf 86871016292486)) (node (lf 136352328261812) (lf 7305739390291907379208) (lf 136352328261812) (lf 136352328261812)) (lf 15101304989) (lf 3539277)) (node (node (lf 8117414155484147122316) (lf 15033172046) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953526449) (lf 792716005171658774) (lf 12953526449) (lf 12953526449)) (lf 1117024664621465828) (lf 16912769148)) (node (node (lf 59926403915789) (lf 1116992771199516712) (lf 59926403915789) (lf 59926403915789)) (lf 8707854109071898132620) (lf 66528305913909) (lf 918833285130903604))) (node (node (node (lf 11074183301) (lf 94568469331996) (lf 11074183301) (lf 11074183301)) (node (lf 9002857884217955877012) (lf 891797948437413910) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 6510288981) (lf 3227913)) (node (node (lf 99516339626131) (lf 136351119769646) (lf 99516339626131) (lf 99516339626131)) (node (lf 1564827) (lf 6493992581253686394892) (lf 1564827) (lf 1564827)) (lf 1827031) (lf 3318163)) (node (node (lf 15033958556) (lf 136355548954736) (lf 15033958556) (lf 15033958556)) (node (lf 98531217785703672605851654) (lf 6789194542823244169252) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 132507057873101) (lf 954848888547205148)) (node (node (lf 8707709976289488437388) (lf 9150404811357684154414) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 62127843434569) (lf 9298276040563618382004) (lf 1116992771199623222))) (node (node (node (lf 2751537159) (lf 100066161770526) (lf 2751537159) (lf 2751537159)) (node (lf 135801968320663) (lf 972886381565771846) (lf 135801968320663) (lf 135801968320663)) (lf 1117012018962530504) (lf 3490079)) (node (node (lf 963857191810515078) (lf 12214452278) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12953559213) (lf 7305739393590442262542) (lf 12953559213) (lf 12953559213)) (lf 1876131) (lf 3178881)) (node (node (lf 1035927981531652258) (lf 9297933719155262193694) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 57730333745161) (lf 7305739412282139934768) (lf 57730333745161) (lf 57730333745161)) (lf 9298226494919463764140) (lf 86866653634590)) (node (node (lf 855780697969049742) (lf 9150666023434607001652) (lf 855780697969049742) (lf 855780697969049742)) (lf 14430150867) (lf 16577781943) (lf 1080969471201927232))) (node (node (node (lf 1155085) (lf 13422362664) (lf 1155085) (lf 1155085)) (node (lf 8120639543) (lf 6125057697579801018376) (lf 8120639543) (lf 8120639543)) (lf 1663131) (lf 3522871)) (node (node (lf 1261056277933637652) (lf 112163608428616) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 12953575607) (lf 7305739396888977145876) (lf 12953575607) (lf 12953575607)) (lf 16443547813) (lf 13422362691)) (node (node (lf 31338833158153) (lf 918821190637289502) (lf 31338833158153) (lf 31338833158153)) (node (lf 12249124504285802504266) (lf 9076689898154307928120) (lf 12249124504285802504266) (lf 12249124504285802504266)) (lf 132507057856689) (lf 864785697394393132)) (node (node (lf 132504104607917) (lf 8855355995265201438784) (lf 132504104607917) (lf 132504104607917)) (lf 16443482325) (lf 1121530463204868280) (lf 1135019264605519939)))) (node (node (node (node (lf 1204359) (lf 1080987063388209219) (lf 1204359) (lf 1204359)) (node (lf 101716973740197) (lf 891797947497889800) (lf 101716973740197) (lf 101716973740197)) (lf 9076798002144061472918) (lf 8389402689)) (node (node (lf 10134659219) (lf 136350985551916) (lf 10134659219) (lf 10134659219)) (node (lf 516147) (lf 9076626821371245559816) (lf 516147) (lf 516147)) (lf 14832738461) (lf 3391829)) (node (node (lf 10551960982613777399830) (lf 117661971955796) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 680003) (lf 7969822184643240591382) (lf 680003) (lf 680003)) (lf 1117024664621449416) (lf 89620666974236)) (node (node (lf 90673421238059478307651596) (lf 1135012667535654952) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 61028331806735) (lf 139104664576213) (lf 1116991674574110772))) (node (node (node (lf 2617319431) (lf 109961632350236) (lf 2617319431) (lf 2617319431)) (node (lf 65424767508519) (lf 972859991139221526) (lf 65424767508519) (lf 65424767508519)) (lf 8120967257) (lf 3375385)) (node (node (lf 117110136348821) (lf 109963242962996) (lf 117110136348821) (lf 117110136348821)) (node (lf 1548349) (lf 6789194529629104635916) (lf 1548349) (lf 1548349)) (lf 6510338129) (lf 3514795)) (node (node (lf 1400995) (lf 810733698323644444) (lf 1400995) (lf 1400995)) (node (lf 1035945575462789254) (lf 9002803831672416895012) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 130307900154029) (lf 1116978477548462108)) (node (node (lf 26941189316623) (lf 9150449847353957941294) (lf 26941189316623) (lf 26941189316623)) (lf 62128917192777) (lf 2023543) (lf 900825483422752832))) (node (node (node (lf 9195012228) (lf 10603839518) (lf 9195012228) (lf 9195012228)) (node (lf 9076626847213796245654) (lf 6789032397843495747592) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 761931) (lf 3391789)) (node (node (lf 7896026205551422750854) (lf 131953610063926) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12685058205) (lf 8560262105793049591822) (lf 12685058205) (lf 12685058205)) (lf 1990891) (lf 10603749406)) (node (node (lf 31338833174565) (lf 7084360459103108497438) (lf 31338833174565) (lf 31338833174565)) (node (lf 119310502125705) (lf 9076626843361478115376) (lf 119310502125705) (lf 119310502125705)) (lf 1974385) (lf 963857187447791646)) (node (node (lf 35737416622125) (lf 9298023804341949300790) (lf 35737416622125) (lf 35737416622125)) (lf 12544308438262711230546) (lf 8121131097) (lf 1135012667535679552))) (node (node (node (lf 112711552835723) (lf 14362001448) (lf 112711552835723) (lf 112711552835723)) (node (lf 3825639465) (lf 8560027915313891016712) (lf 3825639465) (lf 3825639465)) (lf 6510321741) (lf 3506491)) (node (node (lf 253979) (lf 131954818023496) (lf 253979) (lf 253979)) (node (lf 12819292335) (lf 8560181044298291658772) (lf 12819292335) (lf 12819292335)) (lf 16577798375) (lf 639043)) (node (node (lf 57728185999369) (lf 1116979577060179998) (lf 57728185999369) (lf 57728185999369)) (node (lf 12249124504285802504204) (lf 8560262128882793775160) (lf 12249124504285802504204) (lf 12249124504285802504204)) (lf 1085497268139327664) (lf 1116987273641484332)) (node (node (lf 131954281685166) (lf 9150539929242110165056) (lf 131954281685166) (lf 131954281685166)) (lf 1761367) (lf 114852565098911132447113276) (lf 123156241842254)))) (node (node (node (node (lf 1335443) (lf 1135030259721961539) (lf 1335443) (lf 1335443)) (node (lf 101716973625493) (lf 698140415546802196) (lf 101716973625493) (lf 101716973625493)) (lf 5973401685) (lf 7584096321)) (node (node (lf 1220629) (lf 105564793733166) (lf 1220629) (lf 1220629)) (node (lf 1007667) (lf 8707754990291166740488) (lf 1007667) (lf 1007667)) (lf 6510338127) (lf 3408215)) (node (node (lf 15100797085) (lf 138552693194836) (lf 15100797085) (lf 15100797085)) (node (lf 116561924391044) (lf 7969930271034297679894) (lf 116561924391044) (lf 116561924391044)) (lf 1941613) (lf 810733699330375708)) (node (node (lf 130303739125901) (lf 1117024657037197352) (lf 130303739125901) (lf 130303739125901)) (lf 100948774286038799349235726) (lf 139104933028021) (lf 100060793167926))) (node (node (node (lf 11208302727) (lf 123155772080156) (lf 11208302727) (lf 11208302727)) (node (lf 93696104730989123407855638) (lf 792723704772952100) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 123709622509769) (lf 3391773)) (node (node (lf 954862087049461892) (lf 117659824472116) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 8389140541) (lf 6051207674188580175886) (lf 8389140541) (lf 8389140541)) (lf 15101321425) (lf 3285391)) (node (node (lf 1026919682631049378) (lf 7379508363183486566428) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 57729796874311) (lf 8707755005684329529380) (lf 57729796874311) (lf 57729796874311)) (lf 139104396091597) (lf 810737553727979550)) (node (node (lf 91276186993368266130636814) (lf 9150539919346505515054) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (lf 132506252353737) (lf 16712130791) (lf 105558351306816))) (node (node (node (lf 13422895238) (lf 131951999451166) (lf 13422895238) (lf 13422895238)) (node (lf 35737953558581) (lf 7674512142180183867400) (lf 35737953558581) (lf 35737953558581)) (lf 104576584825608356753915930) (lf 3506479)) (node (node (lf 3825393673) (lf 112163071557696) (lf 3825393673) (lf 3825393673)) (node (lf 16980091037) (lf 7674521155976508391444) (lf 16980091037) (lf 16980091037)) (lf 15906709733) (lf 11678277678)) (node (node (lf 26940786663433) (lf 7084369466302363254814) (lf 26940786663433) (lf 26940786663433)) (node (lf 15638012041) (lf 8560226095687728234544) (lf 15638012041) (lf 15638012041)) (lf 62129856913457) (lf 1116979577060089886)) (node (node (lf 62126769446959) (lf 1116992771199713334) (lf 62126769446959) (lf 62126769446959)) (lf 14564368595) (lf 136905775554745) (lf 1080973869248479299))) (node (node (node (lf 918820095354028164) (lf 16912449576) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 8120639529) (lf 7969741112153366380552) (lf 8120639529) (lf 8120639529)) (lf 8389369941) (lf 3440961)) (node (node (lf 1269899) (lf 116561923440716) (lf 1269899) (lf 1269899)) (node (lf 1564847) (lf 9002749780780306956310) (lf 1564847) (lf 1564847)) (lf 16577781927) (lf 14362001475)) (node (node (lf 11745468587) (lf 9150666011339979096094) (lf 11745468587) (lf 11745468587)) (node (lf 13758980237) (lf 8707836089169320017990) (lf 13758980237) (lf 13758980237)) (lf 16577896691) (lf 864786790463569966)) (node (node (lf 3691405331) (lf 9150666036628746534988) (lf 3691405331) (lf 3691405331)) (lf 103367511432038939215151126) (lf 139104060407996) (lf 138546787237955)))) (node (node (node (node (lf 11074084997) (lf 1135039055815114819) (lf 11074084997) (lf 11074084997)) (node (lf 6936804533563976614036) (lf 738675561106538518) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 5973401673) (lf 3449251)) (node (node (lf 3556941829) (lf 116559910174766) (lf 3556941829) (lf 3556941829)) (node (lf 1548459) (lf 8707836055084459556872) (lf 1548459) (lf 1548459)) (lf 6375989279) (lf 3391835)) (node (node (lf 15033680028) (lf 138552827412566) (lf 15033680028) (lf 15033680028)) (node (lf 1630279) (lf 6789149506826970382372) (lf 1630279) (lf 1630279)) (lf 62129722466349) (lf 864776894858919964)) (node (node (lf 8707709976289488486564) (lf 1116987273641574444) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 44535523156041) (lf 139104664461493) (lf 1008906383028650038))) (node (node (node (lf 13355901063) (lf 10603528222) (lf 13355901063) (lf 13355901063)) (node (lf 135802102669479) (lf 891813889544077368) (lf 135802102669479) (lf 135802102669479)) (lf 136903762026697) (lf 3359007)) (node (node (lf 5838725143) (lf 138550545711156) (lf 5838725143) (lf 5838725143)) (node (lf 4094009373) (lf 7969669057857863204878) (lf 4094009373) (lf 4094009373)) (lf 106994141370981130044981282) (lf 3187075)) (node (node (lf 30239724216359) (lf 1116978477548552220) (lf 30239724216359) (lf 30239724216359)) (node (lf 57729259986953) (lf 8560081975002093977638) (lf 57729259986953) (lf 57729259986953)) (lf 139104127590573) (lf 864780749256523806)) (node (node (lf 96218744414351) (lf 9150449850652492824628) (lf 96218744414351) (lf 96218744414351)) (lf 131956429430984) (lf 136905775308983) (lf 963875879145463872))) (node (node (node (lf 9597722763) (lf 11677319208) (lf 9597722763) (lf 9597722763)) (node (lf 35737953558569) (lf 7305586267904576503816) (lf 35737953558569) (lf 35737953558569)) (lf 1810587) (lf 3408183)) (node (node (lf 5973155861) (lf 123158187999296) (lf 5973155861) (lf 5973155861)) (node (lf 4362592287) (lf 6789149498030877360148) (lf 4362592287) (lf 4362592287)) (lf 16443613413) (lf 12214362166)) (node (node (lf 57727112241161) (lf 9297978755151535980574) (lf 57727112241161) (lf 57727112241161)) (node (lf 15772262603) (lf 8707908134668730171440) (lf 15772262603) (lf 15772262603)) (lf 7584194609) (lf 100066497314856)) (node (node (lf 62126769446953) (lf 8265105215404137693238) (lf 62126769446953) (lf 62126769446953)) (lf 134705007239381) (lf 136905641238745) (lf 963882476215304259))) (node (node (node (lf 918828892453707908) (lf 105564659515436) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 136902151184565) (lf 7305703361494888349704) (lf 136902151184565) (lf 136902151184565)) (lf 8389369885) (lf 3375437)) (node (node (lf 10478164998020038606860) (lf 136353133035596) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12953575609) (lf 7969741119849947774998) (lf 12953575609) (lf 12953575609)) (lf 62129453998121) (lf 16107462768)) (node (node (lf 8633859947400709554314) (lf 864790088797028392) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14027432077) (lf 1044949470142070864) (lf 14027432077) (lf 14027432077)) (lf 1108019665060905138) (lf 1135002774548742190)) (node (node (lf 16308953267) (lf 1008923970718318670) (lf 16308953267) (lf 16308953267)) (lf 119311441748119) (lf 16510599358) (lf 1117009266760155220))))) (node (node (node (node (node (lf 1204357) (lf 1117010363385823299) (lf 1204357) (lf 1204357)) (node (lf 93089501971846011145191444) (lf 738675560167014408) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 8191327264458147414166) (lf 8389599297)) (node (node (lf 95668115988618) (lf 117659287601196) (lf 95668115988618) (lf 95668115988618)) (node (lf 499763) (lf 7674674271766769500168) (lf 499763) (lf 499763)) (lf 16980353237) (lf 3457359)) (node (node (lf 1302559) (lf 16107044942) (lf 1302559) (lf 1302559)) (node (lf 869299194305118384) (lf 9076590800270807924758) (lf 869299194305118384) (lf 869299194305118384)) (lf 1080992019110461640) (lf 16912449603)) (node (node (lf 90671650296583557193433100) (lf 105558351282216) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (lf 44535523139655) (lf 68727329169461) (lf 98961281540148))) (node (node (node (lf 1220741) (lf 98966515908636) (lf 1220741) (lf 1220741)) (node (lf 9002857885867424645268) (lf 936833944711200790) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 5973385289) (lf 3391755)) (node (node (lf 117108525670547) (lf 138550143057966) (lf 117108525670547) (lf 117108525670547)) (node (lf 1466539) (lf 6789140486433576091660) (lf 1466539) (lf 1466539)) (lf 1826975) (lf 3375457)) (node (node (lf 319523) (lf 138554572243056) (lf 319523) (lf 319523)) (node (lf 126458200129735) (lf 7305703376888051138596) (lf 126458200129735) (lf 126458200129735)) (lf 132507057873069) (lf 963856087936163868)) (node (node (lf 1433647) (lf 7527136368864564609070) (lf 1433647) (lf 1433647)) (lf 62128917192783) (lf 9150688575524852891828) (lf 1135007172595253302))) (node (node (node (lf 2751537157) (lf 105563719991326) (lf 2751537157) (lf 2751537157)) (node (lf 7010591510958326464662) (lf 1044943975603830854) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1117015867454570696) (lf 3522847)) (node (node (lf 963870386419851410) (lf 116560447045686) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12953559197) (lf 7674674275065304383502) (lf 12953559197) (lf 12953559197)) (lf 1925351) (lf 10940022812)) (node (node (lf 1035923583015338118) (lf 7084333437505344225310) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14027399367) (lf 7969822198936891752496) (lf 14027399367) (lf 14027399367)) (lf 62129856700463) (lf 954852741804097566)) (node (node (lf 855780147877691534) (lf 7527136373262611120182) (lf 855780147877691534) (lf 855780147877691534)) (lf 16309199059) (lf 16577650871) (lf 1116998271643877440))) (node (node (node (lf 42334217805837) (lf 13690830888) (lf 42334217805837) (lf 42334217805837)) (node (lf 35737953542185) (lf 6493992579054663139336) (lf 35737953542185) (lf 35737953542185)) (lf 999920077649821850) (lf 3359035)) (node (node (lf 1261056277933637640) (lf 13422411848) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 12953575599) (lf 7674674278363839266836) (lf 12953575599) (lf 12953575599)) (lf 1876133) (lf 13691543628)) (node (node (lf 57728185999397) (lf 8855355976573503766558) (lf 57728185999397) (lf 57728185999397)) (node (lf 12249052440094493458444) (lf 8560226100085774745656) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 132507057660081) (lf 963864884029186092)) (node (node (lf 105564995961004) (lf 9150503900445091135552) (lf 105564995961004) (lf 105564995961004)) (lf 14832803989) (lf 1024123) (lf 116553870327875)))) (node (node (node (node (lf 1335431) (lf 1117015863829921888) (lf 1335431) (lf 1335431)) (node (lf 134702591025331) (lf 972862740790706184) (lf 134702591025331) (lf 134702591025331)) (lf 1777753) (lf 8121098337)) (node (node (lf 12013707411) (lf 138550008840236) (lf 12013707411) (lf 12013707411)) (node (lf 516139) (lf 7674737322161552801800) (lf 516139) (lf 516139)) (lf 16980353181) (lf 3424597)) (node (node (lf 10551960982613777399822) (lf 123159530176596) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 14295867593) (lf 8560117995003019984918) (lf 14295867593) (lf 14295867593)) (lf 15906726091) (lf 783715955829489692)) (node (node (lf 90673421238059478307602444) (lf 1117004865827602472) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 43435743043599) (lf 139104664576181) (lf 1116991671687995444))) (node (node (node (lf 4765048839) (lf 112160655638556) (lf 4765048839) (lf 4765048839)) (node (lf 65424767508503) (lf 1044920335768289302) (lf 65424767508503) (lf 65424767508503)) (lf 8120901705) (lf 3408153)) (node (node (lf 810733704834072708) (lf 112162266251316) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 4362575925) (lf 7305703363693911605260) (lf 4362575925) (lf 4362575925)) (lf 6510288977) (lf 3539297)) (node (node (lf 1466531) (lf 85767141785628) (lf 1466531) (lf 1466531)) (node (lf 126458200121478) (lf 8560118002699601379364) (lf 126458200121478) (lf 126458200121478)) (lf 139104396091621) (lf 1134992876326379548)) (node (node (lf 61026184060967) (lf 9298023799943902789678) (lf 61026184060967) (lf 61026184060967)) (lf 123709085556937) (lf 66528440148023) (lf 918839888039215168))) (node (node (node (lf 109960357789828) (lf 116558836432926) (lf 109960357789828) (lf 109960357789828)) (node (lf 9076653869361651826838) (lf 6493893499862860808200) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 778323) (lf 3457325)) (node (node (lf 1543675913) (lf 136351656640566) (lf 1543675913) (lf 1543675913)) (node (lf 16980091061) (lf 6124994653782087483412) (lf 16980091061) (lf 16980091061)) (lf 1925283) (lf 1335336)) (node (node (lf 22542605918217) (lf 8855247890182446678046) (lf 22542605918217) (lf 22542605918217)) (node (lf 15638077641) (lf 7969885249331675054128) (lf 15638077641) (lf 15638077641)) (lf 62129856946281) (lf 1008895937332641822)) (node (node (lf 62125695688749) (lf 8855355989767643299894) (lf 62125695688749) (lf 62125695688749)) (lf 12544200349672429731860) (lf 8121032761) (lf 918844280247222339))) (node (node (node (lf 112710479093893) (lf 15033172008) (lf 112710479093893) (lf 112710479093893)) (node (lf 8120639541) (lf 9002749773083725561864) (lf 8120639541) (lf 8120639541)) (lf 8389402717) (lf 3350935)) (node (node (lf 221195) (lf 136352864600136) (lf 221195) (lf 221195)) (node (lf 12819292319) (lf 8560226080294565445652) (lf 12819292319) (lf 12819292319)) (lf 15638257863) (lf 14228414548)) (node (node (lf 1400875) (lf 1134993975838097438) (lf 1400875) (lf 1400875)) (node (lf 14027432139) (lf 7969930297422576746566) (lf 14027432139) (lf 14027432139)) (lf 132506990543024) (lf 810743601377476654)) (node (node (lf 131954281685164) (lf 9150666030031676768320) (lf 131954281685164) (lf 131954281685164)) (lf 48934106488855) (lf 139104597410012) (lf 131948912164931)))) (node (node (node (node (lf 729663413244969092) (lf 1117024659922944112) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 134702591025301) (lf 747682760227078164) (lf 134702591025301) (lf 134702591025301)) (lf 66526963769431) (lf 1729450434685173824)) (node (node (lf 3556941843) (lf 109962840309806) (lf 3556941843) (lf 3556941843)) (node (lf 94905178124558540946620442) (lf 7969930263337716285448) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 6510338079) (lf 3424599)) (node (node (lf 15101075615) (lf 123159664394326) (lf 15101075615) (lf 15101075615)) (node (lf 125358017413252) (lf 972859990266806294) (lf 125358017413252) (lf 125358017413252)) (lf 68726792478797) (lf 819744752848519196)) (node (node (lf 103915728511141) (lf 1135039055815114792) (lf 103915728511141) (lf 103915728511141)) (lf 100949364644900102929465358) (lf 136905641205941) (lf 954863182198366262))) (node (node (node (lf 13355786375) (lf 131951865233436) (lf 13355786375) (lf 13355786375)) (node (lf 93696104703966975552176150) (lf 828752501791981604) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 136904298930391) (lf 3440925)) (node (node (lf 954862087519248516) (lf 123157382692916) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 4094074925) (lf 6124994650483552600078) (lf 4094074925) (lf 4094074925)) (lf 15101272273) (lf 3482023)) (node (node (lf 1026915284114751620) (lf 7527136358968959959068) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535120453641) (lf 6789194543922755797030) (lf 44535120453641) (lf 44535120453641)) (lf 139104396091565) (lf 810734798842003486)) (node (node (lf 91277957943850287122169894) (lf 9150666020136072118318) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 123159329734856) (lf 16712130775) (lf 954868685058244672))) (node (node (node (lf 13422895236) (lf 136350046027806) (lf 13422895236) (lf 13422895236)) (node (lf 31339772813353) (lf 8559955857719852957704) (lf 31339772813353) (lf 31339772813353)) (lf 1827037) (lf 3424565)) (node (node (lf 5973155863) (lf 12885540928) (lf 5973155863) (lf 5973155863)) (node (lf 1564735) (lf 7969669061156398088212) (lf 1564735) (lf 1564735)) (lf 16443580645) (lf 11677491246)) (node (node (lf 57727649128487) (lf 7527091324072197799966) (lf 57727649128487) (lf 57727649128487)) (node (lf 128107668906121) (lf 8707800048277673082928) (lf 128107668906121) (lf 128107668906121)) (lf 62129856716849) (lf 1134996726899245086)) (node (node (lf 35737416605737) (lf 1135007169977630774) (lf 35737416605737) (lf 35737416605737)) (lf 134704738771155) (lf 136905775456473) (lf 1135017065582231619))) (node (node (node (lf 918828891447050372) (lf 95669054717996) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 106115288719541) (lf 8560036922513145774088) (lf 106115288719541) (lf 106115288719541)) (lf 6241820701) (lf 3522881)) (node (node (lf 1286173) (lf 117661435084876) (lf 1286173) (lf 1286173)) (node (lf 1564831) (lf 6494001593950499291158) (lf 1564831) (lf 1564831)) (lf 15503777959) (lf 15033172003)) (node (node (lf 11611234443) (lf 9298239963929923944478) (lf 11611234443) (lf 11611234443)) (node (lf 130305886871693) (lf 8707908146763358076998) (lf 130305886871693) (lf 130305886871693)) (lf 16443662547) (lf 900815587818102830)) (node (node (lf 12282405043) (lf 9298239989218691383372) (lf 12282405043) (lf 12282405043)) (lf 103367511405016791359471638) (lf 1139544861982818492) (lf 963886874261880899)))) (node (node (node (node (lf 1122437) (lf 1135043456478969976) (lf 1122437) (lf 1122437)) (node (lf 9002857885867424759972) (lf 747680004065943574) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 8120901719) (lf 3482023)) (node (node (lf 5704687637) (lf 117659421818926) (lf 5704687637) (lf 5704687637)) (node (lf 1548443) (lf 8707908112678497615880) (lf 1548443) (lf 1548443)) (lf 15101321431) (lf 3440987)) (node (node (lf 123158188507292) (lf 131956428636256) (lf 123158188507292) (lf 123158188507292)) (node (lf 47834058006599) (lf 7969741127546529169444) (lf 47834058006599) (lf 47834058006599)) (lf 68726792429645) (lf 918820090991370268)) (node (node (lf 8707655931444491223180) (lf 7084369475098456277038) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 53331750412365) (lf 139104664330421) (lf 1008906378532118582))) (node (node (node (lf 13356032135) (lf 94568603549726) (lf 13356032135) (lf 13356032135)) (node (lf 135802102669463) (lf 972878684984377400) (lf 135802102669463) (lf 135802102669463)) (lf 136904298930377) (lf 3408159)) (node (node (lf 5838921751) (lf 105565330604086) (lf 5838921751) (lf 5838921751)) (node (lf 8389107757) (lf 6493992582353198022670) (lf 8389107757) (lf 8389107757)) (lf 1892581) (lf 3391869)) (node (node (lf 88859811084653856798556166) (lf 1116979577059868702) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57730333810761) (lf 9002803832771928522790) (lf 57730333810761) (lf 57730333810761)) (lf 139104127393965) (lf 864777994370547742)) (node (node (lf 855780697969082534) (lf 9298023803242437673012) (lf 855780697969082534) (lf 855780697969082534)) (lf 1728595) (lf 16577880279) (lf 1008911880586788928))) (node (node (node (lf 13624254603) (lf 12080021544) (lf 13624254603) (lf 13624254603)) (node (lf 4362543159) (lf 7674521149379438624776) (lf 4362543159) (lf 4362543159)) (lf 1827027) (lf 3424567)) (node (node (lf 5973155849) (lf 131954281152576) (lf 5973155849) (lf 5973155849)) (node (lf 4228309039) (lf 6789194534027151147028) (lf 4228309039) (lf 4228309039)) (lf 1941733) (lf 12886237248)) (node (node (lf 31339370061861) (lf 8855301933377975222302) (lf 31339370061861) (lf 31339370061861)) (node (lf 13758980235) (lf 7674737348549831868472) (lf 13758980235) (lf 13758980235)) (lf 62129722499121) (lf 116559171977256)) (node (node (lf 106114751783085) (lf 9150666024534118629430) (lf 106114751783085) (lf 106114751783085)) (lf 16443449557) (lf 136905641238713) (lf 1008918473160097859))) (node (node (node (lf 1171471) (lf 109962706092076) (lf 1171471) (lf 1171471)) (node (lf 105565532897460) (lf 7969786148149640167432) (lf 105565532897460) (lf 105565532897460)) (lf 15101305045) (lf 3391821)) (node (node (lf 85837127663780156267462668) (lf 138552156323916) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12953575601) (lf 6789194535126662774806) (lf 12953575601) (lf 12953575601)) (lf 132506789404873) (lf 16107044931)) (node (node (lf 26941055082509) (lf 954862082686615592) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306155323533) (lf 1062963868651585616) (lf 130306155323533) (lf 130306155323533)) (lf 2007157) (lf 1135002771931029550)) (node (node (lf 8929043885775664726162) (lf 1117024657037197390) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 135804250415303) (lf 1818814) (lf 1117009263874179139))))))
set_option maxRecDepth 524288 in
private def p17690 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x149c2694c31894230be17885fe984b0b4c6124c2d83ee0882615c461070930a626f83188c4318843484c278cbe1902612c4831839308e0a78b3c984318ec3484111893a02040884c1f8336138409c4407878a101a1cbc35b072d307629b85f498372ea41cb4c1989e60c9a607cc0f072d305e04c80fa87af0f5c2334c15863e0fe2609c0bf0469304632b820a81ff028407f4c0f97520442341c6830c7130361b08466981718d43174c0989b604d200ec4db0039301e25085fc97fb008409b44e789ce2ff22bcc57903fd301634a83f09807008c18a4c0189ce00a418d46b783ee1ada5ffc4d90a0d012e26684c10b4d00ae00c802b0095086e012821b17b12ff60148318880b13641a784048c93009c32444058046101234dc36b0d061a6a10ac21502712fee1ae851297f307dc1254bf78952049200ec01d026d2fd6347869c97b3139409c4bc789ce04da5cac11510a125262c484d28d8707dc10e43c78832246a0fec1fd078d1b060bd84d287d30fa418d46bb89ae13b42e885048d6f0bc415546b181ee1ab6254811c8d57120c2f746a58cda18ca0d9c1b312911a8e27685d90a1119ee22f84b882a7054c5978b1d02ae2c92324c3e9010d0c9601b832882d7128425c406386be018a093c3250cf61924093415382d62cac0a98b2082d7056c0b58b1a847b0bc411e403180620132350c2f917b119e61cf8bc681f703ac07d410981da0422087c0ed021d17b62f385ec81fb03ac07e40ff81d603fa07cc0eb01f104fe12a8b94822303b4088410d81da0432085c0ed0215049e093813e8ccb19e433246478cf2191a31dc6790c751a7e35686aa8c371a9430d46838d6e1a0a32bc6bb0cad19ae360866a8c331b0430c405b8d82016a33fc6c10cfd19b6361866c8cb71b0c32d44bd8d6212f222ac6a308a91a7634f84548d371a8422a466d8d361152335c69d08a90a5e33682968cd319ac14b46198cd20a5a000c6190001186e30d800097bb13342a04325805e0c925e0c4a117a92e9e24e8bc080c300e4030417d825a05f20a3c12b028d05160958144820b03c40824139825204e209ac129026904de0948136828704ac0a141ff825e07fa099c1290265091601d82448b8f0bc42e3440586fa0c5a1a6c3c50809069610882aa833f067c14e81a4849f0d341ff824e971f041c09144ef89be13ba019c033009919be1768b8e806b00d402646498cde19225c9c2ef050509160958245174d1a362798bdc8bab1b0434644f78baa2fd21f3cb9305f50f6e1f383da865b13dc196403d807a0ca234bc4550d2e1aec34f4beb97d61a325fac57509c62fd20cac1950555199e17c811a809f1b0c33382968037006c02744ef804613ba0ddc1bb055513be1c18316848716c426942418482090c155434989de0d2426c850896af009c5ab4bf587d2085c2d3462787c213643134bf389aa14125f8c2f50bfd2fbe31a863e97cf05ec1554627804e2f9a02dc62700b52fb622a869d17d71b0435484b0829304ac0a44be985ee129c2fe4be786a60c62206c4cd0b41102e205845f08192f961e2840897c715d427184d2849f13cc01b832c849b0934150824e97c3000c0624bdf8aea17542e442278b6e16e40064223844e0a6c1114bdd87fe0c9a065c457018f0bc42fe400d819600340634bdb8b720f625ecc26717af09d413889bc8b57023405745a58b56130c2d24bd5853217fa327c6b70c9d0f6e1ed84668b4715d42d14bd385da091a5acc08d01892d5e04680b480bb017403b4b558aea169a2a7cb5716b2153c5aa436d85ce0db232fc6bb0cbd0f1e1e3857c97a301740424bcf825a05dc00b432589d60c2419243fd804e02c2049c09307fa0f225e6cbcd117a16044594bcd8b06161448a468f8d761a3a5e5c01f063115de2bb84669793167c2f94bc786b611b41b34bc5894e01f617b85fe80f301e4002807c8b8f12942e385fc847b17ec11e81c4978703b417080bb02192f0607682e30102043a5dfc503076215ca2c6c59b0b1a134a226c4a117790db60ba81df03850da61b4844d06d92ef617585fe97770fd45dcc61d0c812ede24585f4816f17cc2fa857509ba134a059c1e30ad5015e0598007016d015602b800300a92ed62d885fd08be15f2318c6bb0c612ece17a860087cb136418943d985e217ea081c103015d06f61ec83e508cd020e254812080c301840de80829763048c242811a975f07dc12446bd89be0e0418d46b38d7a1aca1a3c34706552eb62738029062d0d2e1a584ef0655018e07a80628d730b9c183463d8d7218f25d5c3951753187c3214ba789ea052235cc6c30d4d029e05580a7002d1ad60ba81c28c531ae4314462b8d6a18aa32cc5750b4118863108658974b1a9c349c6c30d251a1e31a86a88c3f187c343464d8d82193230ec61d0d2d2e8e1628b989743195c35d8636973f075444b4b9d89f604c4595450d82ea06fa285c50b097e14325cdc12d025e0aaa5ccc17503412e5e14e81be972b0b640444b938ce618d6360863497230f041fa4b8f83ee05d416582aa971b03ac23e80fa8c47188c34983f493430b6c16c89a0811307cc11a408789c60c62005c0870016022233bc6210ced194e35b86528d7f1b0435f4b8b8ce22e26361863c8c8b1ab43224b87892a125c4b64b8581da125c16e810c93ff2e144fa839f13fd2e161d383ab13e1) (ReplayFast.packedGroup 6 0x954646413f84aa04fa66fc2b917b203ea66ec52b0a7a1192219c5b70865336e12c8234988b161462942078572026410380ee97430ae407d8ba1188914fe169853e98cf09ec1834be5890e319a5ecc0a117b110ce2198be499b314d42f74669817a0392104c2090cd133562458cd499af0b242f94cd58a7632762c885ee9293122c5db85f30a5214ec4a4420b814216141054c3b8b2617ba07ecc3b193a03f2661ccc30c6d317e16e82fa827f316c09f4c458142311262dcc5f05f503ee15c8477014203ea32bc2e118b5081e31b8657040d334e060849b046a309c08646b983c61ae25eccba1041500860d0819d00422f62668c013001201d25fec10117f9333e167859f090e17da4b9c2d905f515f62be80bf017625ca266c4cd098e1722666c2cd191202b45fe4ccb984e08ca275c1c309d606fa2d9c21d09ca04da2c5c1f70b2e162c2d94541898e1502664c2c30d71331e1678c3280df1234166806e982716bc6094cc58c82330e31880e497fb13945fe821c987f0bc461f44e5843a13941104cbf82e22992611c49b082a32fa605c645052d0386320863101c105f60be82aa831b32740c64b3d84be0bea0c3c171030d29de16181e9060d29962a381b882cf059c59e464f85d60c1a31cca7314ca059c53b418b8c72193c0c54bbb8b5e0f04595c49b177503a660580e8841f11dc1074a7194e22cac6118a8094e329c40ae81691635330623b82b3041f026c07d41958596123c1968c37042e083c0ca810494e3299c0a88a70971b0b9c0ef830689e313c428242c185822e3265fc3c1177532f62528bf08b7712242dd4cbb8a0a13b42fd4cb98cb618ca65bc1450bf518be2ea862e8477309c11d4cb583e202541124cb38b722fa2658c0bb046932262448c8883f307e410f4caf859e32a207cc06501f132b62ca832c995714dc61b4121978a0482654c535176d32460978c90994f07840ba82f5070200e427a850c994b09743ce4ca388ae30aa643c071190d32862d68be8993f06d4149823a80df02a40374c4d989a32763278638851b190c5c486450ca619c414641478076051a64dc5a10441326605280a9002d325e2d08222992b12745e149dd80ca3132154c2a7053a0aa4360495986f60d622bec9dd017a25620fdc1fb0af9324e0fd858b176932460fc801683732e9c17181b8990f123408249a380ca0412232c5c5190d0d7e001801f065e0d6201cc1bf0072070a0bec35d06be05f207ac45d08ca03d41c246c197361b04155414985b6268a01cc0390291268e16c89a28d6b0bd435a4c8f898612fc2e4420d85960832646cb8b05f5322e011831a841b067410682aa991302b40824c878b82134a0bcc17917f531be168807103412b063238ac098b7030424d810c8b770b2c0568071020916ce26985b3028209222d9c5b30b76134a055c48901552e5e1738b9698ab0af462d4c178b3231ba0c7c4e3031d2e462498b908217126c08540ef8572305a02dc0ef00b530e615e80fc957f0b3c55f4bc7857e30e209cc4db0271023e108808e87d3138c1f4402980522f1a624c2c918910cb62478c54807f00fc1964133805204ca07ec47b01f90f9e23d83e701f902ae31484e1027202ac0824c6f83ee02b46374c8588ea026c16080fa818f12840634c8389020ecc25c418f862612340c74b8581762e125ddcbbb02192f4624d80bd02192e5e0f18b97060d2e462088b9095830d6c2398454957f16542f8453f8a7e2eda2bcc4a902450e0617a85fa848716d4121422985260b6411482fa851b0b640e6817105f60a5c114c229036908e61b9838108cd08de11c828d046d023e047857887d3009c1f44a4f89da175c2844a3f957e2b040a78a4e947302f405f895a824f000c195402f805e049a275c03917a1049e2758126946b09e40064629804218a2505c4630bfd281e5038a39146a053c505462989c2066409b462581a628fa034c0690c521892640c205104e21e403388ae98ff0f7c2d340f581e203d4011807298fb03c4079811a98f7181443a4c7981e203cc08e4c7781e203cc08f4c758b1217ca638cc7118e621f40e788de98e707340ea888a98e321dc45181db112931be13c822098db13342a24c6b839a21fa634c463054a17f22d5c0270b55319e2c985f298cb131c2a24c6381e603125e4c0f101e612dc08e4a0988c60a942ff4a07940e052c0b08a08940f28cc0aa8a06821702f40854531890e0b3c5e440fd80ce03f2292c5250a62134a62dc39f08da019c07e868318b5318616a848f18aa17d42c48c5898bf197c33a4c5d88e2305a62dc46d18693166297852309a5163e2c7859d09a50a2626484bf0b4d063e2718649063201be03781048317063c144818a98af12242c98c5585aa17ca629c3c1082a0f4261bc48f186d313615881cd1899314617a8c4f8b6e071625285fc8383071415181c0989b05c40c64c4b89422fc2624c4830be9311e47681e3112d051627a8144988b161c1054c43859217d2104c657041131062528bbc981f138409b4b9d85c6151c24e835b0102303a32ac1d91739192e17080bb04710626027864b031106e632a81b8828700ec0a1413589c204d261fc5b90bf9197630c865d046519563228654987b04f40da4c3b82e2073c0c64c398a4211e42f64c3785aa17d261ac35b06d530ce2ca85f28a6717042e285278a66)) (q (ReplayFast.packedGroup 6 0x9245cd85bd18c518ae07882d51735028e31580a2848f091c67982489ac7336c3e586050f8d336e3068613103d144e0f98cda88c316d42d88c591875116e12a8cf4853b148c22d85ff08ae11842fa829d0a25116e14c82a30bea116c2894cef88ca0f62585c5c31ab12b9e12a8cee95ab0e841cb4a5f94be23b41d388e694bf0eb41d189068a431484440888b0a32223a06ac0d514be2c2c06c8ad481ab358c52a80d515cd358e06880cf150d1a7e34f86629ac321341cf884a9abf247c1cf89069abb330c16040898182096c2d782e101112eee2098bba9ab7179c23a866a97f705ec5fd4c8d974e073464645bf8b8616fc2694d238942348a2d5c5ab07d5356625285f89aaf0b74662ccc5021934f616785f299f32e245d34c23894217fa60dcc1b174d2d0623b80a11a7908be05e8c2280d308bc1158b4080b32c1c1168af680570164034802a98eb0b4c63a8cf90bea14ac2694d558b72031a6a9c43f0a06178a6a8cbe5053217ea2fbc3c109260fca1a6c49f069905a624b81690961143e011816d0636138c2fb405f8a1e017c1b04bff894a16dc2fc4b5787c22d5a00fc01f06292fe650482aa930313b45ff4931926209bc134898a926325f41398980925b24c44964be1800e2f825a4c68f0d012d0e25085f882cf14c42214163894e2ef20a9c2e502a5057e13b8bae82a709dc5fc415182a605440af816302962d0a0a8c151029a059a592c2eb0bf52c7658e8b2502aa29a20a8cb3702a22d226a2cc8d16b103f615e80fc95a3147462a4acf85863512103c09903e6081c568814b159d353e2eb8be881d3083c04d80e898a7027c2358c5283870bd40e14d4d85ee313a6a5c29d0c9d352604f8ca48d0f12c43438c5c8c7b18f42584d4785c634726a2c27d060d34ae13b8d2a9a870bac1554d418a6a30da622c477188934fe16985370be130761698c1c9a7b03ec61083d09a772d6405e8cc4837302040dc4c35874230d269cc537188534de28180529a6b0b243274d3385d6313a560c49d01da0f045608b589a630b540824b2383e6096c2d78cd294df2cb4591815514dd34be0fb827717470b941234b5383be2e8a557c48302d506165a98b27030a2aba696c4a508cd34ae161864e9a53122c2f94d278586349a5fac6370d1e0f3a5d2c4a1190525fe25f84c70a8524c604f8099126124b64bf809b12591fb600f80868ef31fb43a780810ef1047e2fa8c370906047a200c3c117ea314a10acba5096100960128214807b100401e46858d0a18ec61c4d2784fa1ae2290cd27124e148447d4d278a3a146c47f45d18ba2168a027c2dd055e07cc17d804f0ce1349604d8cc3041d32fe0408cbe98670b3c2418c329a470bac2fe4ca581762f0c12c8cc48ec31d8465287be9a4316f406146978d2e0fea0c5c1310315152e16485f089d313a42a54beb88d6124c5f58c529a3f12140824d1d81de2fbc5e84ccf859232a264cc47108d620c46678c99106e347441c8ced0c2a20aa68ec4711932183c41b4c9988e2333c2358831193214d461d883908d2310c309882a97f714a45fd4c1b8102306a532c08114c9346e21b811c99f30b4c67c4d1982f62fea60bc2cd182d317615c8c5c87cf0af41f34d1788321eea535ca6b163d345610f86490439092e14c824a96b30b745e8403b80762d62590cb21108105b61c1816c9a270b3c2fb407785420a6410f40118022001c03b419d82520672684c48f0bed333e2378471107532261668c88968f29ac5a34c9988e211b44174c8b8a6e333a0cec12d0339278e236846b13c52d1e5a38a7f02ca2ca2636c46d08d623d2206c4dd081a151226dc4d709b6087a632c4d906312c7e5948b3b029e29fa53ac4c318d908861668c910442087c0948c9894d72c7c53a814b14d52c7e0b08155163d2de65d6822296df12fc6324b219126195c44f43dd88de11b447f43c7885a0f1a1ebc3dd07ad2a5e43288d303a2225a536cb6f16f20cf454b463989be0c4a0b6c4df191505a631e810c82b729b40ad8b2102a205a431c415b94da05b40ad8638964329a40ae8b1c94db29b4590814d02ca18e2590cb43029e2a22536cb2f16420564536497b9a12211a43bc87712f5341e237846d13d1326e5c48bc292f722546838c9b12f5132626484bf0b413446216842512e1342641f81cd108127b6216842513d92c0e59d822b1605326e0e5886295c3343c53f80d915c11396110857509ca326a501c419085a109450148779a1221dc0eb885c9a1f2d1c53d80db15bd343624983f09a17099445f4d09839a074442d4d07839621f2027c2e301da013a61dc4871875062e033851d031630e2682c2990bf903f6033851d01f9340e09e8af69a030b8c5e84cff890e16342f94cdf883e02f46628bd08363161466f404f9712196c0278109036208ca67ec5ad0bf1339624780b684830b84672406180c2090267dcc4f019104fe16c813e800b0014001808484a304bc00a800f018a094267cc53d0b2217c265dc2eb059232ec26b84d50be133de27d8b2e99eb07cc669c2e119a503fe15c847701fd321e1688c868437041410d819a81c303840864cf38b7a0312678c2c918cf0b946334cef83e6337a676c2c917c933ae2bf85e299d306a41194ce7813e314a672c6410cbe32c2671c171056e1862637c53918dd32c60f98259196131d61698c7499c3) (ReplayFast.packedGroup 6 0x309414182ed03cd0efe17782a50c560c145c9812285df0a94315867b060a048c1778cad04fd0a9618282a50cf60492152c3050dbe1c0412782a503ce184c62586f8854b0a94379424f8e020efc36f41a99ac6093c3df414b825604a458e814b035105160a285f88f0311e41ad84548ee707845cc476f85aa34223b1c4a108fe14242828433887210ca3afc4d90a120d3c1a5437986f20dbc1ea84668193001c00180c88ebb180c4c445f788c235422c5c2790b15052e0e4814a8ba310442fb440785c2101a296c0a11889073e0e78cbe869711fc1a544d7858a2e320afc2e502bd0dde26b85d085530a8c154405f86ee017a0bcc52d02f11d6e16f8c9e84530a1c114421b85a2086a39ac2cd17f9162e176858a827f0abc09f473184ca304a0cac0f103291c8e1708cb08e2f12945d98bfb0b7d1c4e25285bf0bf909460958250833b0b4c0ce40af8f6e1f2c262812b09a204a421f83570f8e16842c080ae8e1f1dcc04087b286030bd415541618f420c043c9414b825604a458e814b02c229ca386c2dd19c2195a384c6150c221be433d8700833b14dc0ce41bf825604b40df46f3825a04a4169853703451bbe61b82a4840f0bfc103469b825604a45528aab029a2ab2102c67b090613142688535040a31fc2f7468181322a8233dcc3300e906fe17a81be8c4b171c14145a9898a002400a84d1025202c464b45438532313a267c3c1168112d617c8360887b125c5e1440b839a0bea13dc0f304f5101e0608bba877f184437e436b891633621a6c2dd05b21ce21a5c49f086212e21a3c4291a490cae2ed8be88603182c3d342fd85fa207c308881a85fb181c305881685d30b3468f427b85ee2e6a127ccdb101e181c409414985f6184c0a44231891e34c2034c6090f850166127806900b22bfa034c23100d22cda127cb4d00d22c1a0acc2eb02b101461aa8009001e0142123c13d15f1081e096812f17f1035e06b881f0f2216144004203825604a45a340d781ae1e242c0878c82b328240ac8b9a815f29bc0578b3f029e2a0a0acc0c505861b3c18086d9025204ac09681bf0da21b5409881cb14ce2c740ac8b1a835329ec0a78b3681af160c2c387fc818b0024007804c815f05840a58a7880eb04b409781a900ea0c1418182ff01ad01d636c80c5001206a408c8075001e02bc12982fd060209ec02686c704061d8c3af82e90eb9080e095812d025e04a450382aa815f005400480af001e013410387230e1a091c10142078012003c02680990d9e080e095812904da2c7456f814b15b9031600a800903520464057811700ea04ac007812f0656031436c824f0e121d5c3a5847d0406081c39c827b1745081e0958259017e081c3984203860a0c0c1a382030e71093e08b832b02321c1437986c708fa3474170824e81af035c1554347825604bc5d1432b887611fc24f834d068e12e20d4c1a91a9a06a421b849f00ea1314007801509a22ec419585a9097235542db80c30bc60d2c205432b8352127c5d8843702360d3425c83c501e2127c26784cb001e004c19583af18190d3621b849f001e00542038d2106990d1e265800f068d06a636c86df00ea0d8408a87050942355413482bb0bce1bcc36586db01da0b745e880bd03e618fc3208b890c32197c3388bf104660bec0d486d486c32f1408d42e983e62e82124c47f087612e2123c09b013e1c4a03ac075087e002421d84c5063101d603a8c57186e0cb416a80f10db2120c0048015016a045408c81050dde1b7c365857f09062abc134809f055e019428a84cf00260e6c25a837f06c2119c1df80ed0dce1bac239835b093a0dac34d8681052a304203ac6d90012005405782e9048e1b1c37782b9020e04b409780a100ea286c08d82c91a8501d615281070906083c21384150c662e2408d82c918921bcc24f84b900ea09243e840758236133c262812d02520ebc1da8543033601d417f80d71735092624e8ba717861b5436d827b0491091e241859307d6091c33d42e9802a00240578483098a1b2c25184b9048e0c6c2628009075e0c62123c2e9048d0c5e1d784b8848f120c26280090b260fac123845f062e10ce1da84b885d30dec61d42a58012004c039853f19a1093e6aa86da848f133c2628be518760b4c2a142058906320c1d98535185501d6004812d0252004c08d8075060a066a101c0d717360bdc08d85bd040a080c00a80d7025604b4007812f05560ba417380c30e6a1dbc05d8af9027a1d6a116c2eb173508161028203002a035c095812d001e04bc15582f705ea030c384870f01762be409e870c840b04b406b812f002a00242de80af04060264155812b15ba003c17b80c315a602ec05f8231040a1d2a115c4a5086508162db8ae8840709642de82630eb5035e0958009001e005407980f10b7a02bc12380c301ae080c39a87130176288c5108a15045a036406e809b146228145158789049e2f242eb843d144a289c51783350f05080e00a800f01e6091c061812b0252080c51d8a37144628641188205148629042e98624840704ac09482a5040628741158a32854b285c1158a1481af005400780f3048e030c00480f10b7a02bc39c87170f02026450c8a1501ae02f450d8d1b0f31091e15280f30256003c00a812f048d16f60048015025e04a410f821d0b3202c2124c12b001e005409782ed17a6))) (q (q (ReplayFast.packedGroup 6 0x171c3ca41c78afe354a0dfc5e701da0c3418584790cda19f41b28519089a1f120d4c60b0dfd0676240831683270c3418480c107e61a64323865682c316bc17080c11655056621c8435087e103c0b085d502b2126c0a886990c8e308c16b8bd082b3103c18687f7100e0564405858108ea0f320acc15908e611dc3ee872705aa04643de8ca90c2220120b0c43502c2127424d87ea82c31a5431f840f02a22f0c618879a82b3103c18683cd079e15fc04d832d0e4d05461868309017a0fca0a7c49d01020c24185839b072a1a243238ba68297322405682cd199a064c10e412f91c21814471412d91ba248c3038920825703bc65c851282530c2c186866a8243120c09085f50bde0a6416784e316aa301a090c37b0c71040e0818099013e24ea081c93501362702004c0090bed0386004871281b7002438b40d7801233ba069c0090b7d03360048c74818b002423040c3801233fa05bc00919c902d60048cdc816300244a440af8012162a053c00908c9022e0048532810b0024121407b8012149a03ac00918c101ce0048c5880d3002429240598012163a029c009014d01460048be2803700242c64017801202da009c00909a5003e00b800980260024384800f0df900565e2812280270bfc36f400f818a01cc004819d02b21b3c0958129140e1b7c007827114e2052c00a867b0a06178437c86e30856004a00ac12d050a0a0c16786b680271b3c039812b02522c7a007c07302b21b3c36f81d70da100260398121010a002436786df03a21b52004c009001e004c312400f801e004e5ff8008801f01cc09586cf025205440048059099606a43af80b48013005402c8009050a084c1418a090519002600a825300a6002403a8279001e1d2c40487e90f321eec15a849d05c20bec5c58bc2801f0054029800900ea28d402c827904a6025400784b5069a02b400982b505f619c433a8b890c622d6439c8747017e105407240138eae200420a8d3a801f1b3c039812b02521ecc39e8793093a0b840608af115ee053c0704009801e1b3c039812b001204a4009804d14e1004e034805300b21b3c039812b001e04a4009850300360bb40df808b147e1de4028860d0e1d01463be80810fe50056265800f065e014c02c86cf00e604ac094815101620144061801500d2094428180d300f50056367807309961314095800f002a04a40578507087e35540668161160609743dd83ef15e2053457b40af8d9e140c138807b8f561ecc18f87ba80a301cc09586cf02520544028814a80a701643678073025604a40578151018601ec03482f71a9e313c281805281a70bcc36740b18d9e01cc0958129164e2ce40a68b4480a71b3c0398009001e014c0a5820304e208b203dc0af00b2030c06984a300ea002400a8115040a081c05882cb0876320c03d40d38d9e01cc004800f1aaa01340b082630295030e039812b0d9e04a40a884cb098a06a43b180b58012005411080b4815f0164004801504f6084c0814059801e005402c80af04a2030c14c8cfa81870944007801504f6030a03dc6cf00e60024009807b038e1a6a057c0590d9e01cc26584c5025604a40d480af02a2034c06d876301ae10cc59640d38d9e01cc095812902a2036c11140af850608fc06340598d9e01cc095812900b20314538405980e604ac09480d3025e02bc2ee85d70446093402c80750f2613443d340af825e1b3c03984cb098a04a40d4850901b61d8c1ab8223015e1a840a5412f8d9e01cc26584c5025e04a42b285e1035214243b180af050a12d4166822481a71b3c039812b0252034c5948b3b029e014453f40d38d9e01cc0958009001e04a40698ad915b6053c0a68a5115be159457185cd03de176469b83be83df132c26281a903de14243e384a1076a12d424284b88acb177c06d44d18c1a1e7206dc4cb098a134406d44338d9e01cc0958b3f029a2d2a069c07300a2034a06dc1a90ec61682069c0d301b629621dfc12f025201a403a84a11a0a0892128c2f104a10bfe039812182b20b1409042fd859e169a179c25d0ec218343d342ef827a02ec55b42ed8e7a1d5c306874e84a3171c2dc8cb304a10afe157870c849f019c6268c38845b345c3df41c78eca1c6c03387ae80e701cc042c12d02560bd40e3800f00262f140424121941208b2039c121089a01ca090c12103d901ce127812100e601a637c82bf0c1a01a215fc7cb0c2a206a146c2f1173507be17e87c30f96180c3e34121851a079409082f1057e12d436f412180e60bb409081ef0e0904860e4807305da1b3c10287050daa0d3415a827105f619c45c4812085db0a340f286de857f03c41688b9a8243048436542a588fe10ca110c4c50012003c26880130b4208842d4428d80e61c1436886d50bce0afc12786df0c1a181c37c8701040a355436586eb0db603b4040828d174d093e17f8303141608b2103c5bd00e9081608a84b483df183437c4121974e1baa039c6cf00e6048424182a502560024007812903de17d42b2804d02b507be0398207024219ec127412180e6081c0908c77024607b41798b9a824301cc096812f02420bfc5fc412180e631dc5cd82ed024501ce15286cf001204a4009830305a60b3c16a86df03de1b4403986d90d8e099c0988aa700ce1b9c102812085db0bcc0f386f30a6e1bba152c305054a18ac177824f077e) (ReplayFast.packedGroup 6 0x1c9c1e28d3304561c740a8860d0e5d05462438593198e16aa062c0b9018a05420c7c7eb08221f9a0a8c07d07260efc5e283cf024504a616a8151031e04a4118439398820bfe03e8014818b0bfc05c80c518ae0e4a1b3c9a306cd0e4e20c8392818b02e417f80c48847202c20b8820818b10b420c8821018a201a1e7c425083234cc3fb42ff81720f3c216841908461d543a68d330b6e0bfa211c113017210b4211860d0f91108e08980b908320bdc627860d0f790fc617b8c4f0fd50f3e083860500fa048c38184191a661bd21e6cba70ee90efe1df880708461fda1dfc41708221ffa1a6c6f508221bc218dc74d08221d220b6c30d08d60f3a0a8c0270c9230a43b741498c5e0392094c16d0edd02e618d80b900fa0efc094834d102a200c03e8c410f8220440a486111019052603e8c410f82129416a830d195232ac1f78bf102a21da419685c70ff21dec158857f0f3e07341e682610d2219dc0a4434d81720c6c1df8129069a0fc44108c41094a1f2430a8819186e148c297840981a617e21f8c34d01720c6c1df812907e21c1c062cc4107de03121f8c0b906360efc0948707069a1294309831b061a0cb46208bc50afe1ee439f8bf108d60f343ba868b17122e9c3da43ef986e0cb42918b0b00350d3605c86f4825304a4403807d0c0a200a094c2cb069a125c2f3846f01da04a431f86050b8e2f0c3d2434d85960d3430287c902261d521dfc0b917fe1bd21cec80b1a661f321c9cbff10150d3603e860d0df50cbe184830b092a0e4a18dc0b900fa1ca4393872106361c7430686150c261cbc395872d094a2fc42db8c4f0e222fa414c870b19521c7c1cf8158863702e4620872685ff18345f4873e82a301f40a887f908e61f7a0a8c46b08da1f6a062c31b0c2a184c40c40b9817202f4062815105fe1c720a8c0b9017a031438580bf0e320b2c65986130e5903160a882cb0172031405e832e86971a4c6508d0c818b02f41a640b98596054405c80c506960d3608986cc869705441a582ca845308a411a434b81720314197c32f05aa1b843098bc50e922f943aa432f8e0e183437040c581721c9417f871d0c1a1cbc38586150c262fa439580c50e590bfe0b1870a81730c24186849307e61a6432380ed0442043414880b908da11bc17f87250e3a1c7c3978ccf19da1cac307872c85ff1bc417f87cd0f620b545f28ca906371f2430787c4862f0e9c3da42ff858e1ba43838ca919da1bfc307870285830b54247850f0462009c1f4831b09be1dba13dc7ad0faa1f3c66787d682a30544364827b05821b34165860d02261b82165c07d0df50b065e28758851b04f411b427b84f611ac249830d065a2f142bf83cd0baa1aa42588745074e0e7c3a98d410e8509ee03e8bc50ea1054603e830d061603b424d80bd02a21a6430e8647021a0a4434e846b0df5071e186830b038d093618683090595071e239836716920f3a0acc2e30351053e160847d0d4901f603e814e81730c34184815880fb02e4372807d085e071c17f86fe838f071c1a68ba50dd1071e0e3824d022a1bb403e830d061210c436486f5056609cc24c8be9189616b436b83f105b61a6433b82fb0c0e07343838c250da5071e0e3824d849a01f41a6874304f6181c3ac8bc1195109ee126807d0c221d4a126c07d051a093410987210c0e1fd461b85350c221fba126c28d00fa1274109842f049a184437f424d84f60ecc1a586f1049a32a416a82cf0e2a027c65285c70e310936126807c85ff184403e421381ee084a146c34d0dd1075e11087f703ae0bfa03ec07d081e0a34381843b038d0a3603e828d086e1c0a146c07d081e0a3203ec07d062e0d342518c830dd10c5e03e834d01721b9437486cd1906127c18b86f480fb1bfc3818d550dba0cbc36684a300f90cbe16c80b90dca1bb41d28c4b065d0d365e284a117e202e41a6435798322d0a1a6c6e505e61b3437686d7073a06a2116c22d0e810cbe37681a90dad0c5e20e8220838f04540e342ff84421c9a179c2db05ba1cca176c5ad07e10b2e0948c04840b0814385428d8d9a09ee11086f484a3202c1108758849b181c3834243865a30dc26e852301a62d0a0e3c1c70d9108b63bb81a90fa5088624d815117722d62109c1070ccd081e2d68cd2835302040d4420583ae1d2205ccbc50171080e2d6813f817e04fa0f7c5851681075e18681be838f0c3437881bf88ee026c5fa8cc082b304a434a83f2817302e4366414f889a1b8205cc0b902b22abc376814f18961b5a0d4c309061612745d5810e817302e41da83af0e0e06a43f0860b089a1ec20d4c0b9076a0e6c38381a9093a1bb20d4c1a9037d02e638381590172071c23f816a838f179c076830d0616075c0e387f70e4e11d464286330cda12743f541c78bce03b4186830b093602f40f7872508fa080c33682050ffe18cc1708d55038d07be24d80ed061a0c2c20a8d5b03dd075e242816a8173056424f84b9090a11a422c834b07da1c1c05c8207093a1c843f387f103ae026c214826501763572103c5e701da0c34185866d08aa18cc3238bc30b8e071e38c8c850f2d02e624f87070bce05641868d33189e16dc16b84090172081424e87b50e421f9c660809b0c6e1a3c30583d3038e1fba102c0ed061a0c2c22a86470219080e076830d0616126c20f866b03df1a540a841d78fd6)) (q (ReplayFast.packedGroup 6 0x16d45a141938c7e190430c865f19d1063e0a8889f016a03ec2428bc5183a14fc428891911ee240c061c49d0185056607588db016a12845f8889f02b20744436415981f602d46aa88c9022a214405d800d09422fc444f886d028a340a0a8cc4b0169028605082fa829f03ac05a84a117e2079a07dc36101d7113405ac0b50135030e2a38081174e2ea456a40b58186247448b832d186e137405a8887195614ac48c86150c1e236c48d80e185d602142fd40b58186247461b832d09ba2f144288917016a236c16e86130c2a0ac448d8919195a2f6c29188b51192021412a83811206323444f40b5922e030c48e8bc510a2125c61b832d09ba240c070891b0c1e2464667852311ee03ac06b80b481d70e7c2368b890d4e0f1c25840e18186247448b8bc510a2125c16a8be5195a243445a8425013e32945ed88c881872f1448b860d11b6181448d86091232240c24a811d12060bac163811310a221b4070889f00160b8c04080c3110e079463388c9001a32dc17740e182262144693838117b622d42d688c9018b09045e140c3974e02040b881cb0c86194c0da8bdb027a2322003c007079102860508670816b2f0c46440a197122e9c481407b82ea0bd40f083810a1a13ac2bd84f500f61dca04dcbc5023901f6252848717aa17d2004c09b05fe002416580b500fa0bac0b18b2501c2035c2d680a10c1e1d4c40280c50f4502863aa8807018a1e9203ec0a105fe0024165807d199e2ef422b8d391886145406187e30fe231543b640c385fe2c9405a80a105922ef422b801709e613b462185151a7216b4248809b05d60384667807d059611c4075830901f6105c12680c314920e6c2e78571060a28f207dc2cb00fa1d9c3ee8c550fd5030e1658417031d02d605082ff00120b2c03e80c3177a2c9422b84a5099a310c05a85150a5203ec30787e30fe22b443b640fb859601f43f087ef18aa1daa061c29d01431c1c16586050bce02840a8849505fe002403e847101d62ef459284a50b5a0efc126880681430b2c00480a10c0a1c0a050c2ff03522ef425281510a9a0be400482cb1042108c050839f0746064c187827a81370b2c04d842d0596026c25784c1097e0bfc004807d08e20c2c07d82c901861ffc0a7854b0a2a14f429d876d03ae1f8a0a7c07d059611c42bf805904561e3a07dc2cb013612ac20784c1097e0bfc00488210bce053c04a8bbd164a117c22b84a5077e01441f5409b801201f4165847101d60c3418580fb0136054424a80a11042179c5f640a18596054424a807d08e20c341848605178a1d640ac84b10efe1a9c1c08bf10d2616b42528d0d1015026e04d82ff0a5e0854621409b898212fc17f800903520b24061820f0ffe026c2a5805901421e3a04dc4c1035212fc17f82c90186002410787ff01f601f429e853b0eda1f8c033809b038d083e0d482ff041e335c10ac4571779083e26081a9097e0bfc16480c30596183c3fd805901421e2a0d4c2cb03521814307881c8353002416588210c12206207dc0fb0dd905463fa8009059618143f840fb85960e9c1cf815101f606a4302870683530024381419380120b2c3f286050fc503ee26084bf05fe01f418682c9199e03ec061857f00b21f6c5a0878482a30bfc00482cb10321f84302881d0592122c29d85f481f714bc2a540b9890e006c2f7400981f6002405c8d33189e054416b82f503261dd40d487b481731bd407d80090596182417f80b90e0e33b41a640b985fe0b2c05c83ab074e1fd467687d90fce122c0508cc70f0d02e617f80b9031e08162d68b2483af1a141b24193862e0b2a0c7c07d059611c41868309042a343205cc0b9059505466998d4d0e7d002607d82cb001202e62498497092a0fc439f8d330e9900260a881d701f62f14102818f0522179c07d83ed1a660e7400480b90f71063e2e580fb03ae05445e282050bce185c36286b30596063c37a81930e7e1d64676816d06361d24050873683270b2c25d81930cae0314257864302b2187c274832e831f0b2c3da87eb0e8a1fd40c98ced031d081603e82cb08e203ac186830b08aa191c1028d33189e1cfc3da82f50799081603e80eb059611c4185830d08aa191c37a86570d9905460eb80fb00fa0b2c23880eb061a0c2418587c51a66201424982050b5a02fc0a883fb103a1a5467686350cd61fec145820e818b0b2c249830d06120312102c0fb164a1f120ebcbdb0db903ee07d82d905ba075c5e2873a83af32cc2dc838105e503ee16586150c1a075a05ccc4f05ea0a646a685b700fa0b2c238816d1952081405080fb081e12bc2108637045a1a3c2818ceb0171081616587870e6e1dc43c2839f035105b66638abf08ae14bc29180850bf10286165807d01f6028431b868f02d9075e1658bff03ae0814110880b04be10643d48cb304a1088603e82cb08e203ac1868309040a202c20c849304a22fa465985ad0f52343412680bf0d320a543328234840b0b2c03e830d0612002429888050f1610641108c5d0ea60d2c31941d7859601f407b834d03ae2f14102414f80fa03ac186830b029d0f3e24385ef072714ec29480d6845702e4348863b01f506c60f9825b0361054603e847d0bce03ac186830906161a5a05cc07d061a02841e9407d80fa02e437d40c58182195c5dc83fa8173031405c840f084a10b420c87250e5a) (ReplayFast.packedGroup 6 0x2e245e188cc831707640c540839882020a216c90b0c0a2422215c83b0c0a20e220bc88d0c0a223a1f7c0bb04ca33121cec39d13f2183c4fb439d8c1218144fa418d9872019c0c64397884a35221a5c26305190bfe27f857083ff18541ce402585a20092015c5e70f01006600c802a8343157c0d0401183fe0042070c4c701c1052e153814a849b04bc05041fb83be3322027c255009d06de20c8bea816f0b5405b408381060bfc30981b717fe27c20dbcbff05fe184c041834b12d226c425285c70102274412681d1131d016614e805881070bfc041839f072e2ffc041839f06960bfc25684af0c2627fc4b689b30b8e275412f80bb170a355c31f80950c6a19340db893d195630dc118899d0a2a27720dbc2b31a4a026461c81b713f50166167815100b211642f8852f00e6034c0fd434b9a9a0d2c17f861311f90e5e306890a86973534041839f05fe184c48441b7933a322c4e141b5836e0e340da42ff8982020a0a8c2cf00b217ca041c08302a2184c30682ff17fe26e217fcbff0b8e054430a861301062f144a589b1136e269416e846d017626cc0b48425136a121c03e83ef183a14544998c55133505460418bc5134e251c0a88bff0865054623685c7133e0b8405d8169084a10b44d489ad01f7150c5f24083978a020c07d860d10b22ffc2e384a50c1a184c4fc89e10696280424b8bc30c82197c321861f017602042fc824d072e16b426540fb8c2a184c5ff80fb02a201f429882ff0a5e115217fc4970b8e12944ef89c519fa03120a8c0fb0b8e129416d841702a2109417f89f313b22e9c04085f904be02ec3218641049a16b430f865f098a08da0a8c49702d212c405d86a719f2275207dcbff12ea25a42368b8701f6344424383ef00fa30744958515049e250a07dc5c712b6097c25880fb12e20fbc298892b0d0e254207dc2db0d521abc31a8677198224ac65589430562102a041cbff0106341c5e2845f08c20b8c2e38bf701f602ec0b4842d13da27ac24b85c701f62f0c320865f0c7e19fc25285f90b5a1c8c2158c8900ca19e207dc9cd0c0a272a041cbff0b8e020c17180fb09a2279c4e3842d017611c40b440fb8b8e020c1718bc508da05441968c3709ba140422a89ef119a10b407d45018c1e030c4f541518b8e125c280842d13da272c49c8531178605444de450188da171c171849702d212c405d86a717121402041cbc517fe2584307895f0106141e1968c3709ba1152238c47113c60fbc49b450192aa2e9c4e444e98c2618544db44d789ae26b2270c60913c9135e30789aa89a70b3c2ce85f089a3279430789e6899706bc11b44c5835e0e5a260c8d5073e235a25ec4770102181448544bb919e181446844ab914a18144534477914a0204484446998f621ca232c8570c0a2162211c42501f504be620812e87bb31b467683dc804b321c0388024872f12541cb420d858a0834183441788da11ac4f940df83be05d41628c1f16a503765708d0f01be037452843f18a9e06845bd855516fd06862a8855916f9066e162817503be135c012c19b004a0684270819a825f108c20b85c7025e14dc69f8cab00fa15fc1f8846511c220ac45f88d9036306c445544658c26244c467883915ce22ea097c12f0c261834494446193d218144f3445f92c218144b14455853a034c6ac4433935e18144d6442b937a18144df442397fe108c46f860f11c1108e30986151249108606188d6882f12a41fdcd4d02450fc669f829d161601621f5c5970a02179218dc8ad074622c2184cbcd0636244a007c30900da003a1e9c4e71852068a1e8c3d1074e0e7c47d43d1920e0eac47943cd892e12544264301912a2e9c46b429582ea0c02133c267052a217a133c26704ba22a21dfc2731a150e7630689f6869b125c4b2434b84be2782197c8f5073e240218dc9290b0e22ea18bc60710b10c26184800e861b0154020430b8b020f42184cbcf00c50bfe216842513f50bce41b860f107108ce09e823285df0bbc494860f124d0bbe304860512490b2e42b860f10a90aae15589790c1e25da155c6090c0a25d214ac25510c10a2e2d680c48437123c66b81df02ea086a008c48f002107a60f48cf08437123c10d427b85a62f92126ccfd014507fe14e8bf108ae0e042da85b1011e01cc64e408f810a0e02008c25105ea0b540788cad049a0cb461b85890b2225fc3608bdb011e07fc0088230849b0b5412680b084a30334126c5b50701090604f80e4845b14f429580128457151c56a422989862f72110c20f0429065e09e82050eb506460c881970555028e16e825f0176042432186411712194c32f86710451002602a815a8003028c0004007800e0c62000c0090001085600484bc841f002430d418f876a063a075c1e501d5075e0f2864e838f12041d7818f887e05aa0acc1e5159d05465f78c5c829f12744fe40fb817605a2075c539177d02d62b38c368077054c01d815e814302d4625889f0142221c07d80eb11b503ee07d891b016a181c308891d184a2462050c0fb123602d40a788330232236c16d82b1039a2f144288c3111920984050414f816a03ac46d8bc1016a03ec48d8607123a120c3088919195217d447b8515049d03ee05a8d55119203ac46d82d901f6054444f81590392053c0c7891d056a21b4481825d05f619c45c48ba71729053e0a781588353)))) (q (q (q (ReplayFast.packedGroup 6 0x20446b440b8102241a1eec1cf12010f3e43e81cf11ad0e9e42a83a710990eae1c385d082bb05744484291878202f4212846b092e03b41d384b102d21a9c354829117121a4c33583ab021505de667819682bb05dc0eb8bc5079e21041ee846f04fa0b0c1758d3317b6193c0068cb70142106405e88930a9a10f4170864102d218c444d885d0746098c6238af901ce140c0ae8b0e879f0f3c0bb43dd879e182445143cf835a229a0bbc177079e065c66784aa879f228c30788a482ef05dc27484d682ef0b0465784330c2605da1e2c27d14ed0eae1c785d082ef18344dc406382ee018a188c3a7121506b62ca832d076d06ae1888440821303b405d8193021206b40d5865c873b0b746a2411185c604421bbc3770b4613742b54135826a30242b54347809229a214ac1f3027a195c0608cca83fb2a645368339151d023604683fc834718e40d141c1870207f427a81c0817314d414e8ca901720a642fd84ed0ad1063615e818c80a3328c02885fc80370a7414a801a813302640728347065d0e4e4bf8bf282bf09dc0fb84db0a0a13c4276815e86db106c60a434f878a34b21a3c34f0c5908ee060823b0cad0c8605d8265068d0ae622583f2829f0e4c0a7420b8a5a1884105414f9a320f3c2cd80d681b7053c29d80da829f122c689859d01b502c624d814e80270bd466a82b901620a6c1908bfb00250c862c48bb48573131c04740a78a5214ec05342278ce2114464d41fd853a0e045f88457002d006e14e80b9003614bc0fe807280b32c2c02c40cb853a0c8406585c5044d082e15c820a81ff0ae407f858517b10d9607f8c210a5908ae040822a869b07c4669425184a2115c5f8430b83b60f9a0fec0a703f907be1e0841303dd0b161e0830a80730e042da803884bb0c7c580420d85b60744106402b8c8e00aa106c25d05f5037e1b684eb01bd01ee162807a804305d417381e5058a34e429b8d3f08ba0834010432388f614740338c390d0630d206fc00501bd068e60081a283ff0b041db807f0106102c1b281ff073a044c191843d17121a9c24b80a107a210641ee84b08647259c304896a8583075c0cbc3b700fe020c08980a1032e12b411e83230a620b02191c84b118623f459188ae832f01fc1db811301060284175840b069a0eac6938acf039201fc425846d00fe0c8c32b86430c82194c32f88f310ce2264040819688db01fc461434d915e0d34461884b085b0814062440b80fe2f6c1d541ff83fe11c21fac25f03a2316c1a543e98ca2197c1a543bb85c233121dbcbc50d590eae47e860511fd0e7e136832e86cb273c30489d2865f0cbc077434f8896188a191c0bf017a255a190c29d02a20a5625f80d6844f1704053807309a5088619083230441070e0f181c283b30ac416d840a80ff2f1403f86ad03b215e404180a108320f4425483bb065a0d3c42a8b2506ca2f6c11385d3052a21121b2c60f10ad0d3e04180a1083211b45de849107a212c4354867f0d4e1a4c61b8515017a2c942d683f508a60d920ecc07f03b20d3c3048858869f21540ecc46d010607641d586090142106405e816905c20d3c5ed88d0869f1824307892883b312a46af80830142106424b846d096207645ed82ee851b098c320865f05190cbe04c8cc283af12a400a407f978a01fa0d9c8bd0c0a22ea0b3c2c503ad01fe25481230d5a0b1c03f8cab053a123c19681670702078c00b84f50382001402e83e90461059e356848f053a12a404180a10832002c197834f02ce13040a8800d108a02fc5928b17157a13cc27a8b1315fa0e440d9434f865e1ab42568083014211b411e88450832124c42b8843108235840f982df09621a7c398432f8d5a12b404180a108da02f41a78531098214cc1cf832f1212101c462434f817a12b4236823d0a660e7c45882a992122c8c462423d986e14bc14e80d680ff1ab416380f10106028403f823d0702349c0f1807b0d7234ac64784cd0a8a02cc2b7834f0d4508f61758519047a11945ed827d001a32dc123c8451082091c41e423d8a320bac236852717b609f40068cb70a660e7c462889b048e21a203fc4a905d6144c1c081e300fe08f4232407f8d5a0b1c35c81e3070212a404180a105d601fc11ec3b717b616c42da82a9007101fe0f18419092611b421684b10d4e2e24085807f047a0a02289c5250106028420c849308da150c2328bdb0a261a9c32d88451086210441e81f30465150e2928083014211b42938bdb0a660e7c4588869118a226c0f98657184e08ca299c419092612c40b486a705c62e245904527883211b4216816905c612aa292c0830142146605e80bf0a322f6c4224519817a1192289cd61096110b61cf842c82cf05b40b34511817e143e09e8afc830f072c0c341c3838608f46a5424784c6091a286c0bf0b5e144a284c58719cd140612f823689c3075449344df899a0e02268cbdb194d0a5605f8b1480f701ec14a44c5817e02f442244c1865a167461b80f105861adc28880d6895b30dc2478cd709ba038403a4241817e0902119c2df046512562c28ce68553137c154423384c608ca0dbc09f036d0ede0f183b6890f1064334434d892a0d32238c4e113d111864b3860f12d1117e26f807c8483096412043b78ade02cc28183b6810732f40414459891e30dc4bf815088ab24c41368bd6872f125c1cb41d98d4e) (ReplayFast.packedGroup 6 0x22345098ce280d312f4255405385be002c0f9824d025e07940b38b2301820034129892908ee284c15d8109157100ce254811d00660e042d881d700da0b1c03486b8806712a408e81d7001634cc050806d05d6003465b8053016604e403588a71642224c019864105c203040cb8419113a1874094830f112d01ae07682e3174e0204322806b10b6218443a82b702e207cc2f3829680d70804035887b017a04c40998ab4816721644228841107a20fc15d813d017e287c0a84053801a002c05080b30272061c0be8861032e0e5c029886a830f028445388930066065c029889c82fb02845d3806b0c7e23442ea81970162014c46341399136231403588688167003400584a9108a210441e8197017e106409e80eb00a6110457e406383e60b8411d405380c603ac6438053064e0c32034c5d9016601a40ff408b87020bd40f081750d6a022c27580050ad604e40cf4165912a1094423415f855e25ca069c53b0a52034a0a8c1cb026205c42f382df03e6095c0c485eb0411053614d824a828308ac5d4811080d7095c171829480732f6c035817b0071020e32b80c101da0abc15f825503e6020a09bc17103720e2417685fa8253124c1d1831f057205a2080c49906d903fe60181a281eb11d416240e3893a306a070c2df08ad02c623a8508815f0b2435c408f892e02c2036c4bf01c1018e036806280ff0d8c03f408385be064a037c1f31816195a035c5710ade1354047405d80ce07cc12d80fe809b04c40c3403783e6096c105402f87a20c3c52f4025846200dc0e0401984320692007c1d700322f14100800f09520b9c0fd802503fe06541db402583f6077c012811c8033006401782c0806f001402e402f8402003c0178419197a0282017c019178a080400784a9005e349c091402f80322f14100800f09520edc166806f006e048c64480ad05ce078c35c8d2b197a0e042758c8f054e04dc0178224806f0edc5e284a9024601bc1668037092e00646578201001e078c35c8d2b04a632f41c080a10b5a323c32c8137097602f41708cd3196a331201bc019195e2f14232402f97be13b4059837b0ae1006601781ff178a12a400c812280670f0405e849701da10f4071863f0c82356c30e83aa80330edc00c8bc5005e03d469980a1083202f4019846f0c1200dc60b830f119a0b8452f8168806f00cc3048019005e34cc0508bc501ea00d4304846f017a106424b80ed05c210f40b4863f0c8218744888907078201ac2e84033805e00cc493403597b62332019c019005e0edc699827d178a12a401a80ad182e0c3c006803300aa02ba01ac019005e34cc0508bc501ea2f6c188803513ae0a444ed403581c62452019c3ad11e100be0d68019803207fc00c8201001e0b3c01781f705ea28245f38459076d00be00c80830402003c1db84df08b100661778bc50952048c2988bc50952047409482cf176e080400784a9178a05f408e806f181e0c1417381ab0a52122c0a885f30a620d8c0da8443014200640af81411a5e2ebc01984f312b1006619884a9023a31e40d3800d09a62c345798019006a00c4026803715fa2af4589814d005e0e2c1a88b14803303dc53080d902ca2b5c0808211037600620dac20101b6003a0d5c53101b6280a0bec4a9178a047409182ef0402003c16182e702fa0c1a0c8cbe10b6505f61618bb7065a085c0acc3830461038e1708422815f0ef406a40a5866e2dca035c3871ab5010e5f380ae80831774111402582ea009200cca61157a0064551403b87620bfc034856e805700ac088400f80762f6c0eb803b178a057422e83ed001a06b40ff827d0832124c25482eb001e05640058cb7023a2c942d680e305c602f45e8822f1656190422586310c3a05a41fc839b063a01042cc80ad0052088a020cb25035a07fc037848d04fa12a4052806b0e6a3244020804301ce231c131886a81c70bac65b83ed001a09f442280bf048d02961758c930b6a01a413e838506ba02140d583ea801f05f41f6800d035a07fc254811d00de0b8c5e886410c3a18c405e82eb0832124c0c88c87196e025405280e30086002c0078041063a08141fc419185d60f120bec1ad01eb21643048854807711740eb815d178a06d417182ab081607fc161827705ca07dc05e841907da12a401d85ad0b8a1704595844b02d20e6c177806902ce03d408e817d091a1cd41c2403b9a5609dc0fb82e5058617f40a9803b08c62f840c8440b89820eda155c45d02ba2f140eb82ab095207fc0da847107da003405e841908160c3c223447187da003405e84190952110c205c00b097a2af2155cbc508ba0fb4006815d03ae06d42548531088605dc22e80bd083205745e2800b157a0204205860f121106d626d81b508e211920dac4db07da12a400684d705560bac65b84e90886111c26683b1036a181451c895b127e250c131813d03962be41828af6836b25744b784c71282251416f80bf0cc204f40b881cb0ca606d457d44e9883213a4302895d0a222502274ca3912b6143c49f44d789ae136e160846180fe118226bcccf0595134e05f8a390c1e23320acc1e502b20a8c637811c832308740c885b2899b16ec08e44c792ba25e44a080bf0b5e0d2a238c48b1886029c592445d88ba0282236c497174e0e8c31e445d9882075a22bc171039630f2211c46b084510ce040890a884b)) (q (ReplayFast.packedGroup 6 0x2ef446f410f821e013c46f410f827222e4056892700de181c49240ad890634f2037c8b90272355408388cd00de0034056406f90e2013c46f81391866249c628804311462e24338806e815b04e46198927009e237c15a810701422d6405e863f0c8219fc32f811b176202b4466825f021e0e746448599087601940b5837d080a0e6c47d85e306d216b42f588710a02055c58c410f827230cc49389110142013c46f82dd045e16b415a825f073a01ac45181d110e1036e08c8836815b30c409c404f889a04e2021cbc3093a241a009c4150025006605d8031044e013a009c269013e34ea008c03b060a05d40758a09002209d40b88263019a04ec17382c303ee010c10f4011860603ac00c812d03c604e40ef81290022013430180cd02da0c140ba8131166205cc1148a0905ce34cc0508013165e13545e2838117b61b0409785ad069a04ea009c55316650046182817503be04a40758019025a04c40f181390022033465d8cf68023004c00881370316043a00cc019060a05d4161821d03e21b0c09d82e701be02b406680db02bf2f1409740db85c202ec24e8bc30c82197c398815f046902b66278bc5014204bc103838080330064066809b05ce025408980ad025e04cc6278bdb01420014047813b082a0eea00cc1e30272006403cc6030099006618282e7058603ac0f1813909f6172c50481df0a6204cc2148079003205ec04d845901b632ec2218b6c80f304a42f8832d1a52043c09b80790726019c558416d83be04a40f181390a2a05b428d804d05922eda0bac1df005105ce25f854082e304b413680ea82db148462481370252147409c4169876615ca0afc5ad038a02820aec113025e04ec09680df093a10b20acc5c7014105460d083f10aae158c5c1414986aa2f2a002c0050af9050600286f6827700144654139800a247a09bc00511f104ce002890e825f0014429412d800a22da094c0051111043e002883481d7001443740df800a2412066c0051241030600288ea8167182c4c5408b84de026203fc49d028101be15a81d104e2317a036c1d303a2237a035c2f5180d01a627088a680c70014096406182e6016a029c0530c0e1d72029c9970c222632026c005124500ee00288a08073001446e403583b62212007c17503be037a002c00f006a185401d8039000a2f144a7403b807200145e280350c2600ec421816d10ad00ee01a860d178a00e4002800f12a500d601a8bc500720014007894c8073041c01a8578805703b40154035801e00d40028bc5108500d60028039006a22e430788bb19da22cc69980a1052222c201cc035000a22e430488bc806b003c0bb8039178a001445888bd108600d443c819708de134412680eb02ba106423688ac80732f1400283cd117a210c01a807f08de34cc45780a1007610645c486a709620e6c18d8039061e05745ed804c80730bac0f18038809b00ec320861d0c86194c257849305d600140268b25159e16b40e4805301822e441fc886b12020e2c0704053918e23141e08136809b22c442f88a90102038201dc0050cae2f6c45488c51a4e2e9c0ae4035800a06ca018c25502bd00be21988a6800b075c5e280310d5a001401786091a66028401a848f00da033201ac49310b221d413680bd083207fc6438071012a066c66282e3114d00160178609006234cc05086ad000a00444858859017a10640ff8291122a2f6c46882e10cae190430e8129061e23c2002c0310d5a00bc3048d330142001401a8ced065a15fc0f4803b109e0e9c0db403b8076221414888828077124c01d841105223524462403b87ba227201ac859111e229c0e7890a805f00c469980a10926001442a802f10e21ab403f80bd083209b447d8c8700e202540cd8cc505c6228a017c035000a21540188d33014200ec0088927017a10642378bdb119a0b841cb8169005e244201dc005106e326442a80311a66028405e8419073e21c201ac0051116228c0b8885505c60adc0188d33014201345e8863f0baa00d4676832d122215fc62940359a66028442a82e3124e179c01d8034809b00144518855006234cc0508c991a8e20da01dc0ed00dd00c65e28579178a00ec026853f05d6001435684610062077c0ba84eb043500c601d804d00a6001429f824d00c200c41548925018623f2030c00500c1014e01d804d0d5a30dc295853d01ad013601d80050596125c35882f318820284026805300c210b446740539882028400283c700c62494484829100fe014c4894063800a183c03f80bd04de23ec0a7891108d6125404f8148809b3104050800500c601344524063986e001430788a300fe09bc17188fb19be02540ac40618c1e2c8c4664053829e23f2026c925111a073c484403b85de00165e28004806712b408e400583ae05dc002403191262c8c452400583ae080425480330b8e014c026838103c6070c04585c1141200141e3811d032e0b1c01d813300c211a4018844714d50136029846503ae00cc2e380a1079a12ac03482e3021e18fc32086350c9a18c40cb8c5d08560b1c246846904da121c04a8105190e019420b82b70099014e5ed803383ae00cc25d846500a60e0465e85ad014233d4031825302762e5a029c1d7079a00cc25584bb05be1194034810f0c7e002c175805300d60284252828b0bf901ae16f80ed03e60fb459180c1001a) (ReplayFast.packedGroup 6 0x1adc13b814a802b2f6c000400587f2113c1fb4001800216b45f48123040a000609d800f013600040198005014202fc00a811305d604bc567849b021a0044320865f0049001669983fa80030004010804d0276026c06680630c06044c021812f01be03ac05d8005197a00ec1468110800b04ec04d8265022604bc05d80df093a03ac050800d0056107c1828bc30c8218c432f80e7046e055458240018042013409d800f0402026c07b8141178a04bc1708045019a018c3018bbd1882010c24880df01420014015825301d6107c5e1822f19a6337c0b0863f0c8204cc14981f508a618c432f861d1912039c11b83f900ca011c016839100b60002022cbc5001e011413e8122808b2ffc5e2800f02460bac0158acf0086037c2a380108057048c04d800f059a1ae40b3812901be0014097813b0076020405980ea8043026c09d800f195a033401081130a6231040978133080e0282010c00f013632b406685e90042184401c400f802a029404d82c7001e010c0b880eb00a20334089812f025a03c40a085c7047a0284047804d01be02f420f82bb0b06012c03d803b05c604440408cdf0c7e190c3208095013e025c04e86bf0c3e18c4643813301ce04dc244804508f200ac1ad81050bda0f0c032851f0a2e0184110820f0732152410a404b80a20334096809b001e010c052823d009a160c089812f0b8e028405e82c701d60b940948131164a012c0088307047e04d41bb8af48097003c02180a50136044c09785c7014202f40948b250b5a04b402880cd047a01342c180df022218fc32085d50d7e18740588bc7020204cc09b830f0061003e02880cd014a026c0078603009a123c66b8c370096137406b400f80a2033403c80df012204dc1d0809b0a9a014406680a505ca044c09782c7025a30dc2e380a1017a2e74008803b01d632ec055800f0caa04a2048c0df00a20334052809b022604bc301804d0a7e053c09481cf007501d60188055068d01465ed80a4806300c4469844d018100c6028854d018218444778d551182024461988ad00ea014409e8b9f006219d431880c1081e10ec21b88e904820282048c10900a101d604880e280a301d4477860711da01440878d4111e101460288075023e23ba028c05111da043c0608075174a0ecc05c844480a304f444b810f0a7e31ac03a88ef0b8e2304130813d134220b415982fb0ce618d447680c1105a0acc0878075076632a4657853506d602e414e829902060a2407c8050821f01d447780c1021e20b4139813d112e0454424815702a222b41578019073a05644604151818201d4087882d0086045442488ef02a223c42988243047a23a405084071181054603a815082af04f444b80c1008601d447781cd10fe309408f410f80ea23bc087811f8c0e23c2087c13d112e0b6c060804311ca03dc03a88ef05f2120c612887f023e07341f3851504d617d416788ac80eb03046aa88c100ea20b4159813d1342043c6a68be9014216b405f889707ea219203ac04300ea03020a8c60711dd050e1f3828f031904f662580c0827320f4435885f0026218a095c2631375049646c84cf1155047e41688d310fe23941278896823b30dc2a586ab0249043e41688491aaa230415988e7112e2e9c5c48671041a219203ac1a900ea2ffc478811509422fc46aa88c104be028415a82f910922a5c1ce4091890a05ac07884a1065a315c61b858907720dc41bf8467046202445ff83c88213182c47840e3889a0d82070c4e71a29036e1ad80e2818b0fc40a885610ab62d72057c2450702050a052c15d01350166308804280670b5c16c82df007200445674025869603aa010c15f00862e3c02681070066047419680af03c6008466782c9070213dc0124033806602942e5810705d6002c65b813b04ca00ec07580df027a02045618ab7050201640064033820e00cc06640a5820e310400240998132031405280db152102261df808911c102ce1f480e080a7014c059899881cb24bc4c88993130e0f040df40838106262206dc0c5066a2a6a062c099014a0cfc1998a92814b0d0c1a080a4813307f4536834506762dc2046c22503ee0a0a045c3e101190226138825f1309020e4cb8607132901f63468b4280df128415185fe809f02fc04c8449065d010e0218bc510a9010e0218139009e249c2f3806f014201f446f8607124a3554466845b010616b403588a280fb01bc05080bd0936010c09c81191a4620dc2d680c5119a3554492841f011501be09c806f11be036c2e388cd01760b8403788df009e249c021813908fa04ac2d68d2280df05b4021826905ba013c49382bb0bce07cc303892518a2228c0848018809f041c027811b00fa249409c82d5011202841968591023e237c0218d55189601ba03ec043009e237c13482dd055e04e403e8911013e10a46258c3102ea228c4668cc5003207cc228810880fb0b5404480a10272013c46f8043189630c422f807d00df228c466801900de31ca044c04f11be010c09c801316b224443208be50cbe2494044817280df04e4250852b0811010e087806f124a22e409c8157106e121408c82cd11be09cc0ba8607124e308c6258c370b3e30c415088a31222233421480430c822e24318867101ca076404a888b020a0664141821c82eb04e405d8173986223320b6c5c71199055e09c84a10426))) (q (q (ReplayFast.packedGroup 6 0xa94000411f85d2000208ccba50001045e5578000822b347c000411399060002088cc250001043e24f8000821710c4000410988760002083c4390001041621b8000820710d400040ff88fe000207bc43f000103b6251800081cf12e400040db890a0002065c4830001031e24080008183301c00040bb814216940068309098a2c42038c001087e10ec16880bb004e01c41e9402b8056006205dc001087610fc07f40ab80422c4a053c06516a100ae01580428033006403988d480330064027c2f1009900664618019017620ba00cc001178a212c00c8c3111850066000801911fe0ad402780a104be0e7462580ec809f006447f8bff014d00660008c2305ea226400c80a104862ffc027401984be00045ac8b890ce207644408c250086075400c88af0156042205dc0c10196212c0008c4b1132348c2d688f3174e190405d865f018d032e0008115105e045c06040c78696219a060c8d5017b03dc25a40a78c0e23f2027c0430c2223f2002c0010b06080420f8c4b112a001446c812508ea1254415868b022a2e24027400580a200041528bc50002312c44a841f108e02f45918d0111ae22fc3208021018e18742d68004809f3404423401b80e621f4446804f00e60d84446807310fa000400d80a10486016200dc01b00e621f200dc88d0036013e303888e8037006c43c888d0c2214c4021888501962f1443d8407107d006e44680010036013c618887a809f0b64286401b80360004331864516b2029a00dc88d083e09ac412801b10f616bc02740a7822a20fa00dc825111a181c0f7888f110a006c02c406790b6019c4114095812a028e6258000812b000408780950232028c5ff82430205028e000810f012a046405980a1013602f446b8b590c8218c405180e7002221a2051c25f04e623146aa8908812b025416e80a3192a2e9c5e8810a814702540878001094202cc320861d0146029c0508bff04860412053c09b017a008467e80048147025408781070002002c1d980b30102028c05383570142026c01084b71595029e5ff8243014e23f2051c0810c82197c321861f012a00040878119094202cc1cd80db0bf203042d680a1185e2ffc12180890222234405d84cb014504465c486710c82197c15a8c5f0c0e06bc32588ce812b1274000810f0232121425083b301660e6c180889511aa18fc32182e306b619fc30f80c10bfe30bc0508299117e2ffc12188e111c602741f78479012a0d9a087c107021b01cc08d410b8142171c44940c1893602041ad80c08213012c47e4105914a181c453410391ae2424080c6071215005e14e801681fb00845b940f988720f841ef8b7881eb129c23340ed90ce074444c408384ce020a075c06d03ba010a074c55d0085038e02189290c22238a046c08d0509037e52b807914a501ae139806a8083178402040d789422d0c2ff85d300ed034e60c8600819b0334069808f012e2a72069ca9500ca2dd2066ca9f170202445bb404784e2011a062cb6b151a01ec5b240c180420e5205cc36f07b502de1c4838b159102ce1da80008107020c4c1825912f9020e136812a80a7014c041401580420052058c1150001000e0018318815b12dc00040ab800218440218c25014f181c47f407f82320002039c44d0001011e023801101d101ae158839c80a31284000404580aa003a01bc001006e02841e08413184630c417b88bf02c2211a01bc0010b8e22fc01b882b04862f146118043108e0bd405d8895008a235403f88d6808b000461182f5112a2f144238243008614fc1e740378002171c45f803709060f2c2e5805100d615d406980450b3a06c2035c0f700bb2fa408d40518002171c45f88d500a22fa40358847112a017443e8c250842010a02ec2bd0641014600085c7117e00dc24183cb0b9615d402880450bea167416988ab00ba21f2028c5750b8600041168073189621f402180fd112900de0008483094217bc028832d0be622ac415829905a617f443e80370142171c06988bf00ba235201bc001090617cc169887d09420a642fe832d1056014445585ef06ca00dc03388bf014e2352018c04300620184439406d90c601b444a403189fa00c2052c3a5006102762178030813710740184099883600c204bc33d0061024619d8030811f0ce4018407b866e00c203cc335006101961a2803080c70d0c018406189f200c2029c54d00a5017e5ff835680b713640a44051815a0002026cc230001012e6198000805f00bc42c4049808622ac30588bc808f109c01840458bea0bf42f7403b875e000201cc56d018a010a019c32d096600cc01c86bb0bf100e661b852309fe02dc2fc403380660cb42ee84450486142a019c32d186e0b5425983e307ae017c68f402d88ee215a015c3a90061009612e803080430c7c0184015830a00545548181156500560bf8183166900460248030801f0d6404c8030800300040078011002a033401c802101960162010c011002a018a008c0110142171c00040118136044c097800f000209dc16680f10d6e05bc010804d1a6a032c06f81c9002229940214021802a033404d8113025e0084099841f07da003c000827705ca07dc16680f10bd2009434580f5012a30b427284c9175e054c0c8866f028d009623a85e7078202f424d80ed17121a4c336810b07e60e3c06f4021801e000404d80f1059a) (ReplayFast.packedGroup 6 0x1402880610a16026406980fc80430014050800b00e62f6c47082f10086235c014800500a2041c030850b01a600840528a4706f22dc2005c073178a002c470812d004e235a005c0050016028445f8bc5108e101c59188d9115614c401e400b8062002c0028bff11c2042c014400b97fe238404e804d05ea0bdc002804311c2018446b800b0056142c566402991b200dc01e4025800a010c00d8857114a32fc48440178002005a011c0ff069d007e0028980802f00442f24005814600bc02b85cb004a008c0768005005a005c5f480550b5a007c01483ff0b8e0a0c062803e805f009401180ed000a00b40588017003e0004470883910e6244c1598046803f005c07680250226007a016c163004500ae0158846804701cc5d8800b004a014400b80e7000200a42e3803901120a0c01280228057020444a40118002004402f80450146009402f801100020154016837b019a00bc182802a805f03a4053402b83da029c02180eb024e01b2008c0110056176402e401180562ffc050809b00aa0004058802f04f228d42628a610022009c434402f97b609fa015c5d91649008e011802f16be00ac5b4402f816e00bc5b1403d8b9600f4021405780e6013c1df405386de001e2bb84e308ce06f4003404180a601040478097141d014e5258a110122291a020ca4500ca2832018c03b006100fe0448283007d00f630180e2805300040144031818e00c201cc12b18321a3409e403380020492002c0ff0009008e03983610066044405880230146141c44d88d7109a220c05081cd00d500ce011810111ad008e4848023000200940198119003d00ce4848001004a03fc0924005800a039a016c3b9004b2f14051810d012a009403f8846804b025417c884d0166009c42b8317109a04340598111016a08f4283897b014204a400684c50049009e0008bff00be2f6c050800d098a02aa00bc02300e6009c1428027004601cc22a8bc500a2048c0518c2f002e079c088802d0175005e02885ff053230bc0958027004601cc22a8bc5024602cc2b884ff005a005c05d402f871a2b12015c38907222b1a00bc0cb002d009e5e2802f020601cc0138023021a00e401580330c52303c054811e8073028405180510a7230bc0f38877001a022414184c515fd00ce059802f021a03c40818073004e014409180a3004600ac0f38039006615c201cc05114ea10345b78039185e1722015c1030142028c005807300a2008c0888c2f001a022414184c500562aea01cc3d901820a0c03b402f816601440738073178a2ec2013cbc500a2009c05980730236036c1a980e6805b02cc0188c41176100ae016802f0c0e0592013c0b30ad1008e05980010a0601445ff8131025e04d42b4835f0d79002616c8b3c800300042ed812a800303dc02a8001004602b403380f7021215a401e8c28800303dc02a8023014600040048067015a03dc03181090056009c02b8c29007207ac03780708013008c07b8008800303dc08484e7000100f601380090055008e6a7810900b6014c31380f718ca008c27380410bae018c08280a1023604540a68083007a131452d4067820a042407b800280c703dc0828109000601d407b810909ce019c03180ad0056192403f805707fa0b0c0fc40758bae2c92033c0f700a9018e082816317b60032029c10517c203dc0848c65001100c6087810301cd00ae018802a807f01d401f8b5f00c62d8201fc09700f62d9a018c03101aa033c06c807b161100f60088138806300ac03a80d501a2298c03c8a5c8057037c0158aed00f62bba015c0df0292018c57540098012171c0048bdb005300142224009800a139c20780290192003422280870162058c050803d01160cac05782230012020c072892d00422b92014c029080604140028b2517d2030408d828305420a6408a80e116ad00a600280230632130c0498c0306ea0504014840318d234b2014c00500460c64261809318060dd40a0800d01e603d2002c073015a0f541ef80ff000a00a408e85f306e60a7c0288466805300141f083df02120d84643802900560a14166808c805700141f08361190e00a4078814b07aa0f7c08380550212088c22a8051047201f403a802b17e2079c099402b8022014a002c109000a013c14140058296041c08480f908aa0014015803116cd00160838055021203e422a8bad0296042c05083e107be019c08e8145007e01d40088004828b041c02a81090216053c050406780aa11545d680a109de019c0a2814f82b6001643980050c0e21d20a2c05117e230bc0a24075950e2a1403c8a8880cf0154088823100ce00240088075007e037c5458c811499019e42f88230032019c340414b820e1364527812a818b13641a48a4f0189000e1948327097e000a06fc0df14a9052604b807914a902ae04d80aa828303fc0638c02814f05040a48091014d052653e808f15010216042812a828f06f42f7400591c2238c00288aa82832d6c53f8097169d049e0ea885c803f0f94189801f062a12fc093800e827b043c07340a5814a010a09dc11701af010c30580e28003035c00040f981f20002019c033000104de0ce800080fb01f400041358492000202fc05f000101be0378000826705a4000413183520002097c18f000104b60e3800082572d0c000412986ae0002090c121000104960b580008247)) (q (ReplayFast.packedGroup 4 0x28416c825f017e02f441d80b110b2195c3208b890cbe19c40518069114e0bec143823310e9002e058884e800f001402c4003800a002c17c801b000600ec096813a8007001400580c7001e00cc00d82f90006001c06b400f80160be463e805100360dbc0018007017206f40078025000a006c005801705f2142c051801118e207ac06e400f80a200141b78003004602840de801b06fa0dec00582f9002e001c0218325004a182c00e80a31216223c0f58014800f01440638a09022e0dec1b781468007000c5ff801b000e048408b4007800a000c5ff80208007015400180510036007c063800f00820dec1b78007023a00960028026803f007c0954017800a002c17c853f004a00ac012801b018e00b40198bff005200bc02880c7002e01040294029805a00a4012802f0fda005a017c4d902f20212014c029025500b6002800b05f214fc06b4029800a14fc00582f901ae00a42d6853f00162f6c5ff80a30b3200b40504029804a007c014402d800a0be4021860b009201a409f88d08057017c06b4029800a009429f802780160be400b80d6804b014409b801b978a006a010c00b05f2035a00dc0050016010c30880050016000417c804301ae14fc00d81db01460092005c00b0b8e014400280a1001601cc010804317b60bc447088d7026e) (q (ReplayFast.packedGroup 3 0x2fa40ed8203105100060028003001e001c0258001116609a4157801900862f6c5ff88c701420b640088885006a0c2c1ce800b106100460028007001e00040018019008609445e28901113a030c427400d800a003c003827b0096000c00c8043104e21e419188b0800f001c5e2800d121100065e280110002199a006c00701460032000c00f000e028c006804b0001003600280030032010c42b80c311490006007832d0afe013c001801906b611cc0008bff0142003420a8499098a28b451484011582027c4214011978a003c003884d1212012c5ff88b100260282007c0050086182c0288005000e24a461f8bff11a2) (ReplayFast.packedGroup 2 0x730002028c44a8bc5000a01cc00080030032010c210884680030014021800f000e000413d800903ba076c42d40098006002c003800f0002315c006801908f603bc31a867304d22f941568c3b0a2a09ec004814317b621ea005c005000e003c00080fb01420be462b811b001a09ec021882517b6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17690 : (runProg 6 (evenMask 217) (s17690,get4 s17690 0) p17690).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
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
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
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
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6107 := (m.poolC false [6, 10] [60] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6241 := (m.poolC false [10, 18] [12] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6265 := (m.poolC false [10, 43] [12] 0 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6499 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h12 h64 h72 h76 h80 h84 h98 h103 h119 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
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
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s17690 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z4666,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1307,(R Z5835 u103 103),Z1307,Z1307⟩,Z2224,(R u127 (R (R Z3263 u119 119) u125 125) 127)⟩,⟨⟨Z320,(R (R Z4804 u8 8) u72 72),Z320,Z320⟩,⟨(R (R Z1463 u76 76) u84 84),Z6823,(R (R Z1463 u76 76) u84 84),(R (R Z1463 u76 76) u84 84)⟩,(R u109 Z2357 109),Z3674⟩,⟨⟨(R u80 Z708 80),(R (R (R Z4876 u8 8) u72 72) u103 103),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u80 Z1644 80),Z7334,(R u80 Z1644 80),(R u80 Z1644 80)⟩,Z2665,(R (R Z4038 u8 8) u72 72)⟩,⟨⟨Z1108,(R Z5349 u84 84),Z1108,Z1108⟩,⟨(R u98 Z1967 98),Z7818,(R u98 Z1967 98),(R u98 Z1967 98)⟩,Z2958,Z4422⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4723,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1356,Z6242,Z1356,Z1356⟩,Z2253,Z3339⟩,⟨⟨Z478,(R (R Z4821 u8 8) u72 72),Z478,Z478⟩,⟨(R u93 Z1489 93),Z6906,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u127 (R u109 Z2411 109) 127),Z3738⟩,⟨⟨(R u80 (R Z827 u72 72) 80),(R (R Z4895 u8 8) u72 72),(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨Z1782,Z7495,Z1782,Z1782⟩,Z2754,(R Z4159 u103 103)⟩,⟨⟨Z1145,Z5522,Z1145,Z1145⟩,Z2033,Z2993,Z4498⟩⟩,⟨⟨⟨Z139,(R (R Z4770 u8 8) u72 72),Z139,Z139⟩,⟨Z1401,Z6522,Z1401,Z1401⟩,(R Z2290 u76 76),Z3463⟩,⟨⟨Z531,(R (R Z4839 u8 8) u72 72),Z531,Z531⟩,⟨(R u29 Z1510 29),Z7095,(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u113 Z2507 113),Z3875⟩,⟨⟨Z980,(R Z5206 u84 84),Z980,Z980⟩,⟨Z1836,Z7576,Z1836,Z1836⟩,Z2782,Z4215⟩,⟨⟨(R Z1197 u119 119),Z5610,(R Z1197 u119 119),(R Z1197 u119 119)⟩,(R u45 Z2084 45),(R u127 Z3038 127),Z4535⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R (R Z4787 u8 8) u72 72) u84 84),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1420,Z6772,Z1420,Z1420⟩,(R u109 Z2319 109),Z3577⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R (R Z4856 u8 8) u72 72),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u29 Z1565 29),Z7231,(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u113 Z2555 113),(R (R Z4007 u8 8) u72 72)⟩,⟨⟨Z1001,Z5265,Z1001,Z1001⟩,⟨(R (R Z1920 u97 97) u103 103),Z7699,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,(R u64 Z2857 64),(R Z4294 u84 84)⟩,⟨⟨Z1231,Z5705,Z1231,Z1231⟩,(R u98 Z2177 98),Z3098,Z4607⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4686,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1329,Z5978,Z1329,Z1329⟩,Z2238,(R u64 Z3278 64)⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R Z4808 u8 8) u72 72),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R u29 Z1470 29),Z6833,(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u109 Z2362 109),Z3688⟩,⟨⟨(R Z745 u16 16),(R (R (R Z4880 u8 8) u72 72) u103 103),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z7344,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R Z2678 u84 84),Z4122⟩,⟨⟨Z1117,(R Z5369 u84 84),Z1117,Z1117⟩,Z1983,Z2973,Z4442⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R (R Z4756 u8 8) u72 72),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1362,Z6265,Z1362,Z1362⟩,(R u12 Z2258 12),Z3375⟩,⟨⟨Z502,(R (R Z4826 u8 8) u72 72),Z502,Z502⟩,⟨(R u93 Z1496 93),Z6950,(R u93 Z1496 93),(R u93 Z1496 93)⟩,Z2435,Z3759⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4901 u8 8) u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1813 u97 97) u103 103),Z7505,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,Z2768,Z4171⟩,⟨⟨Z1149,Z5535,Z1149,Z1149⟩,Z2042,Z2997,Z4507⟩⟩,⟨⟨⟨(R u12 Z161 12),(R (R Z4774 u8 8) u72 72),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1408,Z6579,Z1408,Z1408⟩,(R u45 Z2297 45),Z3506⟩,⟨⟨(R Z562 u76 76),(R (R Z4843 u8 8) u72 72),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1530 93),(R Z7124 u119 119),(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u113 Z2512 113),(R (R Z3979 u8 8) u72 72)⟩,⟨⟨(R Z986 u84 84),(R Z5227 u103 103),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u98 Z1847 98),Z7637,(R u98 Z1847 98),(R u98 Z1847 98)⟩,Z2806,Z4227⟩,⟨⟨Z1201,(R Z5655 u103 103),Z1201,Z1201⟩,(R Z2133 u97 97),Z3049,Z4543⟩⟩,⟨⟨⟨(R Z269 u8 8),(R (R (R (R Z4791 u8 8) u72 72) u84 84) u103 103),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u12 Z1425 12),Z6795,(R u12 Z1425 12),(R u12 Z1425 12)⟩,Z2329,Z3591⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R (R Z4861 u8 8) u72 72),(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R u93 Z1582 93),Z7246,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u49 Z2586 49),(R (R Z4015 u8 8) u72 72)⟩,⟨⟨Z1005,Z5282,Z1005,Z1005⟩,⟨(R Z1947 u34 34),(R Z7708 u119 119),(R Z1947 u34 34),(R Z1947 u34 34)⟩,(R (R Z2887 u119 119) u128 128),Z4351⟩,⟨⟨(R (R Z1250 u72 72) u84 84),Z5723,(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,(R u98 Z2182 98),Z3158,(R Z4626 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4699,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1343,Z6006,Z1343,Z1343⟩,Z2243,(R u64 Z3282 64)⟩,⟨⟨(R u65 Z441 65),(R (R Z4813 u8 8) u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1476 29),Z6849,(R u29 Z1476 29),(R u29 Z1476 29)⟩,Z2382,Z3715⟩,⟨⟨Z750,(R (R Z4885 u8 8) u72 72),Z750,Z750⟩,⟨(R u98 Z1750 98),Z7350,(R u98 Z1750 98),(R u98 Z1750 98)⟩,(R u113 Z2714 113),Z4135⟩,⟨⟨Z1122,(R (R Z5390 u84 84) u103 103),Z1122,Z1122⟩,Z1996,Z2983,Z4462⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4761 u8 8) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1380,Z6286,Z1380,Z1380⟩,Z2269,Z3434⟩,⟨⟨(R Z507 u76 76),(R (R (R Z4830 u8 8) u72 72) u103 103),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u29 Z1502 29),Z6986,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R Z2457 u16 16),Z3773⟩,⟨⟨Z894,(R Z5081 u84 84),Z894,Z894⟩,⟨Z1818,Z7517,Z1818,Z1818⟩,Z2772,(R Z4190 u84 84)⟩,⟨⟨Z1160,Z5556,Z1160,Z1160⟩,Z2068,(R u127 Z3026 127),Z4519⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R (R Z4778 u8 8) u72 72),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1412,Z6752,Z1412,Z1412⟩,(R u45 Z2304 45),Z3539⟩,⟨⟨(R u12 Z568 12),(R (R Z4847 u8 8) u72 72),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u93 Z1534 93),Z7176,(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u113 Z2519 113),(R (R Z3990 u8 8) u72 72)⟩,⟨⟨Z993,Z5244,Z993,Z993⟩,⟨(R u98 Z1857 98),Z7654,(R u98 Z1857 98),(R u98 Z1857 98)⟩,Z2844,Z4235⟩,⟨⟨Z1206,Z5677,Z1206,Z1206⟩,Z2159,Z3080,(R Z4558 u103 103)⟩⟩,⟨⟨⟨Z293,(R (R (R Z4795 u8 8) u72 72) u84 84),Z293,Z293⟩,⟨(R u12 Z1430 12),Z6806,(R u12 Z1430 12),(R u12 Z1430 12)⟩,(R u45 Z2333 45),Z3614⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4866 u8 8) u72 72),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u127 (R u93 Z1592 93) 127),Z7308,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,(R u113 Z2605 113),(R (R Z4023 u8 8) u72 72)⟩,⟨⟨(R u29 Z1044 29),Z5295,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1953,Z7770,Z1953,Z1953⟩,(R (R Z2891 u119 119) u128 128),Z4371⟩,⟨⟨Z1254,(R Z5793 u103 103),Z1254,Z1254⟩,Z2210,(R (R Z3206 u125 125) u128 128),(R Z4639 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4711,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1352,Z6190,Z1352,Z1352⟩,(R u12 Z2249 12),Z3323⟩,⟨⟨(R u12 Z471 12),(R (R Z4817 u8 8) u72 72),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u93 Z1484 93),Z6857,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u45 Z2393 45),Z3724⟩,⟨⟨(R u80 Z819 80),(R (R Z4890 u8 8) u72 72),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u98 (R Z1762 u97 97) 98),Z7385,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,Z2748,Z4143⟩,⟨⟨Z1140,(R Z5415 u84 84),Z1140,Z1140⟩,Z2003,Z2988,Z4490⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4765 u8 8) u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1385,Z6402,Z1385,Z1385⟩,Z2279,Z3455⟩,⟨⟨Z512,(R (R Z4834 u8 8) u72 72),Z512,Z512⟩,⟨(R u29 Z1506 29),Z7056,(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R Z2482 u128 128),Z3854⟩,⟨⟨(R Z933 u84 84),Z5145,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1826,Z7569,Z1826,Z1826⟩,Z2776,Z4206⟩,⟨⟨Z1172,Z5584,Z1172,Z1172⟩,(R (R Z2079 u72 72) u103 103),(R u127 Z3032 127),Z4527⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z4782 u8 8) u72 72),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u12 Z1416 12),Z6767,(R u12 Z1416 12),(R u12 Z1416 12)⟩,(R u109 Z2314 109),Z3570⟩,⟨⟨(R u12 Z579 12),(R (R Z4852 u8 8) u72 72),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u29 Z1554 29),Z7203,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 (R u98 Z2551 98) 113),(R (R Z3998 u8 8) u72 72)⟩,⟨⟨Z997,Z5253,Z997,Z997⟩,⟨Z1869,(R Z7663 u119 119),Z1869,Z1869⟩,Z2853,Z4247⟩,⟨⟨Z1214,Z5690,Z1214,Z1214⟩,(R u98 Z2170 98),Z3087,(R Z4591 u103 103)⟩⟩,⟨⟨⟨(R Z297 u72 72),(R (R Z4800 u8 8) u72 72),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1443,Z6815,Z1443,Z1443⟩,(R u45 Z2337 45),Z3620⟩,⟨⟨(R Z692 u16 16),(R (R Z4871 u8 8) u72 72),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1606,Z7321,Z1606,Z1606⟩,Z2645,(R (R Z4030 u8 8) u72 72)⟩,⟨⟨(R u93 Z1077 93),Z5310,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u98 Z1961 98),Z7797,(R u98 Z1961 98),(R u98 Z1961 98)⟩,(R u113 Z2928 113),Z4402⟩,⟨⟨(R u93 Z1286 93),Z5814,(R u93 Z1286 93),(R u93 Z1286 93)⟩,Z2214,(R (R u127 (R (R Z3258 u119 119) u125 125) 127) u128 128),Z4655⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4675,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1321,Z5840,Z1321,Z1321⟩,Z2225,(R u64 Z3275 64)⟩,⟨⟨(R Z347 u72 72),(R (R (R Z4805 u8 8) u72 72) u103 103),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R (R Z1464 u76 76) u84 84),Z6826,(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,(R u109 Z2358 109),Z3675⟩,⟨⟨(R u80 Z709 80),(R (R (R Z4877 u8 8) u72 72) u103 103),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u80 Z1646 80),Z7336,(R u80 Z1646 80),(R u80 Z1646 80)⟩,Z2671,(R (R Z4039 u8 8) u72 72)⟩,⟨⟨Z1111,(R Z5352 u84 84),Z1111,Z1111⟩,⟨(R u98 Z1969 98),(R Z7833 u119 119),(R u98 Z1969 98),(R u98 Z1969 98)⟩,Z2959,Z4430⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R (R (R Z4752 u8 8) u72 72) u84 84),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1357,Z6250,Z1357,Z1357⟩,Z2254,Z3341⟩,⟨⟨Z484,(R (R Z4822 u8 8) u72 72),Z484,Z484⟩,⟨(R u93 Z1490 93),Z6925,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u109 Z2412 109),Z3741⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R (R Z4896 u8 8) u72 72),(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨Z1783,Z7498,Z1783,Z1783⟩,Z2762,Z4162⟩,⟨⟨Z1146,Z5527,Z1146,Z1146⟩,Z2035,Z2994,Z4499⟩⟩,⟨⟨⟨Z141,(R (R Z4771 u8 8) u72 72),Z141,Z141⟩,⟨Z1404,Z6526,Z1404,Z1404⟩,(R Z2291 u76 76),Z3464⟩,⟨⟨(R Z559 u76 76),(R (R Z4840 u8 8) u72 72),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1527 93),Z7096,(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u113 Z2508 113),Z3881⟩,⟨⟨(R Z983 u84 84),Z5219,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1837,Z7582,Z1837,Z1837⟩,Z2783,Z4219⟩,⟨⟨(R Z1198 u119 119),(R Z5629 u103 103),(R Z1198 u119 119),(R Z1198 u119 119)⟩,(R u45 Z2095 45),(R u127 Z3042 127),Z4538⟩⟩,⟨⟨⟨Z244,(R (R (R Z4788 u8 8) u72 72) u84 84),Z244,Z244⟩,⟨(R u12 Z1421 12),Z6773,(R u12 Z1421 12),(R u12 Z1421 12)⟩,(R u109 Z2321 109),Z3578⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R (R Z4857 u8 8) u72 72),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u29 Z1567 29),Z7235,(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u113 (R u98 Z2556 98) 113),(R (R Z4010 u8 8) u72 72)⟩,⟨⟨Z1002,Z5266,Z1002,Z1002⟩,⟨Z1924,(R Z7701 u119 119),Z1924,Z1924⟩,Z2859,(R Z4306 u84 84)⟩,⟨⟨Z1236,Z5718,Z1236,Z1236⟩,Z2178,(R Z3099 u128 128),Z4611⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4687,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1330,Z5982,Z1330,Z1330⟩,Z2239,(R u64 Z3279 64)⟩,⟨⟨(R Z352 u103 103),(R (R Z4809 u8 8) u72 72),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u29 Z1472 29),Z6836,(R u29 Z1472 29),(R u29 Z1472 29)⟩,(R u109 Z2363 109),Z3707⟩,⟨⟨(R Z746 u16 16),(R (R (R Z4881 u8 8) u72 72) u103 103),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z7345,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R Z2679 u84 84),Z4123⟩,⟨⟨Z1118,(R Z5370 u84 84),Z1118,Z1118⟩,Z1984,Z2976,Z4455⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4757 u8 8) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1368,Z6266,Z1368,Z1368⟩,(R u12 Z2260 12),Z3417⟩,⟨⟨Z503,(R (R Z4827 u8 8) u72 72),Z503,Z503⟩,⟨(R (R u93 Z1499 93) u125 125),Z6959,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,(R u64 Z2441 64),Z3762⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5070,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1814 u97 97) u103 103),Z7506,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,Z2769,Z4175⟩,⟨⟨Z1151,Z5538,Z1151,Z1151⟩,Z2044,Z2998,Z4514⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z4775 u8 8) u72 72),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1409,Z6630,Z1409,Z1409⟩,(R u45 Z2298 45),Z3527⟩,⟨⟨(R Z563 u76 76),(R (R Z4844 u8 8) u72 72),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1531 93),Z7138,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 Z2514 113),(R (R Z3982 u8 8) u72 72)⟩,⟨⟨Z990,Z5232,Z990,Z990⟩,⟨Z1850,Z7640,Z1850,Z1850⟩,(R Z2809 u63 63),Z4230⟩,⟨⟨Z1202,Z5660,Z1202,Z1202⟩,Z2136,Z3052,Z4546⟩⟩,⟨⟨⟨Z282,(R (R (R Z4792 u8 8) u72 72) u84 84),Z282,Z282⟩,⟨Z1426,Z6799,Z1426,Z1426⟩,(R u45 Z2330 45),Z3593⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4863 u8 8) u72 72),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u127 (R u93 Z1583 93) 127),Z7257,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,(R u49 Z2591 49),(R (R (R Z4018 u8 8) u72 72) u103 103)⟩,⟨⟨Z1007,Z5283,Z1007,Z1007⟩,⟨Z1948,Z7710,Z1948,Z1948⟩,(R (R Z2888 u119 119) u128 128),Z4355⟩,⟨⟨(R Z1251 u72 72),(R Z5729 u103 103),(R Z1251 u72 72),(R Z1251 u72 72)⟩,Z2185,(R u64 Z3169 64),(R Z4627 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4702,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1345,Z6107,Z1345,Z1345⟩,Z2245,(R u64 Z3283 64)⟩,⟨⟨(R u65 Z447 65),(R (R Z4814 u8 8) u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1477 29),Z6850,(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u45 Z2383 45),Z3716⟩,⟨⟨(R u80 Z806 80),(R (R Z4886 u8 8) u72 72),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u98 (R Z1759 u97 97) 98),Z7363,(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,(R (R Z2731 u119 119) u125 125),Z4138⟩,⟨⟨Z1127,(R (R Z5391 u84 84) u103 103),Z1127,Z1127⟩,Z1998,Z2984,Z4470⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4762 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1381,Z6350,Z1381,Z1381⟩,Z2271,Z3451⟩,⟨⟨(R Z508 u76 76),(R (R Z4831 u8 8) u72 72),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u29 Z1503 29),Z7004,(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u80 Z2468 80),Z3818⟩,⟨⟨(R Z930 u84 84),Z5112,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1823,(R Z7518 u119 119),Z1823,Z1823⟩,Z2773,Z4199⟩,⟨⟨Z1167,(R Z5563 u103 103),Z1167,Z1167⟩,Z2070,Z3029,(R Z4522 u103 103)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4779 u8 8) u72 72),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1413,Z6755,Z1413,Z1413⟩,(R u45 Z2306 45),Z3540⟩,⟨⟨(R u12 Z569 12),(R (R Z4849 u8 8) u72 72),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u93 Z1535 93),Z7177,(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u113 (R Z2521 u97 97) 113),(R (R Z3991 u8 8) u72 72)⟩,⟨⟨Z994,Z5245,Z994,Z994⟩,⟨(R u98 Z1858 98),Z7655,(R u98 Z1858 98),(R u98 Z1858 98)⟩,(R u64 Z2845 64),Z4239⟩,⟨⟨Z1208,Z5678,Z1208,Z1208⟩,(R Z2161 u34 34),Z3081,(R Z4559 u103 103)⟩⟩,⟨⟨⟨(R Z294 u72 72),(R (R (R Z4796 u8 8) u72 72) u84 84),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u12 Z1432 12),Z6807,(R u12 Z1432 12),(R u12 Z1432 12)⟩,(R u45 Z2334 45),Z3615⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R (R Z4868 u8 8) u72 72) u103 103),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1593 93),Z7313,(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u113 Z2615 113),(R (R Z4026 u8 8) u72 72)⟩,⟨⟨(R u29 Z1056 29),Z5298,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u98 Z1956 98),Z7776,(R u98 Z1956 98),(R u98 Z1956 98)⟩,(R Z2892 u128 128),Z4378⟩,⟨⟨(R u29 Z1255 29),Z5799,(R u29 Z1255 29),(R u29 Z1255 29)⟩,Z2211,(R (R Z3207 u125 125) u128 128),(R Z4642 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4714,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1353,Z6206,Z1353,Z1353⟩,Z2250,Z3325⟩,⟨⟨(R u12 Z472 12),(R (R (R Z4818 u8 8) u72 72) u103 103),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u93 Z1485 93),Z6863,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u45 Z2395 45),Z3733⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),(R (R Z4891 u8 8) u72 72),(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u98 (R Z1763 u97 97) 98),Z7489,(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,Z2749,Z4146⟩,⟨⟨Z1142,Z5428,Z1142,Z1142⟩,Z2030,Z2989,Z4491⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4766 u8 8) u72 72),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1386,Z6406,Z1386,Z1386⟩,Z2280,Z3458⟩,⟨⟨(R u12 Z518 12),(R (R Z4835 u8 8) u72 72),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u29 Z1507 29),Z7057,(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u49 Z2500 49),Z3861⟩,⟨⟨Z936,Z5150,Z936,Z936⟩,⟨Z1827,Z7571,Z1827,Z1827⟩,Z2777,Z4207⟩,⟨⟨Z1177,Z5587,Z1177,Z1177⟩,(R (R Z2080 u72 72) u103 103),Z3034,Z4530⟩⟩,⟨⟨⟨Z218,(R (R (R Z4784 u8 8) u72 72) u84 84),Z218,Z218⟩,⟨Z1417,Z6768,Z1417,Z1417⟩,(R u109 Z2315 109),Z3572⟩,⟨⟨(R u12 Z580 12),(R (R Z4853 u8 8) u72 72),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u29 Z1555 29),Z7215,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2552 113),(R (R Z4002 u8 8) u72 72)⟩,⟨⟨Z998,Z5255,Z998,Z998⟩,⟨(R u45 Z1873 45),Z7667,(R u45 Z1873 45),(R u45 Z1873 45)⟩,(R u64 Z2854 64),(R Z4262 u84 84)⟩,⟨⟨Z1216,Z5691,Z1216,Z1216⟩,(R u98 Z2171 98),Z3088,Z4595⟩⟩,⟨⟨⟨Z298,(R (R Z4801 u8 8) u72 72),Z298,Z298⟩,⟨Z1446,Z6818,Z1446,Z1446⟩,(R u45 Z2338 45),Z3651⟩,⟨⟨(R Z694 u16 16),(R (R Z4872 u8 8) u72 72),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R Z1627 u16 16),Z7324,(R Z1627 u16 16),(R Z1627 u16 16)⟩,Z2646,(R (R Z4031 u8 8) u72 72)⟩,⟨⟨(R u93 Z1083 93),(R Z5316 u84 84),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u98 Z1962 98),Z7803,(R u98 Z1962 98),(R u98 Z1962 98)⟩,(R u113 Z2934 113),Z4403⟩,⟨⟨(R u93 Z1287 93),(R Z5820 u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,Z2215,(R (R u127 (R (R Z3259 u119 119) u125 125) 127) u128 128),Z4659⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4679,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1327,Z5966,Z1327,Z1327⟩,Z2236,(R u64 Z3276 64)⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z4806 u8 8) u72 72),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R (R Z1465 u76 76) u84 84),Z6830,(R (R Z1465 u76 76) u84 84),(R (R Z1465 u76 76) u84 84)⟩,(R u109 Z2359 109),Z3679⟩,⟨⟨Z722,(R (R (R Z4878 u8 8) u72 72) u103 103),Z722,Z722⟩,⟨(R u80 Z1649 80),(R Z7339 u119 119),(R u80 Z1649 80),(R u80 Z1649 80)⟩,(R Z2676 u84 84),(R (R Z4042 u8 8) u72 72)⟩,⟨⟨Z1114,(R Z5360 u84 84),Z1114,Z1114⟩,Z1974,Z2962,Z4435⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4753 u8 8) u72 72),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1358,Z6258,Z1358,Z1358⟩,(R u12 Z2255 12),Z3353⟩,⟨⟨Z491,(R (R Z4823 u8 8) u72 72),Z491,Z491⟩,⟨(R u93 Z1491 93),Z6947,(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u127 (R u109 Z2420 109) 127),Z3756⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R (R Z4898 u8 8) u72 72),(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨Z1788,Z7501,Z1788,Z1788⟩,Z2763,Z4163⟩,⟨⟨Z1147,Z5529,Z1147,Z1147⟩,Z2036,Z2995,Z4503⟩⟩,⟨⟨⟨(R u12 Z149 12),(R (R Z4772 u8 8) u72 72),(R u12 Z149 12),(R u12 Z149 12)⟩,⟨Z1406,Z6574,Z1406,Z1406⟩,(R Z2292 u76 76),Z3465⟩,⟨⟨(R Z560 u76 76),(R (R (R Z4841 u8 8) u72 72) u103 103),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1528 93),Z7119,(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u113 Z2510 113),Z3887⟩,⟨⟨(R Z984 u84 84),Z5220,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1838,Z7634,Z1838,Z1838⟩,Z2785,(R Z4223 u103 103)⟩,⟨⟨(R Z1199 u119 119),Z5647,(R Z1199 u119 119),(R Z1199 u119 119)⟩,(R u109 Z2110 109),(R u127 Z3043 127),Z4539⟩⟩,⟨⟨⟨Z247,(R (R (R Z4789 u8 8) u72 72) u84 84),Z247,Z247⟩,⟨(R u12 Z1423 12),Z6793,(R u12 Z1423 12),(R u12 Z1423 12)⟩,(R u109 Z2326 109),Z3579⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R (R Z4859 u8 8) u72 72),(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u93 Z1580 93),Z7239,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u113 Z2557 113),(R (R Z4011 u8 8) u72 72)⟩,⟨⟨Z1003,(R Z5277 u103 103),Z1003,Z1003⟩,⟨(R Z1945 u34 34),Z7703,(R Z1945 u34 34),(R Z1945 u34 34)⟩,Z2879,Z4326⟩,⟨⟨Z1242,Z5721,Z1242,Z1242⟩,(R u98 Z2179 98),(R Z3104 u128 128),Z4615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4695,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1335,Z5994,Z1335,Z1335⟩,Z2240,(R u64 Z3280 64)⟩,⟨⟨(R u65 Z434 65),(R (R Z4810 u8 8) u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1473 29),Z6837,(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u109 Z2364 109),Z3708⟩,⟨⟨(R Z747 u16 16),(R (R Z4883 u8 8) u72 72),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z7346,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R Z2680 u84 84),(R Z4126 u84 84)⟩,⟨⟨Z1119,(R Z5371 u84 84),Z1119,Z1119⟩,Z1987,Z2978,Z4458⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4758 u8 8) u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1369,Z6267,Z1369,Z1369⟩,(R u12 Z2261 12),Z3432⟩,⟨⟨Z504,(R (R Z4828 u8 8) u72 72),Z504,Z504⟩,⟨Z1500,Z6971,Z1500,Z1500⟩,(R u64 Z2443 64),Z3763⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5075 u84 84),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1815 u97 97),Z7509,(R Z1815 u97 97),(R Z1815 u97 97)⟩,Z2770,Z4179⟩,⟨⟨Z1154,Z5539,Z1154,Z1154⟩,Z2047,Z2999,Z4515⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z4776 u8 8) u72 72) u103 103),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1410,Z6720,Z1410,Z1410⟩,(R u45 Z2299 45),Z3528⟩,⟨⟨Z564,(R (R Z4845 u8 8) u72 72),Z564,Z564⟩,⟨(R u93 Z1532 93),Z7152,(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u113 Z2515 113),(R (R Z3983 u8 8) u72 72)⟩,⟨⟨Z991,Z5236,Z991,Z991⟩,⟨Z1853,Z7641,Z1853,Z1853⟩,Z2840,Z4231⟩,⟨⟨Z1203,Z5661,Z1203,Z1203⟩,(R Z2157 u34 34),(R u64 Z3064 64),Z4547⟩⟩,⟨⟨⟨Z283,(R (R (R Z4793 u8 8) u72 72) u84 84),Z283,Z283⟩,⟨(R u12 Z1427 12),Z6800,(R u12 Z1427 12),(R u12 Z1427 12)⟩,(R u45 Z2331 45),Z3595⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4864 u8 8) u72 72),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1590 93),Z7259,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u113 Z2603 113),(R (R (R Z4019 u8 8) u72 72) u103 103)⟩,⟨⟨Z1009,(R Z5289 u103 103),Z1009,Z1009⟩,⟨(R Z1950 u34 34),Z7712,(R Z1950 u34 34),(R Z1950 u34 34)⟩,(R Z2889 u119 119),Z4359⟩,⟨⟨(R (R Z1252 u72 72) u84 84),Z5735,(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,Z2189,Z3183,(R Z4630 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4703,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1347,Z6170,Z1347,Z1347⟩,(R u12 Z2246 12),(R u64 Z3284 64)⟩,⟨⟨Z459,(R (R Z4815 u8 8) u72 72),Z459,Z459⟩,⟨(R u29 Z1479 29),Z6851,(R u29 Z1479 29),(R u29 Z1479 29)⟩,(R u45 Z2384 45),Z3718⟩,⟨⟨(R u80 Z807 80),(R (R Z4887 u8 8) u72 72),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u98 (R Z1760 u97 97) 98),Z7370,(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,Z2734,Z4139⟩,⟨⟨Z1131,(R Z5412 u84 84),Z1131,Z1131⟩,Z1999,Z2985,(R Z4483 u103 103)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4763 u8 8) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1383,Z6354,Z1383,Z1383⟩,Z2273,Z3452⟩,⟨⟨(R Z509 u76 76),(R (R Z4832 u8 8) u72 72),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u29 Z1504 29),Z7054,(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u80 Z2470 80),Z3823⟩,⟨⟨(R Z931 u84 84),Z5117,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1824,Z7534,Z1824,Z1824⟩,Z2774,Z4202⟩,⟨⟨Z1169,Z5569,Z1169,Z1169⟩,Z2073,(R u127 Z3030 127),(R Z4523 u103 103)⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),(R (R Z4780 u8 8) u72 72),(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1414,Z6756,Z1414,Z1414⟩,(R u45 Z2312 45),Z3542⟩,⟨⟨(R u12 Z573 12),(R (R Z4850 u8 8) u72 72),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u93 Z1536 93),Z7180,(R u93 Z1536 93),(R u93 Z1536 93)⟩,(R u113 Z2549 113),(R (R Z3994 u8 8) u72 72)⟩,⟨⟨Z995,Z5247,Z995,Z995⟩,⟨(R u98 Z1860 98),Z7661,(R u98 Z1860 98),(R u98 Z1860 98)⟩,Z2847,Z4243⟩,⟨⟨Z1210,(R Z5684 u103 103),Z1210,Z1210⟩,(R u98 Z2164 98),Z3082,Z4575⟩⟩,⟨⟨⟨(R Z295 u72 72),(R (R (R Z4797 u8 8) u72 72) u84 84),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u12 Z1433 12),Z6811,(R u12 Z1433 12),(R u12 Z1433 12)⟩,(R u45 Z2335 45),Z3616⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4869 u8 8) u72 72),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u127 (R u93 Z1594 93) 127),Z7317,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,(R u113 Z2616 113),(R (R Z4027 u8 8) u72 72)⟩,⟨⟨(R u93 Z1070 93),Z5307,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u98 Z1957 98),Z7777,(R u98 Z1957 98),(R u98 Z1957 98)⟩,(R u113 Z2921 113),Z4379⟩,⟨⟨(R u29 Z1266 29),Z5811,(R u29 Z1266 29),(R u29 Z1266 29)⟩,Z2212,(R (R Z3208 u125 125) u128 128),(R Z4643 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4715,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1354,Z6238,Z1354,Z1354⟩,(R u12 Z2251 12),Z3333⟩,⟨⟨(R u12 Z473 12),(R (R Z4819 u8 8) u72 72),(R u12 Z473 12),(R u12 Z473 12)⟩,⟨(R u93 Z1486 93),Z6864,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u45 Z2397 45),Z3735⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),(R (R Z4892 u8 8) u72 72),(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨Z1765,Z7490,Z1765,Z1765⟩,Z2750,Z4147⟩,⟨⟨Z1143,(R Z5485 u103 103),Z1143,Z1143⟩,Z2031,Z2990,Z4494⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z4768 u8 8) u72 72) u84 84),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1395,Z6499,Z1395,Z1395⟩,Z2282,Z3460⟩,⟨⟨(R u12 Z519 12),(R (R Z4836 u8 8) u72 72),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u29 Z1508 29),Z7061,(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u49 Z2505 49),Z3866⟩,⟨⟨Z941,(R Z5169 u103 103),Z941,Z941⟩,⟨Z1828,Z7572,Z1828,Z1828⟩,Z2778,Z4210⟩,⟨⟨Z1186,Z5605,Z1186,Z1186⟩,(R (R Z2081 u72 72) u103 103),Z3035,Z4531⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R (R Z4785 u8 8) u72 72) u84 84),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1418,Z6770,Z1418,Z1418⟩,(R u109 Z2317 109),Z3574⟩,⟨⟨(R u12 Z581 12),(R (R Z4854 u8 8) u72 72),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u29 Z1556 29),Z7216,(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u113 Z2553 113),(R (R Z4003 u8 8) u72 72)⟩,⟨⟨Z999,Z5256,Z999,Z999⟩,⟨(R u109 Z1905 109),Z7673,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u64 Z2855 64),(R Z4266 u84 84)⟩,⟨⟨Z1219,Z5693,Z1219,Z1219⟩,Z2174,Z3092,Z4599⟩⟩,⟨⟨⟨(R Z299 u72 72),(R (R Z4802 u8 8) u72 72),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1452,Z6820,Z1452,Z1452⟩,(R u45 Z2339 45),Z3671⟩,⟨⟨(R Z695 u16 16),(R (R Z4873 u8 8) u72 72),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u80 Z1638 80),Z7325,(R u80 Z1638 80),(R u80 Z1638 80)⟩,Z2647,(R (R Z4034 u8 8) u72 72)⟩,⟨⟨Z1091,(R Z5341 u84 84),Z1091,Z1091⟩,⟨(R u98 Z1963 98),(R Z7804 u119 119),(R u98 Z1963 98),(R u98 Z1963 98)⟩,(R Z2942 u125 125),Z4414⟩,⟨⟨(R u93 Z1293 93),(R Z5823 u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,Z2219,(R (R u127 (R Z3260 u125 125) 127) u128 128),Z4662⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4683,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1328,Z5974,Z1328,Z1328⟩,Z2237,(R u64 Z3277 64)⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z4807 u8 8) u72 72),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u29 Z1469 29),Z6831,(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R u109 Z2361 109),Z3684⟩,⟨⟨Z724,(R (R (R Z4879 u8 8) u72 72) u103 103),Z724,Z724⟩,⟨(R Z1654 u128 128),Z7341,(R Z1654 u128 128),(R Z1654 u128 128)⟩,(R Z2677 u84 84),(R (R Z4043 u8 8) u72 72)⟩,⟨⟨Z1116,(R (R Z5365 u84 84) u103 103),Z1116,Z1116⟩,Z1978,Z2965,(R Z4439 u103 103)⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R (R Z4755 u8 8) u72 72),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z1359,Z6262,Z1359,Z1359⟩,(R u12 Z2257 12),Z3363⟩,⟨⟨Z492,(R (R Z4824 u8 8) u72 72),Z492,Z492⟩,⟨(R u93 Z1493 93),Z6948,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u127 (R u109 Z2424 109) 127),Z3758⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4899 u8 8) u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1812 u97 97) u103 103),Z7503,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,Z2764,Z4167⟩,⟨⟨Z1148,Z5533,Z1148,Z1148⟩,Z2038,Z2996,Z4506⟩⟩,⟨⟨⟨(R u12 Z155 12),(R (R Z4773 u8 8) u72 72),(R u12 Z155 12),(R u12 Z155 12)⟩,⟨Z1407,Z6578,Z1407,Z1407⟩,(R Z2293 u76 76),Z3467⟩,⟨⟨(R Z561 u76 76),(R (R Z4842 u8 8) u72 72),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1529 93),Z7120,(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u113 Z2511 113),(R (R Z3978 u8 8) u72 72)⟩,⟨⟨(R Z985 u84 84),Z5224,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u98 Z1845 98),Z7636,(R u98 Z1845 98),(R u98 Z1845 98)⟩,Z2797,Z4226⟩,⟨⟨(R Z1200 u119 119),Z5654,(R Z1200 u119 119),(R Z1200 u119 119)⟩,(R u109 Z2115 109),(R u127 Z3044 127),Z4542⟩⟩,⟨⟨⟨Z267,(R (R (R Z4790 u8 8) u72 72) u84 84),Z267,Z267⟩,⟨Z1424,Z6794,Z1424,Z1424⟩,(R (R u109 Z2328 109) u125 125),Z3589⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R (R (R Z4860 u8 8) u72 72) u103 103),(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u93 Z1581 93),Z7240,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u113 (R u98 Z2558 98) 113),(R (R Z4014 u8 8) u72 72)⟩,⟨⟨Z1004,Z5281,Z1004,Z1004⟩,⟨(R Z1946 u34 34),Z7706,(R Z1946 u34 34),(R Z1946 u34 34)⟩,Z2882,Z4347⟩,⟨⟨(R (R Z1248 u72 72) u84 84),Z5722,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,(R u98 Z2180 98),(R u45 (R u29 Z3115 29) 45),(R Z4623 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4698,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1337,Z6002,Z1337,Z1337⟩,Z2242,(R u64 Z3281 64)⟩,⟨⟨(R u65 Z440 65),(R (R Z4811 u8 8) u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1474 29),Z6848,(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u109 Z2365 109),Z3710⟩,⟨⟨(R Z748 u16 16),(R (R Z4884 u8 8) u72 72),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u98 Z1749 98),Z7347,(R u98 Z1749 98),(R u98 Z1749 98)⟩,(R u113 Z2713 113),Z4134⟩,⟨⟨Z1121,(R Z5387 u84 84),Z1121,Z1121⟩,Z1990,Z2979,Z4459⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4759 u8 8) u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1370,Z6270,Z1370,Z1370⟩,(R u12 Z2262 12),Z3433⟩,⟨⟨(R Z506 u76 76),(R (R Z4829 u8 8) u72 72),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u29 Z1501 29),Z6973,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u64 Z2452 64),Z3764⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5080 u84 84) u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1817 u97 97) u103 103),Z7516,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,Z2771,Z4183⟩,⟨⟨Z1155,Z5540,Z1155,Z1155⟩,Z2067,Z3009,Z4518⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R (R Z4777 u8 8) u72 72),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1411,Z6736,Z1411,Z1411⟩,(R u45 Z2302 45),Z3531⟩,⟨⟨(R u12 Z567 12),(R (R Z4846 u8 8) u72 72),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1533 93),Z7175,(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u113 Z2517 113),(R (R (R Z3986 u8 8) u72 72) u84 84)⟩,⟨⟨Z992,Z5243,Z992,Z992⟩,⟨(R u98 Z1856 98),Z7653,(R u98 Z1856 98),(R u98 Z1856 98)⟩,Z2841,Z4234⟩,⟨⟨Z1205,Z5676,Z1205,Z1205⟩,(R Z2158 u34 34),(R u64 Z3070 64),Z4555⟩⟩,⟨⟨⟨Z291,(R (R (R Z4794 u8 8) u72 72) u84 84),Z291,Z291⟩,⟨(R u12 Z1429 12),Z6803,(R u12 Z1429 12),(R u12 Z1429 12)⟩,(R u45 Z2332 45),Z3613⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z4865 u8 8) u72 72),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1591 93),Z7266,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u113 Z2604 113),(R (R Z4022 u8 8) u72 72)⟩,⟨⟨Z1042,(R Z5290 u103 103),Z1042,Z1042⟩,⟨(R u98 Z1951 98),Z7769,(R u98 Z1951 98),(R u98 Z1951 98)⟩,(R (R Z2890 u119 119) u128 128),Z4370⟩,⟨⟨(R (R Z1253 u72 72) u84 84),Z5747,(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,Z2198,(R (R Z3205 u125 125) u128 128),(R Z4635 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u97 97),Z4710,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z1349,Z6182,Z1349,Z1349⟩,Z2248,(R u64 (R Z3286 u63 63) 64)⟩,⟨⟨(R u12 Z462 12),(R (R Z4816 u8 8) u72 72),(R u12 Z462 12),(R u12 Z462 12)⟩,⟨(R u29 Z1483 29),Z6856,(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u45 Z2386 45),Z3719⟩,⟨⟨(R u80 Z813 80),(R (R Z4889 u8 8) u72 72),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u98 (R Z1761 u97 97) 98),(R Z7379 u119 119),(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,Z2742,Z4142⟩,⟨⟨Z1132,(R Z5413 u84 84),Z1132,Z1132⟩,Z2001,Z2987,Z4487⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4764 u8 8) u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1384,Z6358,Z1384,Z1384⟩,Z2274,Z3454⟩,⟨⟨(R Z511 u76 76),(R (R Z4833 u8 8) u72 72),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u29 Z1505 29),Z7055,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u80 Z2479 80),Z3830⟩,⟨⟨(R Z932 u84 84),Z5139,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1825,Z7567,Z1825,Z1825⟩,Z2775,Z4203⟩,⟨⟨Z1170,Z5581,Z1170,Z1170⟩,(R (R Z2078 u72 72) u103 103),(R u127 Z3031 127),Z4526⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(R (R Z4781 u8 8) u72 72),(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1415,Z6758,Z1415,Z1415⟩,(R u109 Z2313 109),Z3566⟩,⟨⟨(R u12 Z575 12),(R (R (R Z4851 u8 8) u72 72) u103 103),(R u12 Z575 12),(R u12 Z575 12)⟩,⟨Z1553,Z7181,Z1553,Z1553⟩,(R u113 Z2550 113),(R (R Z3995 u8 8) u72 72)⟩,⟨⟨Z996,Z5249,Z996,Z996⟩,⟨Z1864,Z7662,Z1864,Z1864⟩,Z2850,Z4246⟩,⟨⟨Z1212,(R Z5685 u103 103),Z1212,Z1212⟩,Z2165,Z3086,Z4583⟩⟩,⟨⟨⟨(R Z296 u72 72),(R (R Z4799 u8 8) u72 72),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1440,Z6812,Z1440,Z1440⟩,(R u45 Z2336 45),Z3619⟩,⟨⟨Z671,(R (R Z4870 u8 8) u72 72),Z671,Z671⟩,⟨(R u127 (R u93 Z1595 93) 127),Z7320,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,(R u113 Z2617 113),(R (R Z4029 u8 8) u72 72)⟩,⟨⟨(R u93 Z1076 93),Z5308,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1960,Z7782,Z1960,Z1960⟩,(R u113 Z2927 113),Z4383⟩,⟨⟨(R u93 Z1281 93),Z5812,(R u93 Z1281 93),(R u93 Z1281 93)⟩,Z2213,(R Z3209 u125 125),Z4651⟩⟩⟩,⟨⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z4722,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1355,Z6241,Z1355,Z1355⟩,(R u12 Z2252 12),Z3335⟩,⟨⟨(R u12 Z475 12),(R (R Z4820 u8 8) u72 72),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u93 Z1487 93),Z6869,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u109 Z2409 109),Z3737⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R (R Z4894 u8 8) u72 72),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨Z1770,Z7494,Z1770,Z1770⟩,Z2751,Z4155⟩,⟨⟨Z1144,Z5521,Z1144,Z1144⟩,Z2032,Z2991,Z4495⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4769 u8 8) u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1396,Z6506,Z1396,Z1396⟩,Z2285,Z3462⟩,⟨⟨(R u12 Z522 12),(R (R Z4838 u8 8) u72 72),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1509 29),Z7083,(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u113 Z2506 113),Z3874⟩,⟨⟨Z959,(R Z5205 u84 84),Z959,Z959⟩,⟨Z1835,Z7575,Z1835,Z1835⟩,Z2780,Z4211⟩,⟨⟨(R Z1196 u119 119),Z5606,(R Z1196 u119 119),(R Z1196 u119 119)⟩,Z2083,(R u127 Z3037 127),Z4534⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R (R Z4786 u8 8) u72 72) u84 84),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u12 Z1419 12),Z6771,(R u12 Z1419 12),(R u12 Z1419 12)⟩,(R u109 Z2318 109),Z3575⟩,⟨⟨(R u12 Z585 12),(R (R Z4855 u8 8) u72 72),(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u29 Z1564 29),Z7227,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 (R u98 Z2554 98) 113),(R (R Z4006 u8 8) u72 72)⟩,⟨⟨Z1000,Z5264,Z1000,Z1000⟩,⟨(R u109 Z1906 109),Z7697,(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2856,(R Z4286 u84 84)⟩,⟨⟨Z1229,Z5702,Z1229,Z1229⟩,(R u98 Z2176 98),Z3093,Z4603⟩⟩,⟨⟨⟨Z300,(R (R Z4803 u8 8) u72 72),Z300,Z300⟩,⟨(R (R Z1460 u76 76) u84 84),Z6822,(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,(R u109 Z2356 109),Z3672⟩,⟨⟨Z696,(R (R Z4874 u8 8) u72 72),Z696,Z696⟩,⟨(R u80 Z1640 80),Z7332,(R u80 Z1640 80),(R u80 Z1640 80)⟩,Z2660,(R (R Z4035 u8 8) u72 72)⟩,⟨⟨Z1107,(R Z5345 u84 84),Z1107,Z1107⟩,⟨Z1966,(R Z7808 u119 119),Z1966,Z1966⟩,Z2946,Z4415⟩,⟨⟨Z1304,(R Z5832 u103 103),Z1304,Z1304⟩,Z2223,(R (R u127 (R (R Z3261 u119 119) u125 125) 127) u128 128),Z4663⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17690 ok17690)
