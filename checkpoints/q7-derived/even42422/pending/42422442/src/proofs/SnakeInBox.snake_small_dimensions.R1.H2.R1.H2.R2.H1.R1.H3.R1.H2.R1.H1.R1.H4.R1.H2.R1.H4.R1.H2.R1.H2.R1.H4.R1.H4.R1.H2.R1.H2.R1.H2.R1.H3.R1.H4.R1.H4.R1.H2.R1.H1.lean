import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1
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
private def s33775 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3358995) (lf 8707908119275567382548) (lf 57349)) (node (lf 253979) (lf 5756068777307456864272) (lf 253979) (lf 253979)) (node (lf 12416622745) (lf 1008918478260371500) (lf 12416622745) (lf 12416622745)) (node (lf 1827037) (lf 891809493645049904) (lf 1827037) (lf 1827037))) (node (node (lf 9740205138888510980100) (lf 3162439) (lf 1098986069003108384) (lf 9740205138888510980100)) (node (lf 8412526040113556504708) (lf 1008906381753237520) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 614467) (lf 1144026468960534600) (lf 614467) (lf 614467)) (node (lf 1990851) (lf 1130533264412213352) (lf 1990851) (lf 1990851))) (node (node (lf 26939175854093) (lf 900799095143686160) (lf 8560226100085774745656) (lf 26939175854093)) (node (lf 8707709976289488486564) (lf 1144014371111223320) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1925323) (lf 1130534357749841932) (lf 1925323) (lf 1925323)) (node (lf 7315497005) (lf 891802890870751240) (lf 7315497005) (lf 7315497005))) (node (node (lf 117108525670533) (lf 963864884029186092) (lf 117108525670533) (lf 117108525670533)) (node (lf 31339638579221) (lf 1144026466007744540) (lf 31339638579221) (lf 31339638579221)) (node (lf 15101206673) (lf 1130512368188047382) (lf 15101206673) (lf 15101206673)) (node (lf 1684411689229533238) (lf 6789077437138304417806) (lf 1684411689229533238) (lf 1684411689229533238)))) (node (node (node (lf 1597575) (lf 3408159) (lf 7231871356900223533078) (lf 1597575)) (node (lf 990878240020267148) (lf 6641530507245635469328) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1564851) (lf 1008916279371300910) (lf 1564851) (lf 1564851)) (node (lf 6241820749) (lf 1130511270958104632) (lf 6241820749) (lf 6241820749))) (node (node (lf 24740957921293) (lf 3342681) (lf 6789194542823244169252) (lf 24740957921293)) (node (lf 15637733541) (lf 7896161305839299887120) (lf 15637733541) (lf 15637733541)) (node (lf 8412670172896167502018) (lf 85222083428360) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638241477) (lf 1108016360619688046) (lf 15638241477) (lf 15638241477))) (node (node (lf 44533509398537) (lf 900827138058944536) (lf 9076861042636729712710) (lf 44533509398537)) (node (lf 91276186993368266130636814) (lf 1144031963297529880) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 114912724082885) (lf 1130512367651176462) (lf 114912724082885) (lf 114912724082885)) (node (lf 140203773452463) (lf 936849882931986440) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 47832447049751) (lf 105565197197364) (lf 47832447049751) (lf 47832447049751)) (node (lf 134702322458773) (lf 1008901984646184990) (lf 134702322458773) (lf 134702322458773)) (node (lf 7852433477) (lf 101165472088096) (lf 7852433477) (lf 7852433477)) (node (lf 9372058511608756486326) (lf 8707610878401625505806) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 4630814725) (lf 3375405) (lf 9003056025554968707094) (lf 4630814725)) (node (lf 999886538786652302) (lf 1008893187613507600) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 499757) (lf 7896125296833490157620) (lf 499757) (lf 499757)) (node (lf 17114603743) (lf 1130517868833275972) (lf 17114603743) (lf 17114603743))) (node (node (lf 95118293049477) (lf 3457393) (lf 9076734923155465437220) (lf 95118293049477)) (node (lf 3154468875) (lf 1144000077459849240) (lf 3154468875) (lf 3154468875)) (node (lf 1646665) (lf 138002668584968) (lf 1646665) (lf 1646665)) (node (lf 7449927719) (lf 738668406630367240) (lf 7449927719) (lf 7449927719))) (node (node (lf 1543675923) (lf 819744752848519196) (lf 1543675923) (lf 1543675923)) (node (lf 8781505959783715651750) (lf 1008900885000323100) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8707854109071898083468) (lf 747682760227078164) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 893009) (lf 1062977062656868360) (lf 893009) (lf 893009))) (node (node (lf 7895918115861830975622) (lf 112163071557699) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 93696104730989123407855638) (lf 7822320294045380313118) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5839052823) (lf 891802896575283236) (lf 5839052823) (lf 5839052823)) (node (lf 1711431637323710524) (lf 8707908115977032499214) (lf 1711431637323710524) (lf 1711431637323710524)))) (node (node (node (lf 2617434119) (lf 3473719) (lf 891809487940616224) (lf 2617434119)) (node (lf 1400995) (lf 7822203192758487072784) (lf 1400995) (lf 1400995)) (node (lf 17114341567) (lf 1144031965310795830) (lf 17114341567) (lf 17114341567)) (node (lf 827459) (lf 1130533262130511942) (lf 827459) (lf 827459))) (node (node (lf 9961448981879765196806) (lf 3441021) (lf 8560172052492199690288) (lf 9961448981879765196806)) (node (lf 90673421184014633310388236) (lf 1144008873553002520) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 5436416009) (lf 747682759690207244) (lf 5436416009) (lf 5436416009)) (node (lf 1621353597059760200) (lf 792716001010696200) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 46732801155093) (lf 810737553727979550) (lf 46732801155093) (lf 46732801155093)) (node (lf 106114751783057) (lf 7527091322972686172188) (lf 106114751783057) (lf 106114751783057)) (node (lf 1071978771065159878) (lf 1071941933398343700) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 9224480056519836713138) (lf 1062926485121400844) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 2214797333) (lf 963880284506996808) (lf 2214797333) (lf 2214797333)) (node (lf 1515577) (lf 7379508371979579588652) (lf 1515577) (lf 1515577)) (node (lf 5839167561) (lf 1130512369261789222) (lf 5839167561) (lf 5839167561)) (node (lf 3482023) (lf 891794094777696276) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 155655) (lf 3277077) (lf 792716001010778134) (lf 155655)) (node (lf 1269907) (lf 6641512492847125954576) (lf 1269907) (lf 1269907)) (node (lf 1581241) (lf 1008905284254859310) (lf 1581241) (lf 1581241)) (node (lf 1810587) (lf 1044931880975925296) (lf 1810587) (lf 1810587))) (node (node (lf 1006739467) (lf 3293511) (lf 1071965570347876384) (lf 1006739467)) (node (lf 10846928735012479320070) (lf 954868683783176208) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1663171) (lf 1144031966518755400) (lf 1663171) (lf 1663171)) (node (lf 7315726437) (lf 1130537662458789992) (lf 7315726437) (lf 7315726437))) (node (node (lf 44531361898505) (lf 139648916652048) (lf 8707755023276515573828) (lf 44531361898505)) (node (lf 8707709976289488437388) (lf 963875883574804504) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 44535388921869) (lf 698139315632504846) (lf 44535388921869) (lf 44535388921869)) (node (lf 130307833233612) (lf 882796790993436680) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 7822230220957885309074) (lf 123158389948460) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 33538930286629) (lf 1144031963565965340) (lf 33538930286629) (lf 33538930286629)) (node (lf 123709085524113) (lf 1062934734277804054) (lf 123709085524113) (lf 123709085524113)) (node (lf 16577880279) (lf 828740400520101902) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 1335443) (lf 3244321) (lf 7231916392896497319958) (lf 1335443)) (node (lf 1302559) (lf 7822122127965194256400) (lf 1302559) (lf 1302559)) (node (lf 1466539) (lf 1144030865262280750) (lf 1466539) (lf 1466539)) (node (lf 6241755165) (lf 1044936279022436408) (lf 6241755165) (lf 6241755165))) (node (node (lf 80999653353768227677749252) (lf 3490139) (lf 8560081973902582349860) (lf 80999653353768227677749252)) (node (lf 12416589989) (lf 139653010292752) (lf 12416589989) (lf 12416589989)) (node (lf 8412670172895966150788) (lf 90170355646472) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906676901) (lf 666609712007053320) (lf 15906676901) (lf 15906676901))) (node (node (lf 82209907429036952849072136) (lf 954870333587488792) (lf 9003074085033454960744) (lf 82209907429036952849072136)) (node (lf 91277957943850287122137102) (lf 864778000342958108) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 121510062301381) (lf 1130531059349127182) (lf 121510062301381) (lf 121510062301381)) (node (lf 909421) (lf 1044942872669356040) (lf 909421) (lf 909421))) (node (node (lf 84023517546408279848181766) (lf 954862087988478004) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 9002839869819446395028) (lf 7896017198347805163550) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 102762974726246480931749908) (lf 138001997414432) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16443580601) (lf 8707655914397899292686) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 11074183301) (lf 3359023) (lf 828752495148040224) (lf 11074183301)) (node (lf 18144022470681) (lf 6715389541134645952528) (lf 18144022470681) (lf 18144022470681)) (node (lf 12953559197) (lf 139653010587700) (lf 12953559197) (lf 12953559197)) (node (lf 14967038111) (lf 1130533261996294212) (lf 14967038111) (lf 14967038111))) (node (node (lf 7526974222789667537028) (lf 3162487) (lf 7674638259462424887334) (lf 7526974222789667537028)) (node (lf 15772000427) (lf 7379409281792660979736) (lf 15772000427) (lf 15772000427)) (node (lf 5436416071) (lf 138004547862536) (lf 5436416071) (lf 5436416071)) (node (lf 16040927463) (lf 936826793187459080) (lf 16040927463) (lf 16040927463))) (node (node (lf 12013707411) (lf 900805692213452828) (lf 12013707411) (lf 12013707411)) (node (lf 8781505959233624260750) (lf 7527055294175667142684) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14966988999) (lf 1130500273425743892) (lf 14966988999) (lf 14966988999)) (node (lf 860209) (lf 1099008059235991560) (lf 860209) (lf 860209))) (node (node (lf 7896026205551422750854) (lf 117660630409302) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 101717107859607) (lf 7896125284738862252062) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804116164807) (lf 1044925283906158628) (lf 135804116164807) (lf 135804116164807)) (node (lf 1148555360443678910) (lf 6124994653782087483412) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 11208351879) (lf 3359035) (lf 1071953475719790624) (lf 11208351879)) (node (lf 55528894341157) (lf 6715425569931664982032) (lf 55528894341157) (lf 55528894341157)) (node (lf 12819226783) (lf 123158725656648) (lf 12819226783) (lf 12819226783)) (node (lf 106994141370981130044981282) (lf 1130537660177088582) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 11745239183) (lf 3383707) (lf 9076680886557006659632) (lf 11745239183)) (node (lf 97318390292621) (lf 1144009973064646680) (lf 97318390292621) (lf 97318390292621)) (node (lf 128106595147973) (lf 828747552983023628) (lf 128106595147973) (lf 128106595147973)) (node (lf 1908937) (lf 1062931982679457800) (lf 1908937) (lf 1908937))) (node (node (lf 86321931657363) (lf 900806791725080606) (lf 86321931657363) (lf 86321931657363)) (node (lf 12953460881) (lf 918839887569453084) (lf 12953460881) (lf 12953460881)) (node (lf 1071978771065127054) (lf 85222217744406) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 7852433461) (lf 6494001588452941152268) (lf 7852433461) (lf 7852433461))) (node (node (lf 31338296188937) (lf 954875276826345539) (lf 31338296188937) (lf 31338296188937)) (node (lf 171527639564312) (lf 7379517379178834346028) (lf 171527639564312) (lf 171527639564312)) (node (lf 1549285556453179416) (lf 1130531060959739942) (lf 1549285556453179416) (lf 1549285556453179416)) (node (lf 3227913) (lf 1098959680723746836) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1106053) (lf 3408153) (lf 1044917583901622294) (lf 1106053)) (node (lf 33537050976269) (lf 7526956208386795044880) (lf 33537050976269) (lf 33537050976269)) (node (lf 516139) (lf 7896026214343152943150) (lf 516139) (lf 516139)) (node (lf 1826971) (lf 1130533260654116912) (lf 1826971) (lf 1826971))) (node (node (lf 13624254603) (lf 3490125) (lf 1071971067906097184) (lf 13624254603)) (node (lf 12282355879) (lf 7527172381168909221904) (lf 12282355879) (lf 12282355879)) (node (lf 97926090784102505085681668) (lf 139653010784332) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7852630117) (lf 1130534364192292972) (lf 7852630117) (lf 7852630117))) (node (node (lf 18143082815497) (lf 734173610880778264) (lf 8707800059272789360708) (lf 18143082815497)) (node (lf 26941189316623) (lf 7896107267041817853976) (lf 26941189316623) (lf 26941189316623)) (node (lf 51132727140365) (lf 738675560569667598) (lf 51132727140365) (lf 51132727140365)) (node (lf 1067481769849749676) (lf 936845484885409800) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1237015) (lf 900815587817930787) (lf 1237015) (lf 1237015)) (node (lf 64324987297813) (lf 7527046288075924013086) (lf 64324987297813) (lf 64324987297813)) (node (lf 14430150867) (lf 1130537656955863062) (lf 14430150867) (lf 14430150867)) (node (lf 17114783927) (lf 1044913185855111182) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 872488965) (lf 3309861) (lf 8781442895090918227990) (lf 872488965)) (node (lf 34636696838159) (lf 6346391609265000529936) (lf 34636696838159) (lf 34636696838159)) (node (lf 2056363) (lf 7379517383576880857140) (lf 2056363) (lf 2056363)) (node (lf 15101304989) (lf 1071957876786708536) (lf 15101304989) (lf 15101304989))) (node (node (lf 112709673787531) (lf 3195235) (lf 9076590807967389319204) (lf 112709673787531)) (node (lf 101166882275492) (lf 6641530511643681980440) (lf 101166882275492) (lf 101166882275492)) (node (lf 12027736542807803314182) (lf 138000520839176) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 9003074085041038983332) (lf 828739301008310280) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 114910844559503) (lf 123158389784600) (lf 114910844559503) (lf 114910844559503)) (node (lf 131403519221927) (lf 7895918118056491204636) (lf 131403519221927) (lf 131403519221927)) (node (lf 130306960629957) (lf 1130534357884059662) (lf 130306960629957) (lf 130306960629957)) (node (lf 7449944145) (lf 936857579513495560) (lf 7449944145) (lf 7449944145))) (node (node (lf 100615985504407) (lf 900819985864613942) (lf 100615985504407) (lf 100615985504407)) (node (lf 31339772796967) (lf 1008906382692761630) (lf 31339772796967) (lf 31339772796967)) (node (lf 134705007206597) (lf 138004547862560) (lf 134705007206597) (lf 134705007206597)) (node (lf 135256306679992) (lf 8707691943194918322190) (lf 135256306679992) (lf 135256306679992)))) (node (node (node (lf 1105927) (lf 3506479) (lf 792724797103849504) (lf 1105927)) (node (lf 10625473221738958618640) (lf 7822194185559232315408) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 864795044384964764) (lf 7527172402059630149686) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 123709958095056) (lf 1130537660042870852) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 7527046286980976582788) (lf 3309943) (lf 7674737338654227218470) (lf 7527046286980976582788)) (node (lf 24741897609229) (lf 1008893188150378520) (lf 24741897609229) (lf 24741897609229)) (node (lf 57729259986953) (lf 135250333057032) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577847527) (lf 792714901499052040) (lf 16577847527) (lf 16577847527))) (node (node (lf 14161436819) (lf 954852741669879836) (lf 14161436819) (lf 14161436819)) (node (lf 3288719377) (lf 1144009973333082140) (lf 3288719377) (lf 3288719377)) (node (lf 16040730767) (lf 1130511268542185492) (lf 16040730767) (lf 16040730767)) (node (lf 1990771) (lf 8707502790911056789516) (lf 1990771) (lf 1990771))) (node (node (lf 31337759301653) (lf 15033958467) (lf 31337759301653) (lf 31337759301653)) (node (lf 105015642742935) (lf 1144030864188538910) (lf 105015642742935) (lf 105015642742935)) (node (lf 122609976533143) (lf 1107975678689460260) (lf 122609976533143) (lf 122609976533143)) (node (lf 3162371) (lf 8707538824106122330132) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13356032135) (lf 3506491) (lf 936849882931986464) (lf 13356032135)) (node (lf 12148121765) (lf 7822230214356251344912) (lf 12148121765) (lf 12148121765)) (node (lf 869299194305118384) (lf 123158994092108) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1876131) (lf 1062963871671484496) (lf 1876131) (lf 1876131))) (node (node (lf 96217938911367) (lf 734173610343907344) (lf 9002902917461288992816) (lf 96217938911367)) (node (lf 97318390243469) (lf 7896017195049270280216) (lf 97318390243469) (lf 97318390243469)) (node (lf 1044949476249747652) (lf 891797947766325260) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 15906726091) (lf 107756703186952) (lf 15906726091) (lf 15906726091))) (node (node (lf 117108525670547) (lf 139648580476958) (lf 117108525670547) (lf 117108525670547)) (node (lf 3557187603) (lf 139650862907420) (lf 3557187603) (lf 3557187603)) (node (lf 5436448785) (lf 1130494776001740822) (lf 5436448785) (lf 5436448785)) (node (lf 16443547861) (lf 8707691942095406694412) (lf 16443547861) (lf 16443547861))) (node (node (lf 84626873552489231146975240) (lf 963886874261880899) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 12953526455) (lf 954868685662224428) (lf 12953526455) (lf 12953526455)) (node (lf 189121637711896) (lf 1130534359494672422) (lf 189121637711896) (lf 189121637711896)) (node (lf 3195149) (lf 8781388850795878055956) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1597573) (lf 3473693) (lf 1107967979624333334) (lf 1597573)) (node (lf 85837127663780156267462668) (lf 1143997877899690000) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1548467) (lf 954868685796442158) (lf 1548467) (lf 1548467)) (node (lf 2056395) (lf 1130537658700693552) (lf 2056395) (lf 2056395))) (node (node (lf 24740152582155) (lf 3359063) (lf 1108015258624950304) (lf 24740152582155)) (node (lf 15503515783) (lf 1144024266179149840) (lf 15503515783) (lf 15503515783)) (node (lf 112713432342661) (lf 139653010866262) (lf 112713432342661) (lf 112713432342661)) (node (lf 7852564517) (lf 1108015261108060268) (lf 7852564517) (lf 7852564517))) (node (node (lf 44532435656717) (lf 819744752580083736) (lf 9076861041537218084932) (lf 44532435656717)) (node (lf 61026049810471) (lf 1144026465739309080) (lf 61026049810471) (lf 61026049810471)) (node (lf 100344237589254090412032012) (lf 828747553117241358) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 17114718443) (lf 1098975073886666760) (lf 17114718443) (lf 17114718443))) (node (node (lf 47832447000599) (lf 123156980588590) (lf 47832447000599) (lf 47832447000599)) (node (lf 134702322573461) (lf 6641611579735509680158) (lf 134702322573461) (lf 134702322573461)) (node (lf 14430134419) (lf 137999849668640) (lf 14430134419) (lf 14430134419)) (node (lf 140204310421719) (lf 6493992582353198022670) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 2483134469) (lf 3227943) (lf 8560226081394077073430) (lf 2483134469)) (node (lf 86441664369572614550798350) (lf 7379409277394614468624) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 4094074925) (lf 7822320306140008218676) (lf 4094074925) (lf 4094074925)) (node (lf 1826911) (lf 1130538758749208632) (lf 1826911) (lf 1826911))) (node (node (lf 112709673787525) (lf 3260777) (lf 8560226089090658467876) (lf 112709673787525)) (node (lf 127555698294950) (lf 7526974227183351070744) (lf 127555698294950) (lf 127555698294950)) (node (lf 13490512007) (lf 138001863180296) (lf 13490512007) (lf 13490512007)) (node (lf 7047274567) (lf 1044912086343319560) (lf 7047274567) (lf 7047274567))) (node (node (lf 936845489248256140) (lf 774708756574732316) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 131403384971407) (lf 7379472334386467536924) (lf 131403384971407) (lf 131403384971407)) (node (lf 8117504253868195217548) (lf 1130485979774369812) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7449747505) (lf 1098987168514752520) (lf 7449747505) (lf 7449747505))) (node (node (lf 118208171532435) (lf 109964049014856) (lf 118208171532435) (lf 118208171532435)) (node (lf 65424767508503) (lf 963875883977457694) (lf 65424767508503) (lf 65424767508503)) (node (lf 990909030104334484) (lf 792723704772952100) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2056435) (lf 8560226076996030562318) (lf 2056435) (lf 2056435)))) (node (node (node (lf 4764803079) (lf 3424565) (lf 936839987327189024) (lf 4764803079)) (node (lf 303139) (lf 6641611572038928285712) (lf 303139) (lf 303139)) (node (lf 4228243487) (lf 7822338321638029361206) (lf 4228243487) (lf 4228243487)) (node (lf 15101313232) (lf 1130517868967493702) (lf 15101313232) (lf 15101313232))) (node (node (lf 25840603750407) (lf 3219847) (lf 8707691961886615994416) (lf 25840603750407)) (node (lf 33538124849165) (lf 7379472332187444281368) (lf 33538124849165) (lf 33538124849165)) (node (lf 7047028805) (lf 1130484879725854732) (lf 7047028805) (lf 7047028805)) (node (lf 16577781927) (lf 1044916484389896200) (lf 16577781927) (lf 16577781927))) (node (node (lf 46731190509587) (lf 123156242333724) (lf 46731190509587) (lf 46731190509587)) (node (lf 106114751783085) (lf 7896017197248293535772) (lf 106114751783085) (lf 106114751783085)) (node (lf 16040845511) (lf 1044920335634071572) (lf 16040845511) (lf 16040845511)) (node (lf 16443662547) (lf 738667307118886924) (lf 16443662547) (lf 16443662547))) (node (node (lf 31337759301641) (lf 918844280247222307) (lf 31337759301641) (lf 31337759301641)) (node (lf 9076653869361651925142) (lf 864786797509853228) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1108007568553951382) (lf 1130504672680280102) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3227907) (lf 747678904554356756) (lf 3227907) (lf 3227907)))) (node (node (node (lf 40133852209159) (lf 3178821) (lf 1107986671322202144) (lf 40133852209159)) (node (lf 15369412773) (lf 7379517363785671557136) (lf 15369412773) (lf 15369412773)) (node (lf 106115624272048) (lf 123159665180758) (lf 106115624272048) (lf 106115624272048)) (node (lf 1892515) (lf 1098992668690514000) (lf 1892515) (lf 1892515))) (node (node (lf 6420178585566483398790) (lf 783715955024183312) (lf 8707908134668730171440) (lf 6420178585566483398790)) (node (lf 130304007577741) (lf 7379517368183718068248) (lf 130304007577741) (lf 130304007577741)) (node (lf 1663051) (lf 1130531059214909452) (lf 1663051) (lf 1663051)) (node (lf 1941613) (lf 129749620097032) (lf 1941613) (lf 1941613))) (node (node (lf 99516071190661) (lf 107215270019116) (lf 99516071190661) (lf 99516071190661)) (node (lf 12282388627) (lf 1008916278163341340) (lf 12282388627) (lf 12282388627)) (node (lf 15101206733) (lf 1130504671606538262) (lf 15101206733) (lf 15101206733)) (node (lf 2023543) (lf 8707800028486463782924) (lf 2023543) (lf 2023543))) (node (node (lf 12349284502) (lf 139652204494915) (lf 12349284502) (lf 12349284502)) (node (lf 1515703) (lf 1008916279237083180) (lf 1515703) (lf 1515703)) (node (lf 778323) (lf 828759098861748272) (lf 778323) (lf 778323)) (node (lf 3375377) (lf 8560081965106489327636) (lf 3375377) (lf 3375377)))))) (node (node (node (node (node (lf 90117) (lf 3424531) (lf 9076861015148939018260) (lf 90117)) (node (lf 221203) (lf 5829855753602429288464) (lf 221203) (lf 221203)) (node (lf 1515701) (lf 1144026467081486380) (lf 1515701) (lf 1515701)) (node (lf 1810643) (lf 1130512369932877872) (lf 1810643) (lf 1810643))) (node (node (lf 9740205143286557491204) (lf 3211591) (lf 936857579513495584) (lf 9740205143286557491204)) (node (lf 1368103) (lf 1144014370574352400) (lf 1368103) (lf 1368103)) (node (lf 680003) (lf 7896161336625625464904) (lf 680003) (lf 680003)) (node (lf 1990819) (lf 1071984265065775208) (lf 1990819) (lf 1990819))) (node (node (lf 44531361898509) (lf 900827137522073616) (lf 9076861034940148318264) (lf 44531361898509)) (node (lf 8707655931444491223180) (lf 900825488791502872) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1663115) (lf 1130537656284774412) (lf 1663115) (lf 1663115)) (node (lf 7315497005) (lf 936838887815544840) (lf 7315497005) (lf 7315497005))) (node (node (lf 117110136348821) (lf 123156845396003) (lf 117110136348821) (lf 117110136348821)) (node (lf 29140480991253) (lf 7896161312436369653788) (lf 29140480991253) (lf 29140480991253)) (node (lf 123709085556937) (lf 936833944711200790) (lf 123709085556937) (lf 123709085556937)) (node (lf 13798700558169410289718) (lf 738668406630514702) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 1204363) (lf 3440927) (lf 7305658333195195957270) (lf 1204363)) (node (lf 990895282651873428) (lf 864776900026007568) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1564843) (lf 1144024268192415790) (lf 1564843) (lf 1564843)) (node (lf 761941) (lf 891813891691561016) (lf 761941) (lf 761941))) (node (node (lf 42333143965709) (lf 3359067) (lf 7231916400593078714404) (lf 42333143965709)) (node (lf 12416589991) (lf 1144030863249014800) (lf 12416589991) (lf 12416589991)) (node (lf 7822338331541218279556) (lf 85222217662472) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638241445) (lf 1130538762373087342) (lf 15638241445) (lf 15638241445))) (node (node (lf 44533509529617) (lf 918823944382414872) (lf 8707908152260916215888) (lf 44533509529617)) (node (lf 91277957943850287122169894) (lf 139653010358296) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 114912724082829) (lf 936833944174329870) (lf 114912724082829) (lf 114912724082829)) (node (lf 17114718383) (lf 1062950674377408520) (lf 17114718383) (lf 17114718383))) (node (node (lf 84022336846697872777953286) (lf 900818886352986164) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 6936804533563976614036) (lf 1144009973467299870) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5704818709) (lf 138001057775648) (lf 5704818709) (lf 5704818709)) (node (lf 16577896681) (lf 6789194530728616263694) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 10000375941) (lf 3391789) (lf 9076861016248450646038) (lf 10000375941)) (node (lf 999903581552459926) (lf 1144001176434622480) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 499741) (lf 1144026467618357300) (lf 499741) (lf 499741)) (node (lf 15101321375) (lf 1044942876092203076) (lf 15101321375) (lf 15101321375))) (node (node (lf 112711552835717) (lf 3482023) (lf 8707908128071660404772) (lf 112711552835717)) (node (lf 7181033515) (lf 6641539518842936737816) (lf 7181033515) (lf 7181033515)) (node (lf 4899528773) (lf 127553751547912) (lf 4899528773) (lf 4899528773)) (node (lf 7986798663) (lf 792711602964119560) (lf 7986798663) (lf 7986798663))) (node (node (lf 5570207763) (lf 105564056289308) (lf 5570207763) (lf 5570207763)) (node (lf 8781442908838841073806) (lf 1144008873821437980) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14027415751) (lf 1130494775867523092) (lf 14027415751) (lf 14027415751)) (node (lf 892977) (lf 1071984262045827080) (lf 892977) (lf 892977))) (node (node (lf 7896026205551489900690) (lf 112163273834572) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 93696104730988573316399126) (lf 7896107270340352737310) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 7986667543) (lf 1130512369127571492) (lf 7986667543) (lf 7986667543)) (node (lf 140204310388959) (lf 9076861011850404134926) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 4764917767) (lf 3178809) (lf 936845484885409824) (lf 4764917767)) (node (lf 1466531) (lf 7895990169053459496976) (lf 1466531) (lf 1466531)) (node (lf 12819292335) (lf 139653010604086) (lf 12819292335) (lf 12819292335)) (node (lf 827427) (lf 1071965573368102982) (lf 827427) (lf 827427))) (node (node (lf 9731956875) (lf 3473789) (lf 8707746005082144538672) (lf 9731956875)) (node (lf 90673421238059478307651596) (lf 864786796167675928) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 57729796874249) (lf 1130494775330652172) (lf 57729796874249) (lf 57729796874249)) (node (lf 1908967) (lf 828744798566531080) (lf 1908967) (lf 1908967))) (node (node (lf 29139004465157) (lf 819744752982736926) (lf 29139004465157) (lf 29139004465157)) (node (lf 12953460909) (lf 7896026204447548293148) (lf 12953460909) (lf 12953460909)) (node (lf 999913480043151502) (lf 1130534358286712852) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 2007157) (lf 6493992581253686394892) (lf 2007157) (lf 2007157))) (node (node (lf 31337759285257) (lf 139651399090243) (lf 31337759285257) (lf 31337759285257)) (node (lf 31339772813337) (lf 7527082324569524437036) (lf 31339772813337) (lf 31339772813337)) (node (lf 5839167513) (lf 936839992360697894) (lf 5839167513) (lf 5839167513)) (node (lf 3514795) (lf 1044916484389994516) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 286727) (lf 3162391) (lf 828744798566613014) (lf 286727)) (node (lf 1269899) (lf 6715299469142098378768) (lf 1269899) (lf 1269899)) (node (lf 12953526425) (lf 1144013273075974190) (lf 12953526425) (lf 12953526425)) (node (lf 1827027) (lf 1130531061630828592) (lf 1827027) (lf 1827027))) (node (node (lf 2885804043) (lf 3342663) (lf 1107994367903711264) (lf 2885804043)) (node (lf 10847144907794593103878) (lf 963875883037933584) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1728707) (lf 139653010751560) (lf 1728707) (lf 1728707)) (node (lf 7852597349) (lf 1108013062084804712) (lf 7852597349) (lf 7852597349))) (node (node (lf 26940249612303) (lf 139647640952848) (lf 8781541999571487998020) (lf 26940249612303)) (node (lf 1433647) (lf 123158188458008) (lf 1433647) (lf 1433647)) (node (lf 42336231399437) (lf 1130484879860072462) (lf 42336231399437) (lf 42336231399437)) (node (lf 130307833233580) (lf 891803990382395400) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 7822230218758660702340) (lf 139649520787500) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 31339638464533) (lf 139653010391068) (lf 31339638464533) (lf 31339638464533)) (node (lf 1008921229187940496) (lf 1130533258909286422) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16577880247) (lf 882783596853854222) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 1597587) (lf 3178789) (lf 7674638250666331865110) (lf 1597587)) (node (lf 18144022421519) (lf 7895909104260166680592) (lf 18144022421519) (lf 18144022421519)) (node (lf 1466523) (lf 1008923975952810030) (lf 1466523) (lf 1466523)) (node (lf 761885) (lf 1130531062167699512) (lf 761885) (lf 761885))) (node (node (lf 81000834017446539126980612) (lf 3539291) (lf 8707655926492527198244) (lf 81000834017446539126980612)) (node (lf 15637815461) (lf 5829873772398985314328) (lf 15637815461) (lf 15637815461)) (node (lf 1630279) (lf 91269867290632) (lf 1630279) (lf 1630279)) (node (lf 16443547845) (lf 76967961526280) (lf 16443547845) (lf 16443547845))) (node (node (lf 82209907429036952849055752) (lf 963859940656201752) (lf 9076861061328427384936) (lf 82209907429036952849055752)) (node (lf 97318524510351) (lf 7379409283991684235292) (lf 97318524510351) (lf 97318524510351)) (node (lf 130306155323589) (lf 1062934733740933134) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449976913) (lf 1062957271447273480) (lf 7449976913) (lf 7449976913))) (node (node (lf 87421443301523) (lf 963869282075697204) (lf 87421443301523) (lf 87421443301523)) (node (lf 9002857884217955877012) (lf 1008905283181117470) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134704470319301) (lf 127553751547936) (lf 134704470319301) (lf 134704470319301)) (node (lf 16510779624) (lf 8781442890692871716878) (lf 16510779624) (lf 16510779624)))) (node (node (node (lf 13221666949) (lf 3408175) (lf 891802890870751264) (lf 13221666949)) (node (lf 18144022470673) (lf 864785696119160848) (lf 18144022470673) (lf 18144022470673)) (node (lf 12685058221) (lf 900825490804768822) (lf 12685058221) (lf 12685058221)) (node (lf 2089183) (lf 1071964473856475204) (lf 2089183) (lf 2089183))) (node (node (lf 7527046280383705464964) (lf 3211639) (lf 8560081975002093977638) (lf 7527046280383705464964)) (node (lf 15771984011) (lf 7526983234382605828120) (lf 15771984011) (lf 15771984011)) (node (lf 44535120453641) (lf 130852286480392) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577798375) (lf 1062927584632881160) (lf 16577798375) (lf 16577798375))) (node (node (lf 14161191059) (lf 900827138327379996) (lf 14161191059) (lf 14161191059)) (node (lf 1450033) (lf 7822203199355556839452) (lf 1450033) (lf 1450033)) (node (lf 16040730823) (lf 828747553519894548) (lf 16040730823) (lf 16040730823)) (node (lf 7047094321) (lf 1108015258624950280) (lf 7047094321) (lf 7047094321))) (node (node (lf 1253401) (lf 117660629778499) (lf 1253401) (lf 1253401)) (node (lf 135802102669463) (lf 1144026466141962270) (lf 135802102669463) (lf 135802102669463)) (node (lf 118211661586583) (lf 1062939682415673380) (lf 118211661586583) (lf 118211661586583)) (node (lf 1148555360443547838) (lf 6493929535256949604372) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 13355835527) (lf 3391803) (lf 1107982273275625504) (lf 13355835527)) (node (lf 10773132750418740527108) (lf 864790094165737488) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 17114325167) (lf 139651400073288) (lf 17114325167) (lf 17114325167)) (node (lf 1892581) (lf 1130538759688732742) (lf 1892581) (lf 1892581))) (node (node (lf 96217938911371) (lf 734170311808974864) (lf 7674737344151785357360) (lf 96217938911371)) (node (lf 130304007577771) (lf 6715425574329711493144) (lf 130304007577771) (lf 130304007577771)) (node (lf 128107132035271) (lf 1130504670935449612) (lf 128107132035271) (lf 128107132035271)) (node (lf 1925227) (lf 90162369658888) (lf 1925227) (lf 1925227))) (node (node (lf 99516071190675) (lf 954849988058832926) (lf 99516071190675) (lf 99516071190675)) (node (lf 864788446912544912) (lf 954868684588482588) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1071978770662473870) (lf 738675561106538518) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 13724904574675183108148) (lf 8707610877302113878028) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 2214797321) (lf 963882476215304259) (lf 2214797321) (lf 2214797321)) (node (lf 106115288719541) (lf 1008906383632285740) (lf 106115288719541) (lf 106115288719541)) (node (lf 189121772027928) (lf 1062940781927301158) (lf 189121772027928) (lf 189121772027928)) (node (lf 3260681) (lf 6125057704176870785044) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1138821) (lf 3375389) (lf 1062931982679539734) (lf 1138821)) (node (lf 85837127537679366701088780) (lf 7822104113566684741648) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 417835) (lf 1008906383766503470) (lf 417835) (lf 417835)) (node (lf 1728715) (lf 1071953478740197424) (lf 1728715) (lf 1728715))) (node (node (lf 11476787339) (lf 3244369) (lf 1062977062656868384) (lf 11476787339)) (node (lf 11745419399) (lf 7822320286348798918672) (lf 11745419399) (lf 11745419399)) (node (lf 97926681079912863791333380) (lf 1008923978502946900) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315693637) (lf 1099008061853302892) (lf 7315693637) (lf 7315693637))) (node (node (lf 26939175837705) (lf 774708756306296856) (lf 8707908145663846449220) (lf 26939175837705)) (node (lf 61026184060967) (lf 1008916277894905880) (lf 61026184060967) (lf 61026184060967)) (node (lf 59928820162573) (lf 747682759824424974) (lf 59928820162573) (lf 59928820162573)) (node (lf 130307430383788) (lf 1044931877552914440) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 47830433718291) (lf 900815593925050414) (lf 47830433718291) (lf 47830433718291)) (node (lf 93091568025198314593337364) (lf 7822194193255813709854) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16309199059) (lf 1130538756467507222) (lf 16309199059) (lf 16309199059)) (node (lf 16577781975) (lf 1062927584633028622) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1409359877) (lf 3326245) (lf 7674674279463350894614) (lf 1409359877)) (node (lf 52228882882575) (lf 6420178585559972954128) (lf 52228882882575) (lf 52228882882575)) (node (lf 2056347) (lf 1008906384169156660) (lf 2056347) (lf 2056347)) (node (lf 14832804045) (lf 1130534360702631992) (lf 14832804045) (lf 14832804045))) (node (node (lf 95118293049483) (lf 3309923) (lf 7674674287159932289060) (lf 95118293049483)) (node (lf 1044936280432230564) (lf 6715317487938654404632) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 98531217821732469624815622) (lf 101165472088072) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892455) (lf 882782497342062600) (lf 1892455) (lf 1892455))) (node (node (lf 114910844559501) (lf 139648916717592) (lf 114910844559501) (lf 114910844559501)) (node (lf 105015240155279) (lf 1008893188418813980) (lf 105015240155279) (lf 105015240155279)) (node (lf 121509793800333) (lf 1098963530759962638) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449944113) (lf 1044943972181000200) (lf 7449944113) (lf 7449944113))) (node (node (lf 118208171548823) (lf 123157517459510) (lf 118208171548823) (lf 118208171548823)) (node (lf 65424767508531) (lf 900825489194156062) (lf 65424767508531) (lf 65424767508531)) (node (lf 121510330671253) (lf 130852286480416) (lf 121510330671253) (lf 121510330671253)) (node (lf 16510681272) (lf 7305793436785970806798) (lf 16510681272) (lf 16510681272)))) (node (node (node (lf 1006706695) (lf 3244337) (lf 828753594659684384) (lf 1006706695)) (node (lf 10625473221738958618640) (lf 7895981161854204739600) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 1564735) (lf 7822320307239519846454) (lf 1564735) (lf 1564735)) (node (lf 123709958095056) (lf 1107993270875504708) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 1171471) (lf 3342711) (lf 8707908129171172032550) (lf 1171471)) (node (lf 26941055082509) (lf 1144001176971493400) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436416069) (lf 138005219033096) (lf 5436416069) (lf 5436416069)) (node (lf 16040911047) (lf 828743699054886920) (lf 16040911047) (lf 16040911047))) (node (node (lf 7748434236364146507923) (lf 954848888547205148) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3288702993) (lf 864790094971043868) (lf 3288702993) (lf 3288702993)) (node (lf 16040681671) (lf 891797948303196180) (lf 16040681671) (lf 16040681671)) (node (lf 7986913395) (lf 666609712812425228) (lf 7986913395) (lf 7986913395))) (node (node (lf 1677910037) (lf 15033983168) (lf 1677910037) (lf 1677910037)) (node (lf 135801968320663) (lf 1008923974879068190) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804116066455) (lf 792724804284579878) (lf 135804116066455) (lf 135804116066455)) (node (lf 3187075) (lf 9002686729286012026900) (lf 3187075) (lf 3187075)))) (node (node (node (lf 891803995751956615) (lf 3522875) (lf 1044936275599491104) (lf 891803995751956615)) (node (lf 11611185285) (lf 7896017190651223769104) (lf 11611185285) (lf 11611185285)) (node (lf 869299194305118384) (lf 139651668508748) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1925351) (lf 1130533262801600592) (lf 1925351) (lf 1925351))) (node (node (lf 10671480967) (lf 774708755769425936) (lf 8560226095687728234544) (lf 10671480967)) (node (lf 130304007577765) (lf 1008905282778464280) (lf 130304007577765) (lf 130304007577765)) (node (lf 127556839325892) (lf 936833944040112140) (lf 127556839325892) (lf 127556839325892)) (node (lf 15906726059) (lf 108856349032456) (lf 15906726059) (lf 15906726059))) (node (node (lf 86321931657349) (lf 783720904101576748) (lf 86321931657349) (lf 86321931657349)) (node (lf 12282405043) (lf 7527172387765978988572) (lf 12282405043) (lf 12282405043)) (node (lf 5436416017) (lf 792718756635082774) (lf 5436416017) (lf 5436416017)) (node (lf 16443547829) (lf 7305793435686459179020) (lf 16443547829) (lf 16443547829))) (node (node (lf 101715094462613) (lf 123159530725460) (lf 101715094462613) (lf 101715094462613)) (node (lf 106115288719513) (lf 123158188621868) (lf 106115288719513) (lf 106115288719513)) (node (lf 778333) (lf 1130537658029604902) (lf 778333) (lf 778333)) (node (lf 3244301) (lf 9002758786880050085908) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1138823) (lf 3490077) (lf 6493992586751244533782) (lf 1138823)) (node (lf 103914386137229) (lf 5829873768000938803216) (lf 103914386137229) (lf 103914386137229)) (node (lf 1548459) (lf 963875885051199534) (lf 1548459) (lf 1548459)) (node (lf 1663131) (lf 1107982275759226928) (lf 1663131) (lf 1663131))) (node (node (lf 24740957888523) (lf 3178841) (lf 6494001601647080685604) (lf 24740957888523)) (node (lf 8486322024707295297670) (lf 7822338300747308433424) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 125908377215173) (lf 85221546491912) (lf 125908377215173) (lf 125908377215173)) (node (lf 6778560549) (lf 1130538762238869612) (lf 6778560549) (lf 6778560549))) (node (node (lf 44533509398541) (lf 105564056256536) (lf 8560226107782356140102) (lf 44533509398541)) (node (lf 34637770711055) (lf 1008922874964770840) (lf 34637770711055) (lf 34637770711055)) (node (lf 100344827885064449117683724) (lf 1130504671069667342) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 140203773485231) (lf 1107982273275625480) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 30238650327059) (lf 123158389964846) (lf 30238650327059) (lf 30238650327059)) (node (lf 101716973625493) (lf 7379481342685233922078) (lf 101716973625493) (lf 101716973625493)) (node (lf 8929188018558074372242) (lf 96767425511456) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 140204310421687) (lf 7674584203072756809742) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 4630618117) (lf 3260711) (lf 8707800033984021921814) (lf 4630618117)) (node (lf 86441664369572064459407374) (lf 7526983229984559317008) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4094074909) (lf 1008916279773954100) (lf 4094074909) (lf 4094074909)) (node (lf 6376054815) (lf 891820488761327684) (lf 6376054815) (lf 6376054815))) (node (node (lf 95118293082253) (lf 3309929) (lf 8707800041680603316260) (lf 95118293082253)) (node (lf 127555698294948) (lf 7822122132363240767512) (lf 127555698294948) (lf 127555698294948)) (node (lf 15503909063) (lf 108862053597192) (lf 15503909063) (lf 15503909063)) (node (lf 7047274535) (lf 1062926485121237000) (lf 7047274535) (lf 7047274535))) (node (node (lf 114361021636750) (lf 878296495806578716) (lf 114361021636750) (lf 114361021636750)) (node (lf 131404458746023) (lf 7527046286976412385308) (lf 131404458746023) (lf 131404458746023)) (node (lf 8707800064226900869260) (lf 85222083526676) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 893033) (lf 1107994367903711240) (lf 893033) (lf 893033))) (node (node (lf 118208171532423) (lf 109964048269379) (lf 118208171532423) (lf 118208171532423)) (node (lf 30239992635415) (lf 123158188507166) (lf 30239992635415) (lf 30239992635415)) (node (lf 1098999269653364884) (lf 1130500274499485732) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2056427) (lf 8707800029585975410702) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1543626759) (lf 3359031) (lf 1062940778772611104) (lf 1543626759)) (node (lf 319523) (lf 6715398548333900709904) (lf 319523) (lf 319523)) (node (lf 12953575607) (lf 7896125297933001785398) (lf 12953575607) (lf 12953575607)) (node (lf 15101296848) (lf 1044943975603830854) (lf 15101296848) (lf 15101296848))) (node (node (lf 81604190059559036492267526) (lf 3375485) (lf 9076626843361478115376) (lf 81604190059559036492267526)) (node (lf 59927477723173) (lf 7527046284777389129752) (lf 59927477723173) (lf 59927477723173)) (node (lf 4899512329) (lf 698140415009931276) (lf 4899512329) (lf 4899512329)) (node (lf 15503777959) (lf 1062930883167813640) (lf 15503777959) (lf 15503777959))) (node (node (lf 46732801122323) (lf 123155771842588) (lf 46732801122323) (lf 46732801122323)) (node (lf 97318524526737) (lf 1008905283046899740) (lf 97318524526737) (lf 97318524526737)) (node (lf 14966907023) (lf 1130531059751780372) (lf 14966907023) (lf 14966907023)) (node (lf 16443662515) (lf 792710503452639244) (lf 16443662515) (lf 16443662515))) (node (node (lf 1677910025) (lf 918844288233209928) (lf 1677910025) (lf 1677910025)) (node (lf 9076626847213796245654) (lf 7527055302971760164908) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1108003719927611542) (lf 882796796832153638) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3285391) (lf 792714901499150356) (lf 3285391) (lf 3285391)))) (node (node (node (lf 40133852274697) (lf 3195205) (lf 891820483057057824) (lf 40133852274697)) (node (lf 15369281669) (lf 7527091316375616405520) (lf 15369281669) (lf 15369281669)) (node (lf 106115490054320) (lf 139652339597398) (lf 106115490054320) (lf 106115490054320)) (node (lf 1990891) (lf 1130537660848177232) (lf 1990891) (lf 1990891))) (node (node (lf 1187857) (lf 105564056190992) (lf 9003074054247129382960) (lf 1187857)) (node (lf 103915460010125) (lf 7527091320773662916632) (lf 103915460010125) (lf 103915460010125)) (node (lf 1679563) (lf 1062934733606715404) (lf 1679563) (lf 1679563)) (node (lf 893029) (lf 134148203479048) (lf 893029) (lf 893029))) (node (node (lf 117108257235077) (lf 918828892922937388) (lf 117108257235077) (lf 117108257235077)) (node (lf 16308953267) (lf 1144024266984456220) (lf 16308953267) (lf 16308953267)) (node (lf 14027432081) (lf 882790749182656534) (lf 14027432081) (lf 14027432081)) (node (lf 65428660084791) (lf 9076861010750892507148) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 12349284500) (lf 123159665205334) (lf 12349284500) (lf 12349284500)) (node (lf 12953526453) (lf 1144024268058198060) (lf 12953526453) (lf 12953526453)) (node (lf 778315) (lf 1130504673351368752) (lf 778315) (lf 778315)) (node (lf 3408145) (lf 7231952420594004721684) (lf 3408145) (lf 3408145)))))) (node (node (node (node (node (lf 155653) (lf 3522835) (lf 738672804677025814) (lf 155653)) (node (lf 1286299) (lf 6346364587667236257808) (lf 1286299) (lf 1286299)) (node (lf 12416622745) (lf 1008923975818592300) (lf 12416622745) (lf 12416622745)) (node (lf 1810635) (lf 936845489918836784) (lf 1810635) (lf 1810635))) (node (node (lf 9740205143287027277830) (lf 3227975) (lf 1044943972181000224) (lf 9740205143287027277830)) (node (lf 30239724199943) (lf 900825488254631952) (lf 30239724199943) (lf 30239724199943)) (node (lf 1614019) (lf 1144030867007111240) (lf 1614019) (lf 1614019)) (node (lf 8929278100447367282850) (lf 1130534363923857512) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 18143082831881) (lf 123156242235408) (lf 7674737355146901635140) (lf 18143082831881)) (node (lf 8707709976289488486540) (lf 918839887301017624) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15772246155) (lf 1107970729880502284) (lf 15772246155) (lf 15772246155)) (node (lf 130307900154029) (lf 1062939679260966920) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 6641530511650192507012) (lf 123156846370860) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 64324987412517) (lf 1008922875233206300) (lf 64324987412517) (lf 64324987412517)) (node (lf 114912724066449) (lf 1044920335768289302) (lf 114912724066449) (lf 114912724066449)) (node (lf 1684411688424226870) (lf 747675606019473422) (lf 1684411688424226870) (lf 1684411688424226870)))) (node (node (node (lf 1335435) (lf 3473695) (lf 8707610882799672016918) (lf 1335435)) (node (lf 990895282651873420) (lf 7379400270195359711248) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1564827) (lf 7896125293534955274286) (lf 1564827) (lf 1564827)) (node (lf 6241820701) (lf 1130512370469748792) (lf 6241820701) (lf 6241820701))) (node (node (lf 42334217707533) (lf 3391835) (lf 7305703376888051138596) (lf 42334217707533)) (node (lf 15637815463) (lf 1008923973939544080) (lf 15637815463) (lf 15637815463)) (node (lf 8412634141899923931268) (lf 137998775795720) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443613413) (lf 1130538762775740532) (lf 16443613413) (lf 16443613413))) (node (node (lf 82208726765350394861289480) (lf 954852741401444376) (lf 9076861048134287851600) (lf 82208726765350394861289480)) (node (lf 91277957880799342247591950) (lf 6346391615862070296604) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 130305886871749) (lf 1130517865209397262) (lf 130305886871749) (lf 130305886871749)) (node (lf 1144045712696983726) (lf 891820483057057800) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 84023517438318590189256710) (lf 900827139937992756) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9002857885867424759972) (lf 7379508364282998194206) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 7852433429) (lf 107762541953056) (lf 7852433429) (lf 7852433429)) (node (lf 16577896633) (lf 7674638246268285353998) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 11074117765) (lf 3457325) (lf 747687700647411744) (lf 11074117765)) (node (lf 999903581552459918) (lf 6420241635954756255760) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12953559221) (lf 1008922876843819060) (lf 12953559221) (lf 12953559221)) (node (lf 1827031) (lf 1130531062973005892) (lf 1827031) (lf 1827031))) (node (node (lf 112711552966797) (lf 3506547) (lf 8781695104366632828964) (lf 112711552966797)) (node (lf 11745468587) (lf 6715326495137909162008) (lf 11745468587) (lf 11745468587)) (node (lf 57729259987013) (lf 138004279394312) (lf 57729259987013) (lf 57729259987013)) (node (lf 7986798631) (lf 882783596853706760) (lf 7986798631) (lf 7986798631))) (node (node (lf 82814444134824463330082835) (lf 105563585798172) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 8781505959783715651726) (lf 864786796436111388) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16040730827) (lf 792714901499109396) (lf 16040730827) (lf 16040730827)) (node (lf 7315529777) (lf 1099005860212703240) (lf 7315529777) (lf 7315529777))) (node (node (lf 7896026202252887867526) (lf 116561118781524) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 135802102669491) (lf 1008916278297559070) (lf 135802102669491) (lf 135802102669491)) (node (lf 65426780905495) (lf 936838892849070116) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204310388927) (lf 675621310113693716) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 4765048839) (lf 3211577) (lf 1044931877552914464) (lf 4765048839)) (node (lf 1351717) (lf 1008901983706660880) (lf 1351717) (lf 1351717)) (node (lf 12819292319) (lf 918844288031883336) (lf 12819292319) (lf 12819292319)) (node (lf 942183) (lf 1130534361642156102) (lf 942183) (lf 942183))) (node (node (lf 9731956871) (lf 3506557) (lf 8781532981377116962864) (lf 9731956871)) (node (lf 90673421238059478307602444) (lf 7895990173451506008088) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 7047028745) (lf 792718755963994124) (lf 7047028745) (lf 7047028745)) (node (lf 15638241481) (lf 891795194289242120) (lf 15638241481) (lf 15638241481))) (node (node (lf 46732801187861) (lf 105564056305694) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879686289) (lf 1008906382558543900) (lf 11879686289) (lf 11879686289)) (node (lf 1071971074081079438) (lf 1098963531162615828) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 7852679221) (lf 7674584201973245181964) (lf 7852679221) (lf 7852679221))) (node (node (lf 1677893641) (lf 139651400097864) (lf 1677893641) (lf 1677893641)) (node (lf 1405154423445291032) (lf 1008905284120641580) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 5839069209) (lf 1130517866820010022) (lf 5839069209) (lf 5839069209)) (node (lf 3178761) (lf 1062930883167911956) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 548871) (lf 3277079) (lf 891795194289324054) (lf 548871)) (node (lf 1286173) (lf 864774701002719248) (lf 1286173) (lf 1286173)) (node (lf 1515673) (lf 7379517380278345973806) (lf 1515673) (lf 1515673)) (node (lf 1827019) (lf 1062946276330831899) (lf 1827019) (lf 1827019))) (node (node (lf 5033517067) (lf 3391821) (lf 1044949469739221024) (lf 5033517067)) (node (lf 10847144912192639614982) (lf 123158188392464) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1613893) (lf 1144030867275546700) (lf 1613893) (lf 1613893)) (node (lf 7047258181) (lf 1130538761970434152) (lf 7047258181) (lf 7047258181))) (node (node (lf 44532435656719) (lf 734172511369134104) (lf 9002902928456405270596) (lf 44532435656719)) (node (lf 26941189349415) (lf 139650862874648) (lf 26941189349415) (lf 26941189349415)) (node (lf 59928820162629) (lf 85221680873486) (lf 59928820162629) (lf 59928820162629)) (node (lf 1067481769849749676) (lf 882802288551657480) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 7822230220957683957892) (lf 810743601377476654) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 64325255864357) (lf 6420241643651337650206) (lf 64325255864357) (lf 64325255864357)) (node (lf 5839167571) (lf 1071941933532561430) (lf 5839167571) (lf 5839167571)) (node (lf 17114783975) (lf 891790796242812942) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 7158066364012550996100) (lf 3195173) (lf 8560081966206000955414) (lf 7158066364012550996100)) (node (lf 34636831121423) (lf 1008892088101863440) (lf 34636831121423) (lf 34636831121423)) (node (lf 2056371) (lf 1144031964773924910) (lf 2056371) (lf 2056371)) (node (lf 15101305045) (lf 1062950677531951160) (lf 15101305045) (lf 15101305045))) (node (node (lf 86321394720907) (lf 3318163) (lf 8781442902787499622436) (lf 86321394720907)) (node (lf 15637880997) (lf 6346382606463792283672) (lf 15637880997) (lf 15637880997)) (node (lf 12027736550504451858498) (lf 137999849668616) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16443547813) (lf 747674506507681800) (lf 16443547813) (lf 16443547813))) (node (node (lf 97316511015053) (lf 963853888912908312) (lf 9076870070726705397868) (lf 97316511015053)) (node (lf 131403519221931) (lf 7526983236581629083676) (lf 131403519221931) (lf 131403519221931)) (node (lf 114912724033677) (lf 1130533258372415502) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449976881) (lf 1071964470836232200) (lf 7449976881) (lf 7449976881))) (node (node (lf 100615582834835) (lf 123157383241780) (lf 100615582834835) (lf 100615582834835)) (node (lf 9002857885867424645268) (lf 7527091324072197799966) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 117112149942421) (lf 138004279394336) (lf 117112149942421) (lf 117112149942421)) (node (lf 135256306679992) (lf 9076590795872761413646) (lf 135256306679992) (lf 135256306679992)))) (node (node (node (lf 13221798021) (lf 3440943) (lf 936838887815544864) (lf 13221798021)) (node (lf 18144022437905) (lf 7379472327789397770256) (lf 18144022437905) (lf 18144022437905)) (node (lf 12685058205) (lf 963875885588070454) (lf 12685058205) (lf 12685058205)) (node (lf 1826975) (lf 1130534361507938372) (lf 1826975) (lf 1826975))) (node (node (lf 7527046286980976582794) (lf 3252619) (lf 8707655927592038826022) (lf 7527046286980976582794)) (node (lf 8633859947400709554314) (lf 7822131139562495524888) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7047028807) (lf 138004682096648) (lf 7047028807) (lf 7047028807)) (node (lf 15638257863) (lf 675621309442588680) (lf 15638257863) (lf 15638257863))) (node (node (lf 12013723795) (lf 918820090991370268) (lf 12013723795) (lf 12013723795)) (node (lf 26941189365777) (lf 7895990175650529263644) (lf 26941189365777) (lf 26941189365777)) (node (lf 14027382927) (lf 1130504671472320532) (lf 14027382927) (lf 14027382927)) (node (lf 663601) (lf 6493893502061884063756) (lf 663601) (lf 663601))) (node (node (lf 18143619768341) (lf 15033958435) (lf 18143619768341) (lf 18143619768341)) (node (lf 100617327796375) (lf 7896161313535881281566) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804116164759) (lf 1071946881670430756) (lf 135804116164759) (lf 135804116164759)) (node (lf 1148555359906676926) (lf 6789077440436839301140) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 11208417415) (lf 3440955) (lf 882806686598234144) (lf 11208417415)) (node (lf 10773348923200854310916) (lf 7379508356586416799760) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 17114325151) (lf 954875284074168396) (lf 17114325151) (lf 17114325151)) (node (lf 1925349) (lf 1044949473161969744) (lf 1925349) (lf 1925349))) (node (node (lf 10671480971) (lf 878285499884830736) (lf 8560181059691454447664) (lf 10671480971)) (node (lf 95119232770189) (lf 864790094702608408) (lf 95119232770189) (lf 95119232770189)) (node (lf 128107132035269) (lf 882790748511567884) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449976939) (lf 96760244731912) (lf 7449976939) (lf 7449976939))) (node (node (lf 117108257235091) (lf 123156242350110) (lf 117108257235091) (lf 117108257235091)) (node (lf 1466419) (lf 963875883843239964) (lf 1466419) (lf 1466419)) (node (lf 1712209) (lf 1130493676490096662) (lf 1712209) (lf 1712209)) (node (lf 16443662549) (lf 6789194529629104635916) (lf 16443662549) (lf 16443662549))) (node (node (lf 3825475609) (lf 139651667558467) (lf 3825475609) (lf 3825475609)) (node (lf 12416639157) (lf 900825490133680172) (lf 12416639157) (lf 12416639157)) (node (lf 1549285556453179416) (lf 1130533259983028262) (lf 1549285556453179416) (lf 1549285556453179416)) (node (lf 3293449) (lf 6493992585651732906004) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1204357) (lf 3391773) (lf 1071939182068498454) (lf 1204357)) (node (lf 85837127663781805736280084) (lf 7895891089861657165840) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 11584834534455200006170) (lf 900825490267897902) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 2056403) (lf 1130534360165761072) (lf 2056403) (lf 2056403))) (node (node (lf 7453250302387237781643) (lf 3391829) (lf 1071984262045827104) (lf 7453250302387237781643)) (node (lf 12282290311) (lf 7896107262643771342864) (lf 12282290311) (lf 12282290311)) (node (lf 97926681115941660810297348) (lf 1144031967324061780) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315693605) (lf 1130537662727225452) (lf 7315693605) (lf 7315693605))) (node (node (lf 44531361882121) (lf 783715955561054232) (lf 8781713136357328388164) (lf 44531361882121)) (node (lf 61026184060943) (lf 1144024266716020760) (lf 61026184060943) (lf 61026184060943)) (node (lf 59928551661581) (lf 1130494775464869902) (lf 59928551661581) (lf 59928551661581)) (node (lf 1957999) (lf 1062946276330831880) (lf 1957999) (lf 1957999))) (node (node (lf 30238650343447) (lf 900815587818102830) (lf 30238650343447) (lf 30238650343447)) (node (lf 93091568025196665124454420) (lf 7895981169550786134046) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14295916691) (lf 90170355646496) (lf 14295916691) (lf 14295916691)) (node (lf 16577781943) (lf 1071934784021987342) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 2483101701) (lf 3162407) (lf 8781478923887937257494) (lf 2483101701)) (node (lf 86440483642843358226989070) (lf 6641539514444890226704) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 9224227824150015983770) (lf 123158188687412) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 14832803997) (lf 1130537659237564472) (lf 14832803997) (lf 14832803997))) (node (node (lf 112710479093899) (lf 3178857) (lf 7674728330355460833316) (lf 112710479093899)) (node (lf 127555161342116) (lf 864776900562878488) (lf 127555161342116) (lf 127555161342116)) (node (lf 12027736550504384708614) (lf 138001057775624) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7449944167) (lf 891789696731021320) (lf 7449944167) (lf 7449944167))) (node (node (lf 96766755192972) (lf 139648177823768) (lf 96766755192972) (lf 96766755192972)) (node (lf 131403519221903) (lf 6420241642551826022428) (lf 131403519221903) (lf 131403519221903)) (node (lf 130305886822541) (lf 1130537656418992142) (lf 130305886822541) (lf 130305886822541)) (node (lf 909393) (lf 1062958370958917640) (lf 909393) (lf 909393))) (node (node (lf 118207768879239) (lf 123158390030390) (lf 118207768879239) (lf 118207768879239)) (node (lf 31339772698647) (lf 918839887703670814) (lf 31339772698647) (lf 31339772698647)) (node (lf 134704470204565) (lf 747687708499165220) (lf 134704470204565) (lf 134704470204565)) (node (lf 16376463544) (lf 7674728318260832927758) (lf 16376463544) (lf 16376463544)))) (node (node (node (lf 1543577607) (lf 3309873) (lf 882796790993436704) (lf 1543577607)) (node (lf 1297054836638023696) (lf 1008900884195016720) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 4228309039) (lf 1008916279908171830) (lf 4228309039) (lf 4228309039)) (node (lf 15101313244) (lf 1130538759554515012) (lf 15101313244) (lf 15101313244))) (node (node (lf 25840603766799) (lf 3449251) (lf 9076861025044543668262) (lf 25840603766799)) (node (lf 59926672416805) (lf 6641602569237720039448) (lf 59926672416805) (lf 59926672416805)) (node (lf 57729796874309) (lf 698136016963354636) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911015) (lf 891794094777597960) (lf 16040911015) (lf 16040911015))) (node (node (lf 1220629) (lf 963856087936163868) (lf 1220629) (lf 1220629)) (node (lf 1369121227842879504) (lf 7379508363183486566428) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 13624729743) (lf 936833944576983060) (lf 13624729743) (lf 13624729743)) (node (lf 13651122103080490516530) (lf 8707529812508821061644) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 18143619768329) (lf 17047224483) (lf 18143619768329) (lf 18143619768329)) (node (lf 7010591510958326464662) (lf 1144031963700183070) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1108007568553951430) (lf 1130500274633703462) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3195139) (lf 9076473705580984451092) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13745036271623) (lf 3350935) (lf 1062950674377408544) (lf 13745036271623)) (node (lf 15369347237) (lf 1008905282241593360) (lf 15369347237) (lf 15369347237)) (node (lf 106115624304824) (lf 123159530963028) (lf 106115624304824) (lf 106115624304824)) (node (lf 1990887) (lf 1071971070926241872) (lf 1990887) (lf 1990887))) (node (node (lf 11745222791) (lf 774698305241579536) (lf 8707800048277673082928) (lf 11745222791)) (node (lf 103915728511117) (lf 1144013271599579160) (lf 103915728511117) (lf 103915728511117)) (node (lf 127557309112518) (lf 1130517865075179532) (lf 127557309112518) (lf 127557309112518)) (node (lf 16040943787) (lf 114354578259976) (lf 16040943787) (lf 16040943787))) (node (node (lf 99516339658901) (lf 878297596391964716) (lf 99516339658901) (lf 99516339658901)) (node (lf 12148170899) (lf 7822320292945868685340) (lf 12148170899) (lf 12148170899)) (node (lf 1513254010118275088) (lf 1130500273559961622) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 16443416757) (lf 8707745985290935238668) (lf 16443416757) (lf 16443416757))) (node (node (lf 10268885140) (lf 123159530987604) (lf 10268885140) (lf 10268885140)) (node (lf 12953526455) (lf 7527172396562072010796) (lf 12953526455) (lf 12953526455)) (node (lf 761931) (lf 1107976778201088038) (lf 761931) (lf 761931)) (node (lf 3162383) (lf 9076545763175022510100) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1204359) (lf 3522845) (lf 7674584207470803320854) (lf 1204359)) (node (lf 121506572181645) (lf 6346382602065745772560) (lf 121506572181645) (lf 121506572181645)) (node (lf 1548443) (lf 123158188638254) (lf 1548443) (lf 1548443)) (node (lf 9224371956932425629850) (lf 1130538758212337712) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 42334217674763) (lf 3211609) (lf 7674593222366639472676) (lf 42334217674763)) (node (lf 11879637157) (lf 7896125277042280857616) (lf 11879637157) (lf 11879637157)) (node (lf 117111747289221) (lf 85221680726024) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906709733) (lf 1099009161364930670) (lf 15906709733) (lf 15906709733))) (node (node (lf 26940249612297) (lf 105563317362712) (lf 8707908146763358076998) (lf 26940249612297)) (node (lf 61027123585063) (lf 1144030863785885720) (lf 61027123585063) (lf 61027123585063)) (node (lf 100344827939109294114947084) (lf 882790748645785614) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040943791) (lf 882806686598234120) (lf 16040943791) (lf 16040943791))) (node (node (lf 47830836371475) (lf 139649655005230) (lf 47830836371475) (lf 47830836371475)) (node (lf 134702591025317) (lf 7822203200455068467230) (lf 134702591025317) (lf 134702591025317)) (node (lf 1744981) (lf 138000520839200) (lf 1744981) (lf 1744981)) (node (lf 140204310323383) (lf 6494001589552452780046) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 2483200005) (lf 3309863) (lf 8707908120375079010326) (lf 2483200005)) (node (lf 105014031999119) (lf 7822131135164449013776) (lf 105014031999119) (lf 105014031999119)) (node (lf 499765) (lf 1144024268595068980) (lf 499765) (lf 499765)) (node (lf 15101321431) (lf 1130512371275055172) (lf 15101321431) (lf 15101321431))) (node (node (lf 112710479126669) (lf 3342697) (lf 8781587017975575740452) (lf 112710479126669)) (node (lf 1400875) (lf 7895909108658213191704) (lf 1400875) (lf 1400875)) (node (lf 14430036103) (lf 138001997414408) (lf 14430036103) (lf 14430036103)) (node (lf 7986864231) (lf 1071933684510195720) (lf 7986864231) (lf 7986864231))) (node (node (lf 114361021636748) (lf 878297595318222876) (lf 114361021636748) (lf 114361021636748)) (node (lf 131403384938639) (lf 7822194192156302082076) (lf 131403384938639) (lf 131403384938639)) (node (lf 8707854109071898132620) (lf 137998641659924) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7315726417) (lf 1044949469739221000) (lf 7315726417) (lf 7315726417))) (node (node (lf 118209782210711) (lf 109964250579016) (lf 118209782210711) (lf 118209782210711)) (node (lf 65424633159703) (lf 139650862923806) (lf 65424633159703) (lf 65424633159703)) (node (lf 1761367) (lf 828752501791981604) (lf 1761367) (lf 1761367)) (node (lf 958573) (lf 8781587005880947834894) (lf 958573) (lf 958573)))) (node (node (node (lf 2617368583) (lf 3408183) (lf 828759092217905184) (lf 2617368583)) (node (lf 1351843) (lf 864786795630805008) (lf 1351843) (lf 1351843)) (node (lf 12953575599) (lf 1144026467752575030) (lf 12953575599) (lf 12953575599)) (node (lf 843877) (lf 1130531063107223622) (lf 843877) (lf 843877))) (node (node (lf 9961376916589078724614) (lf 3391869) (lf 7305793455477668479024) (lf 9961376916589078724614)) (node (lf 59926403915789) (lf 7895981166252251250712) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729259970569) (lf 85221546655756) (lf 57729259970569) (lf 57729259970569)) (node (lf 9076870068535266164902) (lf 82465519747080) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 29139004497941) (lf 139648446259228) (lf 29139004497941) (lf 29139004497941)) (node (lf 12953460911) (lf 864791194482688028) (lf 12953460911) (lf 12953460911)) (node (lf 16040648847) (lf 1062934734143586324) (lf 16040648847) (lf 16040648847)) (node (lf 16577880275) (lf 828739301008474124) (lf 16577880275) (lf 16577880275))) (node (node (lf 3825410071) (lf 954873085252239432) (lf 3825410071) (lf 3825410071)) (node (lf 9076653869361651826838) (lf 1008901985585709100) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1108007568553853078) (lf 1130511269750145062) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3293443) (lf 828743699054985236) (lf 3293443) (lf 3293443)))) (node (node (node (lf 9739988966106397196292) (lf 3293509) (lf 1044942872669356064) (lf 9739988966106397196292)) (node (lf 99517413499013) (lf 7822239221555506102288) (lf 99517413499013) (lf 99517413499013)) (node (lf 565315) (lf 17047486656) (lf 565315) (lf 565315)) (node (lf 1925315) (lf 1130538760359821392) (lf 1925315) (lf 1925315))) (node (node (lf 9346855575561) (lf 105562780491792) (lf 9076861030542101807152) (lf 9346855575561)) (node (lf 130303739076749) (lf 7896026202248525037592) (lf 130303739076749) (lf 130303739076749)) (node (lf 15772262603) (lf 1130533258238197772) (lf 15772262603) (lf 15772262603)) (node (lf 893005) (lf 792723697592205320) (lf 893005) (lf 893005))) (node (node (lf 117110136316053) (lf 918841537910636588) (lf 117110136316053) (lf 117110136316053)) (node (lf 8929043885775664726162) (lf 7822338307344378200092) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 15101206729) (lf 1130511268676403222) (lf 15101206729) (lf 15101206729)) (node (lf 1684411689229664342) (lf 675618011578810382) (lf 1684411689229664342) (lf 1684411689229664342))) (node (node (lf 1269787) (lf 139652338729027) (lf 1269787) (lf 1269787)) (node (lf 106115288703129) (lf 7822338316140471222316) (lf 106115288703129) (lf 106115288703129)) (node (lf 614427) (lf 882802294390292528) (lf 614427) (lf 614427)) (node (lf 3457297) (lf 7674728321559367811092) (lf 3457297) (lf 3457297)))))) (node (node (node (node (node (lf 548869) (lf 3195157) (lf 747680004065984534) (lf 548869)) (node (lf 1302683) (lf 6420151563962208682000) (lf 1302683) (lf 1302683)) (node (lf 12953526425) (lf 139653010522156) (lf 12953526425) (lf 12953526425)) (node (lf 2056413) (lf 1130517867491098672) (lf 2056413) (lf 2056413))) (node (node (lf 9740205143287027277828) (lf 3260743) (lf 1062958370958917664) (lf 9740205143287027277828)) (node (lf 56628540203047) (lf 918839886764146704) (lf 56628540203047) (lf 56628540203047)) (node (lf 1630403) (lf 1008923977697640520) (lf 1630403) (lf 1630403)) (node (lf 1876069) (lf 1099005862830047336) (lf 1876069) (lf 1876069))) (node (node (lf 26939175854089) (lf 123158389719056) (lf 8560181070686570725444) (lf 26939175854089)) (node (lf 8707709974640019669132) (lf 954868684320047128) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1679437) (lf 1130538755796418572) (lf 1679437) (lf 1679437)) (node (lf 130307497500845) (lf 792724797103849480) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 7822122132367603810436) (lf 123156845584428) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 64324987412501) (lf 1008923974744850460) (lf 64324987412501) (lf 64324987412501)) (node (lf 123709085556881) (lf 1130531059885998102) (lf 123709085556881) (lf 123709085556881)) (node (lf 17114783987) (lf 792711602964267022) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 1597579) (lf 3490079) (lf 6789194535126662774806) (lf 1597579)) (node (lf 8117414155484147122316) (lf 7526974222785304559632) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 2056383) (lf 1144026467215704110) (lf 2056383) (lf 2056383)) (node (lf 761933) (lf 936849887965347896) (lf 761933) (lf 761933))) (node (node (lf 42334217805837) (lf 3473755) (lf 7674638258362913259556) (lf 42334217805837)) (node (lf 15637880999) (lf 1144031962760658960) (lf 15637880999) (lf 15637880999)) (node (lf 8412670170696942895236) (lf 10402136072) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906676933) (lf 639588113840177160) (lf 15906676933) (lf 15906676933))) (node (node (lf 82209907429036952849072140) (lf 954846689523949592) (lf 8781713156148537688168) (lf 82209907429036952849072140)) (node (lf 91277957943850287122169870) (lf 6420178592157042720796) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 112713566560397) (lf 1044920335231418382) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449976937) (lf 936856480001851400) (lf 7449976937) (lf 7449976937))) (node (node (lf 84023517546404981246148614) (lf 918833290969448500) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9002857885867424759956) (lf 7822230222052832739358) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 64327135043605) (lf 108862053597216) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577798329) (lf 8560081961807954444302) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 13221601413) (lf 3506477) (lf 792723697592205344) (lf 13221601413)) (node (lf 8191210140077751713934) (lf 6641602564839673528336) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953559213) (lf 1144031965176578100) (lf 12953559213) (lf 12953559213)) (node (lf 17114587351) (lf 1062957274601717828) (lf 17114587351) (lf 17114587351))) (node (node (lf 6346382602072256233604) (lf 3277173) (lf 9076861023945032040484) (lf 6346382602072256233604)) (node (lf 11611234443) (lf 864778000074522648) (lf 11611234443) (lf 11611234443)) (node (lf 40136939708425) (lf 129752774836232) (lf 40136939708425) (lf 40136939708425)) (node (lf 6912794663) (lf 891790796242665480) (lf 6912794663) (lf 6912794663))) (node (node (lf 10134659219) (lf 107215269888028) (lf 10134659219) (lf 10134659219)) (node (lf 8781505959783715618958) (lf 7379481341585722294300) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14027415695) (lf 792718756500865044) (lf 14027415695) (lf 14027415695)) (node (lf 860241) (lf 1071986461069115400) (lf 860241) (lf 860241))) (node (node (lf 7896026205551489900678) (lf 116561118134339) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 135802505339063) (lf 1144024267118673950) (lf 135802505339063) (lf 135802505339063)) (node (lf 103367511432038389123694614) (lf 1130517866685792292) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1148555360443678942) (lf 6051207677487115059220) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 10134610055) (lf 3277113) (lf 1062946276330831904) (lf 10134610055)) (node (lf 29140078338053) (lf 1144009972527775760) (lf 29140078338053) (lf 29140078338053)) (node (lf 17114325175) (lf 963880284305670216) (lf 17114325175) (lf 17114325175)) (node (lf 843843) (lf 1098987171132375110) (lf 843843) (lf 843843))) (node (node (lf 10671497359) (lf 3539325) (lf 9002893910262034235440) (lf 10671497359)) (node (lf 97318390292645) (lf 1008901984243531800) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912455614661) (lf 1130500272888872972) (lf 114912455614661) (lf 114912455614661)) (node (lf 1908965) (lf 936831191234035720) (lf 1908965) (lf 1908965))) (node (node (lf 83418980840614172431630340) (lf 105563720015902) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 106114751766673) (lf 900825489059938332) (lf 106114751766673) (lf 106114751766673)) (node (lf 1071978771065159822) (lf 1130538756333289492) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 7852564533) (lf 8707601870102859120652) (lf 7852564533) (lf 7852564533))) (node (node (lf 3825410069) (lf 954875282128011340) (lf 3825410069) (lf 3825410069)) (node (lf 171527639580696) (lf 864791195556429868) (lf 171527639580696) (lf 171527639580696)) (node (lf 5704851481) (lf 1044926383417786406) (lf 5704851481) (lf 5704851481)) (node (lf 3211529) (lf 1071938082556870676) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326231) (lf 936831191234117654) (lf 77978150488493595035746308)) (node (lf 18143888187405) (lf 7379382255796850196496) (lf 18143888187405) (lf 18143888187405)) (node (lf 499755) (lf 7527091332868290822190) (lf 499755) (lf 499755)) (node (lf 2056415) (lf 1062946279485440048) (lf 2056415) (lf 2056415))) (node (node (lf 9597722763) (lf 3457357) (lf 1062963868517138464) (lf 9597722763)) (node (lf 88859811120685952352403462) (lf 139650862809104) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 46734412161093) (lf 1144031966787190860) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047258149) (lf 1071986464089030764) (lf 7047258149) (lf 7047258149))) (node (node (lf 44533509398543) (lf 702645109250031640) (lf 8560226106682844512324) (lf 44533509398543)) (node (lf 26941189349391) (lf 7822320290746845429784) (lf 26941189349391) (lf 26941189349391)) (node (lf 44535388872717) (lf 137998239006734) (lf 44535388872717) (lf 44535388872717)) (node (lf 130307833036972) (lf 891809487940616200) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 7822230220957885309060) (lf 105564794544174) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 64325255864341) (lf 7379472335485979164702) (lf 64325255864341) (lf 64325255864341)) (node (lf 7718232147) (lf 1130534358420930582) (lf 7718232147) (lf 7718232147)) (node (lf 17114783959) (lf 936826793187606542) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 1089541) (lf 3260709) (lf 8707655918795945803798) (lf 1089541)) (node (lf 52229017165839) (lf 1144000076922978320) (lf 52229017165839) (lf 52229017165839)) (node (lf 1400987) (lf 139653010538542) (lf 1400987) (lf 1400987)) (node (lf 15101305037) (lf 1130533261190987832) (lf 15101305037) (lf 15101305037))) (node (node (lf 95117487743115) (lf 3514795) (lf 9002803831672416895012) (lf 95117487743115)) (node (lf 15637881009) (lf 6420169582758764707864) (lf 15637881009) (lf 15637881009)) (node (lf 12027664485213765386246) (lf 96767425511432) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15369543845) (lf 792710503452475400) (lf 15369543845) (lf 15369543845))) (node (node (lf 114908697059469) (lf 123156242300952) (lf 9076897092324469669996) (lf 114908697059469)) (node (lf 97318524477583) (lf 7822131141761518780444) (lf 97318524477583) (lf 97318524477583)) (node (lf 130306155323533) (lf 1071941932995690510) (lf 130306155323533) (lf 130306155323533)) (node (lf 909417) (lf 1098986069003108360) (lf 909417) (lf 909417))) (node (node (lf 118207768879251) (lf 105565331415094) (lf 118207768879251) (lf 118207768879251)) (node (lf 1499191) (lf 7822239229252087496734) (lf 1499191) (lf 1499191)) (node (lf 134704470319253) (lf 129752774836256) (lf 134704470319253) (lf 134704470319253)) (node (lf 16510779576) (lf 7674674275065304383502) (lf 16510779576) (lf 16510779576)))) (node (node (node (lf 882795696851353733) (lf 3457327) (lf 1062939679260966944) (lf 882795696851353733)) (node (lf 18143888220177) (lf 7527046280379342618640) (lf 18143888220177) (lf 18143888220177)) (node (lf 12684992669) (lf 123158188703798) (lf 12684992669) (lf 12684992669)) (node (lf 17114587295) (lf 1098986071620747332) (lf 17114587295) (lf 17114587295))) (node (node (lf 7527046286980775231620) (lf 3277175) (lf 8707745999584586399782) (lf 7527046286980775231620)) (node (lf 1417261) (lf 7895918115857467949080) (lf 1417261) (lf 1417261)) (node (lf 4899528713) (lf 134150821412872) (lf 4899528713) (lf 4899528713)) (node (lf 15638257831) (lf 81366008102920) (lf 15638257831) (lf 15638257831))) (node (node (lf 14161207443) (lf 918841536836894748) (lf 14161207443) (lf 14161207443)) (node (lf 3288719405) (lf 1008901984511967260) (lf 3288719405) (lf 3288719405)) (node (lf 14966988943) (lf 882790749048438804) (lf 14966988943) (lf 14966988943)) (node (lf 13577299093589848621104) (lf 7674485122781442850828) (lf 13577299093589848621104) (lf 13577299093589848621104))) (node (node (lf 13745439023113) (lf 15033958563) (lf 13745439023113) (lf 13745439023113)) (node (lf 135801968418967) (lf 1008922875367424030) (lf 135801968418967) (lf 135801968418967)) (node (lf 135804653068487) (lf 1098968479434702884) (lf 135804653068487) (lf 135804653068487)) (node (lf 9408965512754617893054) (lf 7674521155976508391444) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 13355901063) (lf 3473723) (lf 891813885987192864) (lf 13355901063)) (node (lf 10773348927598900822020) (lf 7527082309176361648144) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 106115557171377) (lf 963882483328925772) (lf 106115557171377) (lf 106115557171377)) (node (lf 1876163) (lf 1130531063778312272) (lf 1876163) (lf 1876163))) (node (node (lf 11745222795) (lf 734172510832263184) (lf 8707755012281399296048) (lf 11745222795)) (node (lf 103915728511141) (lf 7379508360984463310872) (lf 103915728511141) (lf 103915728511141)) (node (lf 114362699792580) (lf 1130511268005314572) (lf 114362699792580) (lf 114362699792580)) (node (lf 16040960235) (lf 101158828113928) (lf 16040960235) (lf 16040960235))) (node (node (lf 99516339626131) (lf 139648916766750) (lf 99516339626131) (lf 99516339626131)) (node (lf 3691421747) (lf 123158188490780) (lf 3691421747) (lf 3691421747)) (node (lf 5436448841) (lf 747682760361295894) (lf 5436448841) (lf 5436448841)) (node (lf 16443662517) (lf 7674638245168773726220) (lf 16443662517) (lf 16443662517))) (node (node (lf 3825410057) (lf 139651668533324) (lf 3825410057) (lf 3825410057)) (node (lf 12416639157) (lf 918839888643194924) (lf 12416639157) (lf 12416639157)) (node (lf 189121771929624) (lf 1071947981182058534) (lf 189121771929624) (lf 189121771929624)) (node (lf 3326217) (lf 7674584206371291693076) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1335429) (lf 3440925) (lf 1098960780235374614) (lf 1335429)) (node (lf 85837127663781805736280076) (lf 1008889889078575120) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1564861) (lf 918839888777412654) (lf 1564861) (lf 1564861)) (node (lf 1728667) (lf 1098975076504469552) (lf 1728667) (lf 1728667))) (node (node (lf 1155085) (lf 3424597) (lf 1099005860212703264) (lf 1155085)) (node (lf 15503646887) (lf 1008916277358034960) (lf 15503646887) (lf 15503646887)) (node (lf 117111747322053) (lf 139653010849876) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852564549) (lf 1108015258624950299) (lf 7852564549) (lf 7852564549))) (node (node (lf 26940249612301) (lf 810737553325326360) (lf 9003074065242245660740) (lf 26940249612301)) (node (lf 25841409253391) (lf 7896125281440327368728) (lf 25841409253391) (lf 25841409253391)) (node (lf 100344827939109294114947140) (lf 792718756098211854) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449960495) (lf 1071953475719790600) (lf 7449960495) (lf 7449960495))) (node (node (lf 47830836387863) (lf 918841538044854318) (lf 47830836387863) (lf 47830836387863)) (node (lf 101716973740181) (lf 1008900885134540830) (lf 101716973740181) (lf 101716973740181)) (node (lf 16309215443) (lf 91269867290656) (lf 16309215443) (lf 16309215443)) (node (lf 16577650871) (lf 1107963581577822222) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 4630585349) (lf 3211559) (lf 8707745990788493377558) (lf 4630585349)) (node (lf 86441664369572614550798358) (lf 864777999537651728) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1548349) (lf 7527172400960118521908) (lf 1548349) (lf 1548349)) (node (lf 14832738461) (lf 1107986673805738040) (lf 14832738461) (lf 14832738461))) (node (node (lf 95117487743109) (lf 3211625) (lf 7674737337554715590692) (lf 95117487743109)) (node (lf 127555698213028) (lf 7379400274593406222360) (lf 127555698213028) (lf 127555698213028)) (node (lf 14430052551) (lf 107762541953032) (lf 14430052551) (lf 14430052551)) (node (lf 7986815079) (lf 936825693675814920) (lf 7986815079) (lf 7986815079))) (node (node (lf 114358941237388) (lf 734173611149213724) (lf 114358941237388) (lf 114358941237388)) (node (lf 131403384971431) (lf 864785696924467228) (lf 131403384971431) (lf 131403384971431)) (node (lf 8707854109071898132676) (lf 698140415546802196) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 909361) (lf 1071965570347876360) (lf 909361) (lf 909361))) (node (node (lf 118209782161559) (lf 139650191876150) (lf 118209782161559) (lf 118209782161559)) (node (lf 65424767508519) (lf 954868684722700318) (lf 65424767508519) (lf 65424767508519)) (node (lf 1098999269653364932) (lf 1130494776941264932) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2089211) (lf 8707745986390446866446) (lf 2089211) (lf 2089211)))) (node (node (node (lf 2617319431) (lf 3391797) (lf 891803990382395424) (lf 2617319431)) (node (lf 1297054836503805968) (lf 1144008873016131600) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 4228309023) (lf 1144024268729286710) (lf 4228309023) (lf 4228309023)) (node (lf 123709958095056) (lf 936857584546742342) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 25840603750411) (lf 3187075) (lf 7674674293757002055728) (lf 25840603750411)) (node (lf 59926672416781) (lf 864785696656031768) (lf 59926672416781) (lf 59926672416781)) (node (lf 44535120437257) (lf 698139315498287116) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577781959) (lf 936830091722391560) (lf 16577781959) (lf 16577781959))) (node (node (lf 29139004465171) (lf 123155771580444) (lf 29139004465171) (lf 29139004465171)) (node (lf 11879702701) (lf 7527082315773431414812) (lf 11879702701) (lf 11879702701)) (node (lf 16040681615) (lf 1130517865612050452) (lf 16040681615) (lf 16040681615)) (node (lf 16577896691) (lf 8707538819708075819020) (lf 16577896691) (lf 16577896691))) (node (node (lf 2214797335) (lf 17047224387) (lf 2214797335) (lf 2214797335)) (node (lf 9076653869361651925158) (lf 139653010407454) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 999917328870719638) (lf 828753601303609382) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3219847) (lf 738671705165398036) (lf 3219847) (lf 3219847)))) (node (node (node (lf 40133315338247) (lf 3547567) (lf 1071957873766367264) (lf 40133315338247)) (node (lf 12148056197) (lf 1144013271062708240) (lf 12148056197) (lf 12148056197)) (node (lf 106115624304816) (lf 139652205379668) (lf 106115624304816) (lf 106115624304816)) (node (lf 1892547) (lf 1130534362313244752) (lf 1892547) (lf 1892547))) (node (node (lf 11745353871) (lf 878296495001272336) (lf 9076734929752535203888) (lf 11745353871)) (node (lf 130304812916909) (lf 864791194214252568) (lf 130304812916909) (lf 130304812916909)) (node (lf 127557309112516) (lf 1044920335097200652) (lf 127557309112516) (lf 127557309112516)) (node (lf 9224444023324234301610) (lf 127550328406024) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 117108525703317) (lf 105564660326444) (lf 117108525703317) (lf 117108525703317)) (node (lf 16308936883) (lf 7896107269240841109532) (lf 16308936883) (lf 16308936883)) (node (lf 14027432137) (lf 828747553654112278) (lf 14027432137) (lf 14027432137)) (node (lf 1103514964915290292) (lf 8707754992490189996044) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 101165338640532) (lf 139652205142100) (lf 101165338640532) (lf 101165338640532)) (node (lf 12416639129) (lf 7822320301741961707564) (lf 12416639129) (lf 12416639129)) (node (lf 761883) (lf 1130538757541249062) (lf 761883) (lf 761883)) (node (lf 3244303) (lf 7305703368091958116372) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1335431) (lf 3359007) (lf 8707601875600417259542) (lf 1335431)) (node (lf 846763051944411276) (lf 6420169578360718196752) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 2056381) (lf 7896107279136445759534) (lf 2056381) (lf 2056381)) (node (lf 1810525) (lf 882806692436803640) (lf 1810525) (lf 1810525))) (node (node (lf 15944059559941) (lf 3277145) (lf 9076545771971115532324) (lf 15944059559941)) (node (lf 12416508069) (lf 1144026465202438160) (lf 12416508069) (lf 12416508069)) (node (lf 125907840311429) (lf 137998238859272) (lf 125907840311429) (lf 125907840311429)) (node (lf 16443580645) (lf 1130537662861443182) (lf 16443580645) (lf 16443580645))) (node (node (lf 44532435656713) (lf 900803493190197272) (lf 8781695123058330501190) (lf 44532435656713)) (node (lf 61026049777679) (lf 1008923974476415000) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344827939109294114897932) (lf 891797947900542990) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 17114718439) (lf 891813885987192840) (lf 17114718439) (lf 17114718439))) (node (node (lf 47832446984211) (lf 819754099167117364) (lf 47832446984211) (lf 47832446984211)) (node (lf 134702591025301) (lf 7895990176750040891422) (lf 134702591025301) (lf 134702591025301)) (node (lf 5704933445) (lf 101158828113947) (lf 5704933445) (lf 5704933445)) (node (lf 140204310192311) (lf 7674593210272011567118) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 4630683653) (lf 3326247) (lf 8781695096670051434518) (lf 4630683653)) (node (lf 855771350710796430) (lf 7895918111459421437968) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4094009373) (lf 7822338320538517733428) (lf 4094009373) (lf 4094009373)) (node (lf 1843423) (lf 936856485035114564) (lf 1843423) (lf 1843423))) (node (node (lf 112711552868493) (lf 3285391) (lf 9002947946860493013028) (lf 112711552868493)) (node (lf 3154485291) (lf 1008892088638734360) (lf 3154485291) (lf 3154485291)) (node (lf 8486466154191170060422) (lf 114359611817992) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449927751) (lf 78067473170440) (lf 7449927751) (lf 7449927751))) (node (node (lf 1204243) (lf 810737553593761820) (lf 1204243) (lf 1204243)) (node (lf 7010555477762724118670) (lf 7895981168451274506268) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8707854107422429315212) (lf 738675560972320788) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7315726385) (lf 1062963868517138440) (lf 7315726385) (lf 7315726385))) (node (node (lf 6715326495144419672198) (lf 112163072270412) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 93694038668630720082395158) (lf 7527172388865490616350) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 7986667591) (lf 882795697320525860) (lf 7986667591) (lf 7986667591)) (node (lf 958557) (lf 9076734911060837531662) (lf 958557) (lf 958557)))) (node (node (node (lf 4764852231) (lf 3424567) (lf 882802288551657504) (lf 4764852231)) (node (lf 1368227) (lf 7527055287578597376016) (lf 1368227) (lf 1368227)) (node (lf 12953575583) (lf 1008923976489680950) (lf 12953575583) (lf 12953575583)) (node (lf 942181) (lf 1062958374113345606) (lf 942181) (lf 942181))) (node (node (lf 9961448974183116652550) (lf 3416479) (lf 7674728336952530599984) (lf 9961448974183116652550)) (node (lf 90673421238059478307651620) (lf 1008900884731887640) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 7047094345) (lf 738675560435449868) (lf 7047094345) (lf 7047094345)) (node (lf 1908841) (lf 747680004065902600) (lf 1908841) (lf 1908841))) (node (node (lf 46731190542357) (lf 774708756708950046) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879702673) (lf 7379517370382741323804) (lf 11879702673) (lf 11879702673)) (node (lf 16040845455) (lf 1130533258775068692) (lf 16040845455) (lf 16040845455)) (node (lf 16577880243) (lf 936825693675978764) (lf 16577880243) (lf 16577880243))) (node (node (lf 18143619751945) (lf 963880277192015939) (lf 18143619751945) (lf 18143619751945)) (node (lf 9076653868811560468630) (lf 1144009974406823980) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798001593970114710) (lf 891803996086911014) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3350935) (lf 882786895388737556) (lf 3350935) (lf 3350935)))) (node (node (node (lf 79791760533807327459983364) (lf 3342661) (lf 1062957271447273504) (lf 79791760533807327459983364)) (node (lf 125906229502117) (lf 7896026197850478526480) (lf 125906229502117) (lf 125906229502117)) (node (lf 581699) (lf 1008918480139419720) (lf 581699) (lf 581699)) (node (lf 1925283) (lf 1062977065811017832) (lf 1925283) (lf 1925283))) (node (node (lf 18143082831885) (lf 107215269789712) (lf 7305793459875714990136) (lf 18143082831885)) (node (lf 6936768500368374268044) (lf 1008906382290108440) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 13758980235) (lf 1071941932861472780) (lf 13758980235) (lf 13758980235)) (node (lf 892973) (lf 882795691481792520) (lf 892973) (lf 892973))) (node (node (lf 99516339626117) (lf 954857689941966892) (lf 99516339626117) (lf 99516339626117)) (node (lf 1482805) (lf 7896125283639350624284) (lf 1482805) (lf 1482805)) (node (lf 14027399313) (lf 891797948437413910) (lf 14027399313) (lf 14027399313)) (node (lf 1684411689229664310) (lf 6493929531958414721038) (lf 1684411689229664310) (lf 1684411689229664310))) (node (node (lf 237595) (lf 17047486531) (lf 237595) (lf 237595)) (node (lf 12953526453) (lf 7896125292435443646508) (lf 12953526453) (lf 12953526453)) (node (lf 12765570287955020955674) (lf 1130511270421233712) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3490065) (lf 8560226080294565445652) (lf 3490065) (lf 3490065)))))))
set_option maxRecDepth 524288 in
private def p33775 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x196e1b184768cb3196c300865890e7105443b887290bf235442f5209a4122afc1258ad0a41309341278b32a40f2c2c1268bba848b11a41224225840a0892902c40908e1480e9018ab504962b1a901c24d049e2ca2900c08f019147fe1058205019147f62c98760a3f712c48eb8084a3f301648ed51f7876e0a328fac059006a476a8f9c7e50fa71f4c44084b0a3e3007c34251ef8d8e12c623f84b0a3db18442b148c7905e22fc46351eb883a10bc17f51e984be1b5434251e7851a47968a687e4a3c7157c30e51e1810220b641691df91b21f9a429c8cd10a547768a688b4a3b711fc25891d98102475e44088d70fc9225e46a8896a3ab1a143dc875d0c39474e02584a6a3a311f424951cf9056473646b8880a397182430d8538a393096413651c78222047c08e8f6e9417077c0ea81e91f99280e50a8a0b0342280a8e2c069238701c42b151b78f7246da8e0c47d0d1a135424951bf89f614e28dec63f0ca546de3ac861ca31b0e2c347803d04dd45a634684d90dc1454e1f2883511ae218a848c2c5012603e2830c147030d0346327846d0f990336066801301a141662329152a0af18cc24b8538a0ab1edc323879f0f95412e1008457032a08da807c4611f1f1edc3c387ca8beb081c121451f8c823e3228dc51b0bea147a7c6c7b708c21f3223dcb0b049e2dba0c7c5010f76192c38c87cd08461bda0c4c189002a063a23cc47b082e11e23ebc04b0945148e00787d70fa902460488523019523263db87870f96182c3b0483386b245a203bc46b0f9d01d635084a08017015402b805900a601dc03a81110226002c4198f8d201a418482b832f11921acc7c74f958d1e09b27c7c2a5210a0a74151904b20aa41ba464c051054a421412f82a3053641bc14e83d32096422c34786b7119120ce088811500aa014c419900f0a9a3df2419c111022a016402988331f2a3e3c8c690909f2b20cc08880530a9a152c7ca48338016044c088811500ea01dc02b805300a220cc8318f8f20b20cbc1529185211a0f2414e86b520e2413482ac68f11931b8445c87db8fb6219c1f348338222015c02991b710664154152854d1f2120ce8db800b022201d403b805700a646f482a86b5090e014436d918507920f4c2a68f891f2e20cc25f85bd119146f68db800b022201d403b805700a64154151832f0db61ad424380511f1220cc25f85bd0ba63e5c464c8c907cd20ce2738f8b10660a747c151bb88ce1f222d5c5ab0b621872464c86310ce1f4c3ed88c9117246e63c1865f0dc146c624384eb0d9a12fa8cbc37307ad4626025818a913f012c2da818a900f1f6c44f85ec80130024000880707c94226167836aa107051c0e247cf8f6e1f3a687c8bf10cd002e089811100aa015c0298051075e002c6878f7d200e4024197918480170ebc0898111022a01dc02b805900a60144005800121063e348309057065e097c14d866b0ce61acc36a86cf053a4224842904b0d1e20cc3709197116e1f5c416826d059e0b748d890869a1f044408a805700a6343c82c90558a9a3e12687c3af0226044408a805300a246146879063065e3e3a687c051075e461436d84870226044408a805700b2014c8dc905509ce12fc32285cb2312150c2a6854b054a0d5c6878d0d1f2a3e4430e85290e4e3e4c3538712a3730ebc0289185022201dc02991b706620cbc152829d1f2a3e444198f82a36f044c088811500b2014c8c451b5890a0974026802ca367164430e51b18a561c3233bc6770cd612a42bb84a6900f059c4038864a35f16742f651ad8d4e14c425051ab8d4e14c4254480791b2201a8d4c5430a92172c30e4d319a6234bc30e51a7a34622da8d2c6af009a129243ec8ad10f9468e46c882ca34316f42f651818b462c3a419c6b50d1a002c00091810dc2029445e826d0fbf1f7c4194095841602528cfc8bf113d4676139802ca33715342a58344a0ab3e2c82f832f20a946663db829b0daa1b643e75197a0f6461482a519584be0a6a8c9c147037d46462c18652a27718c489d4181889e088a0b8c18102e200b20bdc16d02f600b28c7ce050a9a3802111c635044546362a8855d2105462e2039182a313418c7c3854d20c10916326820701ee09128bec20522f9461e3db864b0e461f328c2c25f0db60a6a8c1c44708e91fce46687f2a3031ad4006517b840a45ea404c8bf101145fe46c887a913323a444c484391be210a8bec63722f71124112517986ba11ca8bbc87d115a20c28bac87b11b2227289ec637227945ce42c88d5102d1f263db87c8801b0034000868d09261b848b8c87b11b222da8b7c6ef0e1545b642c88d511c1230689c88e48fc31f84460516b9532092c5e35169888e11c28b3c40708e12056130826308691ffe46f88148fc71f8c3ff516584e2112c17f5163829e090a42bc8df10ad4586244848b0c39457e061827d060d457637f82e2a2b707fc3158214a2b311340ba9132a2af0894110844d031545561b783c0a2a7081c0d88242a2a31aac253514f9056453646b8834909f230c427484991d221228a5c147005945261038244a28f16442dd514584ee0ada46ec8df11b9207e474881e904f22bc413514387f645062228470a27f112c180513d840a031489dc44f044944e63f1881aa26f049c89ac81511be1fea111c20502ee088a899c205044544c637b842f0c39) (ReplayFast.packedGroup 6 0x4a0c96c80830fce1fbc46c887510f6228493d46c3a53216fc3618889115a23443be52df80ae4b1e152909c810f096c043527ba4f649f496352dda3421b9c37486e3054a427412d805725ba42dc24392ad097e4afc96c80830fce1fbc3f688d910ea22b443d88a1107a0a3436290c10f4649ec85f52d9a5b249ba95fc3b7076a4afc86052dda3420a9484e8057254647bc44488ad107a4ac41da901d209a07bc1998082878f21ec2d188d9113a17c21e2c3c5078e0ba2121c24324394b6e0a081a6a5b31b342438dc71b8a00bc01b8033216a3fbc35084e9094a129c2998527097e16b490d52d788fe0ef493492b125274a4c44452d5820a4132961c4870d3a011c27492c18a6a1292959c5330a4e1872942c5c90c3947de35f84b0a343429c08e904c90ab42e48d08854865707ac2f742eb86560bac04982cca343198c32f865d234243048fb909d00ae4acc85987a9250a42fc24386cd25821a5c3f790b510ea13a446984bf0b7a1df2959c057076e0a3441a88d70fca4ab400051f7a56647dc85b81ef00021fbc43a88a1090e1b3c96152b78a4a18728fbd1a1218207bc96891d70001468634386cb0f4e1e8c85990bf03de1a5c00090b50fde21d445091f7216e13a48d051f78f4e42cc0f780010cba47dc85d92b7213a015c8f952b78f4e42cc0f780010fde21d444592b7216e4b4e02c84b0a53f1e1c34251f78cc6197434890bf0f461ea486090b303de00043f688ad107a4a7c84e805723ed4b4602c9298a59f19748fc52cd90ea234a965c8d9116219a2964c8ad11a14b1e35090b4a58b220c8f752a58046033a42ad0b9254a1a7442a92c521661ea485f82a7213a015c96087e70fde236443a887b11424a0c93dc6cd234213a485a847d006e49ea8d0c487097e474c8d052c583de00043f7887511421b3424392c38dd212fc95ec5bd0bdd474e2ce91d2a56f097c36684870d3a0a9437490a7097e1e2434287370dde42f2953c25b00ae021e36291f6810b1bbc3864001810a0004043529b88fa00dc24a4855a17242dc02c8855213a4a143d392a6a10707cc8414855a54a42e495986cf04be42dc02c869d03de02143f787ed10ea22b4445885525360a6c152830b214e0d54167873722de42f294dd299218211fc94d52af8d8e47e2952d0b921764a9495e909d256e42cc3d492aea5831b342438dc71b8a021404081db03ca00bc01b926f203a3fbc85a84e90d42129c25284bf0b2216cc29385d10c394ade02b86cd090e07bc04287e70fda2364456887b107a4b041da83b7203a43042e992b6a583096c14686c521821e8c95752bf8ba6407295ed29f2175474e2d085a5216a474c7f752bb81d204ea95cc7ff1041477e2ae813a8f0b477c43d478184360632332c7850cca1e0295bc7a3097e42fc27490b5256b00dc93e52b3854e42ca952d2a521714ac612d86c705194abe3de90bea3cf096c0ec83b523ce0212956c1e920994aae188828aa5370f4c94d901ca54b42ec85b929f213a413402c81eb25494a1685b805921824a6444088d70fca4a12954c88925260a2a953d0b303de4a9604292a38fde4a8643a888b23dd4a7e1528743214d4a7623f929b8b8212ba94cc47f0d8616fc25950d1a09a4344781810509a23e6c03590b6a1a33c0c8268051020a3e6c034806b21a2488c85b529791761b82174c2f505d210d294ad17f110517762ee883ea52722b441e449385f2032c2838535216a00dc249528f8022006c344928ea51b0be49465291a5161b84947d0bb0d1a0be485a928d8a6a032a945c6890dc147ee036909d00de42dc3638f03099e019c7cd8051209a07ac08291faa5131b84943d1cd11694a16042928383d6413291dd04d066703ec0198fef028e00dc85a848524de00bc6e38dc5023a04148538f9b011e00b41318261247610d411e8333243948ee17a821b24754a06189828aa4ff096c35d8668a4fb11f434b927b8b4212522eec875111612c22edc5db0c16177293cc5910bb149de3ab86ab0d0949d62d18494a2a312148a8527380aa069c0028082a4e30ef492b526f806a00c47b2526d88fe12cc0d29255110d49ae0ed85c1162149a636185c50965499e921805924cb22ec931c08307bb22b43f643db87b610841ee526180b608ac0d2518d84b2463292bc25b24ad497e41c87f7919a1fda92ec015002206fa92dc0110381496612d828b23ca020a92bc6bb00c20a3292ac8bf1019494e2c091bc875b1e3c3c881c287530eb420c83a8a4a3191425b85d4a49f18b4926c63d0ca5232e334877d11622364465518788d6461a0e3c1ef03ca3f720e1c1c7003a070a925c7912375492627d85628e271c4c7ee81dd1f891c4e0f381d320151c3e0a381848cdb1c4c336870ea48f238c422c8c310894916591824f1715490e35c86e0a4830afc193523f8d5e0a0291ec5ad0c3948ee04780c6a47303b4016523788ca11a414d5235923609344b252338d0600b2918c66b0cda1c92917c6a70a6a1c4a916c45f08e948ae43a88bca4531a9c8b752278d76489603292238dc248863e988b4a1a31ae435d90d084db096401c82dd04d9487e0a3818aa43b023c07c521b8c8a187290cc08f0195485e40a84350ebe0df290ac45f2409458e10391630c39484e12f92118db20a6a907c6010c0a1582906c4850c5a18bc254520b881211e2121c64d0485)) (q (ReplayFast.packedGroup 6 0x371482681051f360cbc90e9237048548460d486df0aca01c424386db097e13dc12f8783214e4a4c35a90bd0662484493692eaa5271fbc43a88bd183d49b60d4879b0e3247a439d86a7217548f62d9923c983f06a4370928b0d1642ec85f92770dde4bba2b2cf03216607bc85b80590aca40749668333810600048268333020a019c7cd45659e0642dc02c81a90dbe13d40f78783214e4a4c2e0909d24da307c1978564901f0ee40ec91b910ea203a8dcc6b723714bde12d831f05154bd63528708a5e7169c24ac47d09294bc63c182a3214d4bbe39790bca5db096c14652c784b61aec96352eb8e4a1bbc39d90ba85d71bcc175526d861606a435c847f1e060164259888111ae1f94000808301f60014937926d0d87434411480d50d854b9e19883d2a553096c8fb831f255115961988564a5b31ae48f9528f81fa02021e9c06d04be0f4c90850d181f61e0c85381a9251e4342966c7ef10ea222c0d492bf8d7212c2956c6bb04b60a3441f8875237322f446991b8901f1fbc4079272a50b012c016489fa2d21b8485a868b217e0e7c44f528180660794041523b800248ec041522b8b8212ca8e9c25b2501454e35d92aaa173044c0404aeb8d16490a467c6f10c391e0e3a481a88e3b1a942e4c6ef0e1116b691587ee851f1c8c03b41a99e0642e41478dc51b8e06a42609153090e1b343c1901d00de136c85a84bf0b96191435091ad1fde07943d490bf23a64b642e480570b7a0abc853871d00fa16b43f74783851e42e43d490bf0f4e43043a985c90d8a096c03085c3077a1e0c46788bf10760a32431d1e500f9173e2e792848e3b42e43509153090e06a42608dc71b8a041c0898f9b1eca1554023861d0a661292332c48700de174c25f45c9851e42e4153909c8b5b21d445085ea851f0a3c84e90b322a63c0c2e4806f203a0ed40ec85ad0cca4302253c5b5094d199602b8863010d16b68a984870b92004485c8f030352136c85a86a10982129c25286330f4642fc859806f203a0764147909d076a371c6e284fb0cca1564328861d0b5a3fbc1d481f7071e2bca332c05704b642f4360886305191726781828f213a42cc85c91530d9a121c0d484c11b8e371425f92ad0b7a4afc3228665217e1c7486085d30b921e5c26d90b50d4246b47f783a903ee0e3c57551ad8096129c25285b30ad11996859828f213a454c85c86cd0352130424384bf257e16f478180570f464304043883f10ea234c332471d80ae4b32147cf03051e1ebc85c81a91e06136c85a86a122a601c426086cd090e12fc12f87890f2e1a1414d82a50e3a429c39b90bc851f42e40d484db216a1a848a98071216613043668487097e191412f8dc71b8a1e8c86092e7054a15742a990a71f36014c14783af07720a6c80e871d0b9647a430e87430eda46b485d52e7a17242f41528737214d0a3e85c915300e24b6495682a50aba429c7cd810700fa0a3c1f352d583c60e3c4345153a16e06a42678f028ad313ec30e45658aca18342b44869876e454c04347f591ae1fd2431c83511ae218c1f3480d8c82195a2e2c8e910d21052147c28f10cd0cae406828f917e1faa0d4d0b90b8a0144195807100de01ac84e901d1e063e6c12d92d50f4e1ea486090bf03b60ef436285c30ea61e0c46788d3117e21d441d87eb101e0a3c0d381a9000a035403f52d580e2427412d806b1f363c0c037901d00a242cc0ec83b525ce0a2441a88d70fca4b5400052e780de01c484e8f03216601440358f9b203a008497386c521821e8c85f86c1217a1b3400f830b25d61e1c36687190dce1a12975c7250dde1ef485d52e7a5aa479a930c25b020e0c4400091e505110cae85c85c524c242dc78187a721824b442df888111ae226c195904c865b0cb421a52ab84b64aaa930d0b3216e0144930909d252647ec80e52938b824a4a930d0b31e0601440368069203a3e6c96a90b70b823c0c0f792eb000a413493092e7101d4bae2e081ef00fe4ba63f792e790ea22842f752e58d3a0212257c47f095d4a4e23f86c725264b8e1da92b08b8b171478152e188c2450a950c06525424ac2966c6c5010e1d4c3c192cd107d4a8e03292a2a5434a8441f52df8f2e176a96ec485094d4a4e94984b2910b037c3fb8884a59318d411052c58c2618342ea485590f6236403292c48d8748747cd469191ae202a2e2d0b91b8e371442a86c30d0e171424386cd25924ab485987a9217e079434b86911fde42d47b2804b09d2129c07e84bf0b6616b47cd86450aaa1872348c6910d2e42ec96190b4a593171436192c90f5242fc3488697217642d49618f6502260abc85352c9a16641342e292d90d9a121c36186630cba047485392df054a427404187ed115a20f4043828d21824afc3d184bf217e13a434b90b4a58f0ed414645c5a50617122f6c6130ba9171685b80590b8a1e9c46890c08b8b42dc2e28f6524de4b222e2d0b3216e016436185c5203a413408e8333258d171634386610cba17042e284b3218222043d188d7217e226c34886970bda42ec85a859d090a011c29a84a8a593044c963d2c7214d4b06242804725811716330865f0cba171493483b911124b243c152c7a4f64b1a951d2992526021a93dc05923434a8c04148d1a53216fc44088d7113617ba3bec4fb0acd1b0e8d092df25ba42cc3d387a9218242fc3a986c3216e) (ReplayFast.packedGroup 6 0x97c91b48bf84ba48fa45ec7b923f909b634a826c916301948f747d7890a1f5a419c45d106501d624280749153081489d41538412054a3b0c7b90ec10b3613082cc8f8f1edc3e347cb8f6e1f2a3e6c7b70f99087e102821e844308141104227840a089a140c25d0501128e24284a28953121425446f78f761bda25fc487097d0df6131837c8b37122c2cd4241840e0902123c207048d08fe103823e894b121425244a1890a1282147c64b051d199636b866485d70984175489f88ce4152068c7b701a122560389184910312148d2487b8a5a1292256c6b908fe4a2425648678b221752199c37f0e1d0a3626c833284871aec12d824305190c26281861c86070c0c20d8308907f18142b347838bfe10543c188a88663136419848358112037a40dc03f0661203e01180c690171adc12192708fdb1a9c96047d5903610543c1c8af10e11dfe1bf818a8ea321d441f46c38c061752331c08901b9197e3b791e88bbb13ec29e45b18d72177203bc64700ed16b645f886707d1156e35c9220894f16742f844938dde1a12199c03f22d245c4198429b810e090e8ee86e083531a3435c9222834b13ec2b040099e0606a42728004800f237c44a40059e06124c84e80570352124c84e86bb0536121c0038f0304863fbc002901d0b96174400490b50b5a22ec45687ed25060cca004c1a92506156a002cf030012124c84e81a90d761e0c85381db0ab642d400286e125161a2c85d90bf245e49bc2538082800b06a478180070926427435d81db04b616f445a88bb11ae22b440588350fda0a2c04180010616001493780fb0d860692121cf03000e16f40f28242894f1fb4456883d24e21e948604493a5e20022198c47d0d1a49d214dc0070b7a3c0c0d486df216e13d423f86b900b212cc4448881115a235c45d87e515d64a0485f8fef248645a434390b5090a012c2534009800e16f43c190a71e0606a485981ef00120cc4028805700aa014c84e901d1f36097c36d85d3065e430414d83af037a46e443a87ef000203ec005921d1ec90cc68598009090e3c0c0f781a9000e124c19885cb0ba6174486086b70ab642d42d688bb115a1fb419945ad809606a46e38dc50dc24a2c343868b217642fc2da84a923564ada198d0b3001206a436f833100e20ada198c007035242cc0048f03203a203c86085ad0dae121c0f78783214e16c432f86b50d7642f484e83310f2e0a6a32fc1a90ab6307c85a45b1801206a4781901d101e430436b81ef116a22ec46b88ad106a1fb49638083000249b484e45ad83521b7c12f82b6892742cc78181ef000e16f47f78243a5d24a02004cf0303de06a400385bd0dbe42dc27a847f0d720164259855b1112220485a88ad11ae22ec3f286e12516020c34390bb258249ba003c783214e3c0c0d48009000e090c86086b7092607cc0a385ad00de0a8c841909d075e096c02b828d107e21d445e889e8b5b124c0d4824321821adc00380091e061b7c85b84f500b24a642df888913c222b41fc88bb210645a43708aeb002242d434384a7217d124e0048783214e3c0c151909d00ae1e0c85381a91e063fbc0f2824321821adc2ad90b525021fbc43a88bd0dc24a2c85d868b217e48bc7b286630fda22b441e8009000e124c85b82a3213a0a341d786610fce23643ea806f090e00cc6e38dc5081a07140e18029027e05340a7864d001e02247cd8555047a18742d8877e8927016494c91d72501090e00380090796090c7f791fb2105090e0048783214e3c0c0d487a5054642fc84e868b0d76015c37085ad2501001e78181a9203a015432f909d000e43042e183bd2559001e80e8f0303b6002402a865f213a234c000808324de43440d4901d24221b5c004865f213a1e0c85386bb1e0601540ed855b216a234c041802f24de000407d922b116a235c41a9257075e1e9485f868b04b60a2c18588b711b221ec45880070dae03ec3c190a71e0606a46e2904d020a3e6c2ae8243243a023c85e846d09261e8485d87510dda49fa915c48503524a440128c1ea423002478181a90dbe42dc27a840d24d5234e0d486bb0fde1fb443a88ad117a20f437092710d1643043d290be8cbf4bc4004456588fe48aa004c1a90dbe002415b455b806e49948b440098aca484403784871e0642cc0f781a90f06429c36f8dc71b8a097c36d84bf09ee48ec86086b70cbe014c7cd832f0ab6155414d83d1079a00247f78147009648f4016877f011e22ec7b288ad00161fb40004009a422159436d806f04be1e0c8538f030cbe014c7cd832f05360f341e883af090e15542ad81a92476430435b86df097e13dc85981ef1b8e3714004877f117222ec45f88ad10ce1fb41f28001071e002c85f8f650d5646dc023853309511dfe0d48dc71b8a1b84945868b217642fc17591b7086a14c417b866c8013371c6e2859d00120e3c2d590be8cbf484478190b303de0ccc3c190a703521594908806f0db648ec3f7887521821adc46988bd0dc2197c977825f06620a6c1d7877ea36f46dc30e814f0b3548be17c922ea47706a436f8565242201bc24386db097e13dc12f8f03216607bc3c190a707a64b9c19790bd1f361ad402992932475484678190b303521b7c80e880f2182484415b480f8b86203a908c56500e21b6c781901d00aa42cc0f7921101060004936d26f01f6097c3c190a71e06))) (q (q (ReplayFast.packedGroup 6 0x2040c980990a45059e0b3826ea6674ccc000533f8a0e474294bc3dd252d4cf699990fca6770a7c8815339a61e020299bc4e7264d44b60e7808284ab44b412a872f22554cd62da88b3225d4c86154932122054cce08e9098a6631a6c97c532f8d4213b4993532b80964542993c04710f54c7e01b91f890e3223c43853158542431a989c4e11e95474e3509310a16f1b048e9425584aa43f439b912c90131b044554555871a4caa16ccf4b263a01f212ad12d1e96202412a8f7b054a435436082d90aaa3f0c04480fd216d15567a585552242153427091248aab133c7a542d9a25a0a9486a8f4b04aa3dec018880905b2449418e8fc30a9a44849898554a3b7141c781c69b23a1155689686c123b63d2a18ec6c1006203f498a42d9a25a0a9486a86c1055e440c15590c71e9609547bd803110123a5c74d8e99022a4c9c98b931f0102479c7e191210fce1f94821806b22fe468c8a68f9526520a2c97685d10b96155488c8319063a0ec430e86a10c3e3c0c801838b04d609bc16c869910e64cb647387c0a6571a64137532789823d2c12a8f7b00622024896811501021f9c8bf9329264e4462994c69b22b94c9e2749121264b1afc98fc031022a47e2404cf4b00ae0a9486a41679012059a973c5a325cd4bae0f5909884ab0abc8819321225a0a9486a86c11e96015c15590c7006a095498f828b063e3f0c2a6912125d64682991d2670fc94c7e7a58035107a0f74041807d25d64c7c89052eb9e964bac263804722314c7e7a5854d261e3f0a12acf4b224a138489682a521aa1b047a580570556431c01a82af2206449498b8fc3025a023c98f932101061f943f4914d10524c14821806701f208a484c811f04a94226844826aa6434c747a5531f9e960c2c474931d83d2426298dc7a9225d4c66040811f21314c5e360805702124c5618f808123ca0a2a989c11121314bce979912ea62313a4252530b8d7e01640188115261612c2987c10521314bae7a584c10996131c975530d80a63714985d1d700fd4b8e97190fca52b141c258929523a14c2601c82d323914c1e01f838b04dd4c1603083b525d9488e03286bb0d1a131491152ff8082131497f826ea60718042ec4153835e054a41cc83910a60d52980c45d22854bfe8d188b72485486e2c8921aa5fb182c32952fb80821a6c97c838b10fe1f7c13752f98b461252978d26710554bbe2ce818aa5c71d2c39992e322494bae89291190d4221ea974c5c1099212ca973c69b239245dc24a47f388460c12007c7f3001d201e4038886a5c7152c89652d7854a44aa417c6450ba92026404882ea5ab0ed491b52d18d1e1b823bfc041092a09bc2ce877e8a83015c940453b8a7618142a052cd8d8e019418990bea4ef00fc93b52c9867a1b548ca41a3828207440d1456580c61592963c3f308e14b0622d8472910b017c6e2831511094ade3a5873121594ac6308861b0ac54ab634e85c8a55316d42545293848a070a948c6730e114a26283866ca507118423b527f88be407293bc5a3092149d63178650a4df1a9c384526d80c24b1a1cfc39f0b6d202e346880aa4d718b42dc5269833a148a933d1cd116149963279148a4bf1a3437052598e8e00221e3c3c7103548fe8cf85f0a4771bbc45352378d1a090a917c68b0dc1434601d90d08d2f1a5c24a522b833212ca908c5c321611fde3fb80dea2631a8425240e1a26203828fec60d0cad47ee18890b4a3ef08ac56251ef889244ca8dcca7903422a528dbc25f005946b632e91d0a3571fd406e47f78fee003a2eec6a70bb945462da9150a34b193c123519989fe02526e1cdc11b861872120c64d048146163ee883ca2bb143c8e8515380ba454a8abc6bb051544ee36984bea0ab1d2c82a5131a4be0a22868c50f238143163da87570f65430602f90a6a17f427445850bd8d4e1292056c0ad005942ee3219148844318c411050b7863e42d606f925f051542ce30585baa14f22c43638311213b222c3a8828a907f46f431f883ea0ab1ce4862504d8c9a11b48a4501d8c9a45227f7c24b16f13e6e36d84be9f2b1b3425f40d781ae148a7b2d161236d3c0e24291ac91d3015c92c48df89a2499a46cc20522ad0a6e35d829a91af1afc954486980ae21a246ac4cf24d5233612f9198918b1eec89848c38882457243dc48510f522ce2668aea915f014c8a948ad80ae4b52455c0572555229e2429276914b019496b48a388fe49a2448c06525c521de12c8f94842b07fc10a4235840208d211cc201047109ae12c826a84df0964137421783fe085a10cc1ff0431084e0ff8212892311f4248423b840208ea11bc201046d0a2612d8288896711fc259428b84b60a2a25ac47f0969206e26c881a900721dc401481d90ee207243ac8af11211fbe43a87ee8fbb22b43ee4889915a2222447c8c3111d1ff646187fc8fb323543ec485991aa2162436c8df10d9200646f8800911b237c446486f91d221ba0a2c8e90289216e474885a912723344494829919a20a23f8c8d90fe11f4646b87d08eab23143aa4669916619a22ffc8ab0bfd21c645385fe90df228c2ff486d914a17fa20ac871082921ae4368414900b21bc20a480190d610520a2c8010289200e40281448fb3200c0a2400f8fb2003a3e8c7d1001d1f763ee800e9b8f08149644dc580be47da60fc0652561278626792d091a7) (ReplayFast.packedGroup 6 0x1974270931d04a1035e3f28691229a1f9c12d9305076a0504333828901ae068a98ed2f322563d2c8018033016a43542d691031f86014c0f1929d224a042403e87e5239a22c489084e903f6283a979cf4b200600cc2d691031f86014c0f1929d224a042403e87eb1a1e1f9c8d18211231a29ac863529d9e963f0c987934121fa400c1088f4b0b5a440c0f180b521aa00cc7e1805300fa1fac1ee8d0f117617a48638a6b22320aac89586bb2113137492f4a6b809a0b6445f45e98fd6343c7a581e30a230e2c1f445098fce468c8bf8f4b0066142434386a325e613748954509808a1fac6878f4b03c60a0416cc37f07d1084610882d9224a4d041b190fc85b30b3c8018f4b0b5a440c0f180b521aa00cc7e18053021201f43f4885305b20d5687e831106a90b661b18211a0063d2c2d6910303c602d486a80331f86014c94e865d0cc20b64892810900fa1f9c3f291a3229a4aac14592ed21fa0c2c18b831b07620dac167814304d6431a0a1cf4b200600cc05a90d50b5a440c7e1805303c6042403e87eb233e1f943fa87e70fe2096c74b82cf05e23dec04480ab0152148c283850f0a121444108814302b2446443988810bfe130406e863b0bd10b6694e86610cba400c7a585ad2206078c05a90d50066096c7e18053268243f416c808311d21f9c18587f123460dac167826b218e0bc41388f7b011203f4054852302ae29aa135c38b04d50b669a090fd20063d2c2d6910300663f0c99d912b05b21f9c3f282ab23464534863931d07160c2c844529da0063d2c2d6910303c600cc7e18053253a4c3c03e529d816a435494e912b0d76400c7a585ad2206078c01983dd11764d2c46f9120a6974d2c370529da53a44949a090fd20063d2c2d6910300663f0c16c87e70fca468c8a6931b06164c7216ccf4b00a64c3c16c531d816a43547a58fc300a6095498e828aa683400c7a585ad2206078c05a90d500663f0c0298255020e01f43f2914d25564c76363934ea53b3d2c27085ad220602d486a8f4b200600cc7e1805303c6042403e87e50fce4a7489591cd22fe22c489092f9223213a4542531b86d60aac16791c9218d4a767a59003006602d486a85ad22063f0c02981e3021201f41ee88bb0d76138c37045ad8b5a400a19bc3371f8516b67a58fc3261e16b4895929d21fa02d486a86bb1e9600cc7e180532676020498ac3dd11761b84971c68f0552431a96bc6af26814a7605a90d51e9600cc7e18053020e454c41e83dd03ca01f22d6cf4b03ca3d2c15690c700663f0c02982af21fa041c0d6931a867722c48904337a61e3d2a128d2f9223106b634c839100fa20b413740b5a5c644ac0d680b525c644ac7a58fc325ae43f40838053066e431c01a82d90fce1fa48bf88290676410c0ec929d0b5a44641bf838b0d36400c3ad825103110cee7a5931d06751dfe34d877e86770cdc8638fc304aa1b5496b90fd0b5a0e2c801814700da3d2c01a8053020e0b643f58d0f016a0f9c1d791952326071419d864922910cde97182a1225502d6971912b1f864b5c87e81cb016a410c19b9119054e440c98a929d9e961a840838053006a16b41c582d9071a400c3f2912f0b6a012c8e692dd098213a494e9120866f4b8c8958f4b1f864b5c87e810700a60cdc89781ad1e9600dc16c87e72346155498a433783964b8c8958fc325ae43f43d491030542431c2d68f4b006e3f0c02992d721fa041c0e592e322564d5c03f87e723460a84863869b26123dec971912b066e1a6c98a433786fe3d2c01b8fc300a64b5c87e810703964b8c895935700fe1fa441487e7234645fc24a91d10b3a141c97c900300860a8486391c9059e0cdc952818ca6af136c7a5475b9e9600dc2ce84db09290cde96b90fd1e9602d482181cb1f86041c128c20d213208ac12841ad854e440a05ac1cb25c644ac7a58fc325ae43f408382550daa097c0298e9b1d3201b41539103035a4654150830b06760cdc863803500fa1f9c3f4917f2346214c2aa912f0d3e16b41bf838b2006051c1aa826905a63dec05a911909b612542ce8781086a1bd63ad837c816b010c24285b5005a12a405a818c8b5b3d2c01a810700a601f41e8c5ad0fd506b67a592d721fa4b8c89582a72206072c7e18107075e06b498a8f4b00a600d403e83cd8fd6343c1f241ad879a0f4412a86d51d363a640d68435066e1bd439291998c961f2a0d6c1ad075e3d2c96b90fd25c644ac0e58fc3020e014c8cc9119006e01f43f58d0f054e440c0e583e6a333106c1bf92e322560a9c881806d04be121435082a1218e0e341c5912f2006012c2da8781005a4664254478180861e02979d2f3260e431a979c6870d5e1ab49799118a6773d2c268934b22414b8e99d912125ae4b8a9aac04709454d4e08391f8a6773d2c26886b91f86014c96b90fd020e47cc7a58081000200d40f7933b218d4d2e12a934b1e954d463479308a6871abc02684a8a67300c48fc42cd8dea0b3296bd2d704aa3f0c7a593432672138c2689125269f152c89053399e96014c14e90c7006a4ce29a6c03701054d2e27193478a9644929a1cf4b1f86014c9a1934722414d2623387caa68f09542a5874722494d160a5859aa6871f948e68f4b09a24afa94bd297251f00c4029928ea683013496e419388fe096402a8031116e22d445d91a3239a0f7443b84b30106)) (q (ReplayFast.packedGroup 6 0x16b6054855d04a9169e32485f48017020c005800087b71aec02b915725da0dbc1c4c45506f30c9c427880486ab1b1c8fa4337866e449219dc6410f950cde84c811f23f10cc62ae9120863700cc94087850661095e0f191a08483169c34b41a3806e237a05ac3dd117602b635d86e0815316b47a58fc300a6068c88c8037066e02041ee88bb016a02a492f912a81533d2c7e180530b5a068c88c8037066e020405487e722fe02b205ac0a90b5a3d2c7e180530346446401b833701021f9c8bf80b521aa1aec89580ad9e9600dc3d48852815316b47a58fc300a6068c88c8037066e02043f2914d0fce468c8bf847d0152055405a90d504b63a5c74d8e9922060d541208257075e0f6c1eb837925da307c144833b03220db41b9865d0d7644841858311062e0c6c24a912b090e01bc87e859d2636062c05680490b3e3dec863808904de0e242f4425784821fc412b8a6b22921934535425781521fc40a385ad1e963f0c02981a3223200dc19b80810fce45fc0e5909924fa44bc33085b30eb61f640d191190b5a3d2c7e18053006e0cdc04087e91052095a562c6bb22d10cee05485ad1e963f0c02981a3223200dc19b80810fce45fc93e912f0cc21d6c2d981cb028e09041aa87e5239a45348d180b521aa3a6c74c8c1f0512498491b9121061643f4895848700de4c6c19d80ad80861e040c6881501591fc60fc9103016a435482183b51e9607641208fc3213208fc8fb4241a2063d2c7e180b521aa1fc484c81e922764a5c82183b50456090456252978b5a3d2c0d19119006e0cdc05a90d5252e4abc89052978fe23d2c881909903d244ec05481470b5a3f0c02981a3223200dc19b80810fd6467c03792bd038944ee7a59103213207a43f885ad1f86014c0d19119006e0cdc04087eb233e1f948a680a9016a43541d783db08ca307c0a3912100de4af40e047f183f2072c2d68f4b1f86014c0d19119006e0cdc04087e910521f9c8bf80a9028e426493e912f0cc216cc3ad82570fb302a410687f103190d5688185ad1e963f0c02981a3223200dc19b80810fd220a484c81e90fb20d52535c0a9028e16b47a58fc300a6068c88c8037066e02043f291cd016a43540df81c300de16f489086c709650d567a585ad1f86014c0d19119006e0cdc04087e722fe0d54429d27d225d0d562d68f4b1f86014c0d19119006e0cdc04087e910a602a405a90d50b6629ac86380490d5a0a04167836306a929ae2d68f4b1f86014c0d19119006e0cdc04087e70cc207a43f488292346472412b82cf0b663d2c0d19119006e16b47e18053066e02043f3917f0cc2474428380a90eb61fc4053818d254a3dea2d9c6610b5a3d2c7e180530346446401b833701021f9c8d180a906fe16ca3f8cf4b0346446401b85ad1f86014c19b80810fce45fc8e891a30152012402190c71ef6029c8e4433b867604da3ecc20d04ad19862d68f4b1f86014c0d19119006e0cdc04087e5229a02d486a865d0d361a3495590c722560aac87e45e990d61f6429145b384de0e84863433b84aa152c19d45ad84aa3d2c0d19119098e448426b93468a13022414480db0336148a1f4c68f006a1aec02987e70fca468c8a6887704de22bc8ab92ed06de10e418b831b07cb171442082e28347068c7bd8fc31e960fa4895932f224a042498983e487d33d2c7e184e5261e0f961f28f4b25d600021f2c0b521aa3d2c7e180530fca0f748a688bb0a1244ac35d84e5115e0fa497690fd25c60f9488145098fca47340d18f7b0152012c05a90d504aa3a6c74c86a1265e449498988b1224213a498892dd0a4e156491e43e987ba22ec05a90d51e96094635d84e50dc1068e054804b016a43547e18f4b034644ac35d825122a244bc34584e5252d094605a90d51e96068c89586bb1f86130494787e5229a014c97683dd11760f94128910287cb02d486a86bb0152012c1da90430dc2051c343868f0d16431c89783a10b6a0a049a1913d0319094605a90d51e963f0c0d1912b0d764a3c3f2914d11564c5487e41a39f863d2c07e8031016a43540d191210d8e084626791f883471a84054804b262213ec05486a1009613a496e85b32622095404b80d78a9614f2054c0b521aa3d2c7e1805304aa3a6c74c9003006616b488181e3034603ec03e87e70fca1fac06b917f0fea343c82180a90cba1b1c35d9121225601bc0a191190d4213a489d854b0ab2154c2e5861d04223dec09c808901be0a1c15583e50716431a108c0470a6612920a1c03309b64be2054c0b521aa3d2c2d69103200600cc7e1805303c6068c07d807d0fca453495590fd015244ac15585e9218d02a605a90d50b5a440c7a58fc300a6400c01981e3034603ec03e87e5229a4bb41d8828b06360c5c95590fd07ba22ec3f58d0f0fce468c8c690c70422446402686af0152449427183e90dc20dfc3308143050102a67a5803300a6078c07d807d0fd6343c3f387f1026642647bd820f011202a41678a6a842316b48818f4b200600cc7e1805303c6068c07d807d07ba22ec84441a3a0063d2c2d6910303c602d486a80331f86014c108929d224a042403e87e70fca45fc8a681a3255643f4128912b056e4bcc88c90d10a123dea128cf4b0066014c0f1810900fa1fac68782ab0a22431a0d1cfc31e96014c80180330b5a440c0f1929d224a042403e87e722fe) (q (ReplayFast.packedGroup 6 0x4e0602c8526a6ff12149bf82d712fa14546df82a10e7e390a9bfccdf05421cfc67b497599fe1ccc67249738412082c4ba897300594df616a8cde900f16fc4039298a6f7029c10b53798d4e1a942db41bb837206ec01653778b2216e29bac3a126d9122624284890a6d103e2328649037a17d2172c649036617d2170c2e5081e0b82595c43f0142085a1b3c367165631a28ccc79108ce46629b9c57b237d19ee33d8776a6db1ab414043478f1e191c3e54343868e108c1a153658c8a06bc2ec4dc782ee371a9b1c44d26c54d1e3c7828e96570d9c595936522764d1a9b2c36716ce18c49898c6a8f3f1e7c9b253598c8211ac3e651598c6245629a3c24b150945ae23093689fdf1da41c94367a68e2cac1b3881122d62a5c2058fef08922fe49b69359184245e622e9178a6b30d4c22086ff08b20afc06a931910822124193871526b14db604b80a522fa31fa8b5c811268e2cac1b3936d22d6118428f936b26d21bfc3208f4b2626196431780cd0cda461c2a89373144a2dcc5a380a501aa3d429b9c24b152629b47e18a90a2d720448b55371a6320c9c4248840a6df117498ec40b26394db6526824b16722fec9b5c63126254da622283fd08e94d9e1a782bf0e02029c1715365836e0f629b1c175043d3f0e21f8fc30ed220744739314a6c30afc1f2535f879201b48c9535d888a11d29a7c5c510820b7a9a3d34708922cac9a7824d1022102423a846115314d6e1ff8474a6b3322c9abc64b1f194d3e9a7934690231024408534f8892102423a846116294d1e595920b06d24d1a9a5c7910f954d1e9a3824d049228929a3cab70496283a9a0c80110ba0efa99ec82710a14cee2249116a66b4c544608218a66718b44384b2b976610245d98b2b08f14c76224847496572ecc1ae8369173628e498e8ba5178e0d9c5c786ff08822ecc2308475178a11243208b2b1e9618ac0508bc126320594990c8472272086298ecbb3088a2ecc23a8461178d4c6e1ae8476a6330afc1a782e2a62b1c0c31387c0a627190432a530f89f614da95ec50325790f163ee866886cf0f141b38bc6a58f116c96353098c5a494a1cbc0e9067d0d9e1e2839716562ecc223846125060d9c23a8a39049e102c5644397878a2ecc1e28bc5072e2f1a982c3f108e14bae138837507450f161e292eb18d14bce37e87c0a5d744bc5b3824b25c72a1489d8c68a59302dc964435b858a0d6c074872308d60d12964c0af00594af60718094a54b0d9494ec27105614a5e46d881f0475498635392dca46f02fc09e51f790be208a8f7c44f0c623a6a1e2d1ef078a47d6205836708f147be1e2844723de11848f14397888e4a0c10287f10c620e5c89951ef878a47bc8b5d16b225e2dea8f7cc8b08c2462a8f1c40b08e93fbe7f78a96a2f705d41d3516184e20e9284cc44706b242628a8c5910bad45062058478a277160432c5121881644661b18478878b111c88c920b06ce283c1258ab7162608143f8863122662c541cbc4470f6e118432082e90f9611d43af8149072e0f141be511983960924890913b22824462892c3ff08f1446688c91250c6231a28a0c36722824a0c645514b80de464a8a0c36725062dec05d87f0a27709241268a25152e44be318912b8c7e1952892d12122323a6c5818bb3049a2a12890c447089e44665b38b0304922eca402c64320b10c8e402884f0645445e22d83f508e9440e0ae8214a1fb45b41c950d588520c02863c5fb0a3942f60c19132a133117423b50438c6247ba801c19907813b7e1b785c490e318f432a451790e2145a28ccedf0a313f0e21c8621014e3dee0b282189e9718b432a4ee5880e20461b4847883e320440f84edf911e206274dc0bb044920463ff88109d2f0b243844a6b809642f2429c45b07d645023f8c63122f51f6631882248eb71ff441240618eb6018403280631dbd01863ad8f0b00c23b923adc05500ae0164811469780ae133c363808323ae12ca330c69b2611157e34f86a1222d14ce029810700f90cc60f19307105a000212ac0410aaa45dc93e421d80860634102821d0c3905b6033914a815314cc0b680a904aa3d2c74d8e990abe155c198802f006a00dc01990c72232400c351923d25b90cc63308255015215748908f4b0aa2449426583312631198612a80a90a6615748908f4b0aa2449426585570abe0cc40b68e9b1d321f9c3f2917f2346473445884b121aa197412f8069054a0a8415390fd218e440c98480350aaa47241378f7b225e0b3c1c5808f2006010c8a8911923a2141c067821d22c218740a5802c8b5b1b1c14545338dd205b2293d3090226478219bc65d05150cc612a80a906623d2a0b6c0a904aa3d2c0b6833180b20cc20b6c0a904aa0cc489586b91e9613442d6802f006e4464019900300623dec2588337218e1abc7a5912b09a21ae444588890fde22ec0b682a9073643f429993350a4e4d0a299cf4b03964cca0b6c337218e1abc89580a904aa3a6c74c922f225e0e842da828126860bc429382b900d205b2293c281018a06220b6c08f090a0974016814b02da4d0c299852723c516b67a5912b09a21ae419b90c723e616b22f4c069259116b67a5808101064c8499e43db8d1e00d43f387e52346453443b826f22ae10e415f83da866f3d2c89585ad2242134435c8035015209542a883368b6700d408991e126a1) (ReplayFast.packedGroup 6 0x194944935f83de020a985c07904ba107421782ff0cfe4a6634e870aa513136c3f387e522fe473495a89e11c2e1e8c70d48e98ce61c42027ccaf009e1b2403c869d002e00643778685261637f40178ce509b64a242a58e0111d2016426d87e70fca45fc8e692b52532385c3ab8e1aa51337f46728e0523964a249cf404fa61637f40178ce5195e136c0278e050a1e4a246a381e5272a49da944c11509b600bc10380491b724ca443f87ef001602040e581ef03b6015c6fc8d7326be374a027d30b1bfa32bc26d802f00f23394217841d009e012417f8db90d3623a43f3917f25124742474c00b03d6366a027d30b1bfa32bc26d8e13005e339421784251a8e013c0f2800b0fce45fc0a1865d0542374c1a088e927120c7c700854d1a2d4e269c59388a73f013c9cec2730e194c2e03c8ce5085e107402682ff26154e6e36384cb23f14e2e105820701f603f407c8d16a617012c6a38caf03ca4e2c657869d0982126427684e91c0a380498580851c254e2e657938b272f14ac336538b9c0a13845fec20701af0d9c6cd407981ae01e47078ce517fa37f40258d47195e01346dc802f03ca4e2c26784e11c0238142a68d1700a603f4136882d00f94e2e657804b1a8e07940268db9005e4e2c1364bfd80f2339470780d7005e1a4c5fe82dd1b7201246578d4709b607940a1939590fe1fbc0054bfd8c12186c246853f00f23394707851501ae10742178305272a01245fe827717c52ff66a38205167612345fe539580f2339470780d7005e32bc6dc85150d2609b4418887d09b6474203cc74300f2331a9c9ca4d1672028c5fa5387840e09aa9bec54d1a5509ae1b38dae80f31d0c20e842f060a035c1358e4719f600bc08980791b9601249be8e7f27264e1c72f855d0e663a3a9c9c743083a10bc18280d704d6391c0178cfb00f2372c024937d1cfe13746ae8d2b00a60c6a9bece4709b6391c03c8dcb1aba4e5c3f387e522fe47349be8e5f11620a846f5537d9aba391c10286090c2e16e493b85a30a1e39c42758bf7014e2dd203cc1130cc220c41ee80791cbe0164263808080f34df4330883110fa0f7441587f500f24a3c99493931a5501e608984d700f239c42a5854d1d1e34ac044831501bd4df6330883107ba002c29984c709ae4e52135ccfb005e0134025937d1b96331c6ae826b272d4e6602a81cf00f94e5e0f2800b0a66133c27093959a56397c9c9c54d1ce109ae67d87e7234647249a8826b0d3239fc71687a91d2502ae044810101554e4628a84dd23a14e3e271855d1cb54e2e41883dd00154e0626784e11cad2ff6304861702ca16e45fe4d658ed205946b252dba3a246de3c28080932f0f2492e497399da131c4b9497b8a9a39d24b9cced19e2135c2a68cf292bf082410381cb03c6073c6de8d6b129f0f240df493d9b7e131c6e042d580aa073c96d40d78412082c06b82d504ba46d44a7802d12be24f416b938a927b182430d853f085e08142128cfb1d1e25cc1a08deb0626265c053893c92e70a843998e7e92bf1074217830505aa082c104825d005a19bc1408425228625e216ac0d7083a10bc1828209084a082c4af82d526fa25ec4b9834104be00b48db938b0a2a4e4a8dbccfb2702372a4b9d37d0412082c4b9938f236e3a3c6e583131bd6097c9c0802ca36f25cc4bd861b0412184410585130a2a4e549c88e750ac20c4c24391b71bc54e5630d82090c22082c9c1825f005a121c2b553918412082c10380f90afe4e4c0168671094a4e429c9c48527231cb4725538f99f64e2e3968cfea6fb4e2c9be8cfa85ab257c06b841d085e0c1430d8209084a1824105853d0a7e1214016825f068224e49c1897327160b5467d538b85a60b5c6e55383a7060c541888deea707186c30886090c2e344c1898d309273082c103893892bf035c20e842f060a186c10484250c12082c1038e0f19ca384c6dc938305ba14f429f8485005a097c1a08dd312e60c7c68b89398af603e206bc41d085e0c1430d82090c12082c49c8e0f19ca253c6dc82dd270614f429f8485005a097c3388dd301ae09b4700882b0d8e01948a6828b040e257c2a8857b1a2e035447953839b720b74104820b12f6144c28a8e051bfa1214016825f0ce2129427682b4929f3394707841d085e0c1430d8209040a1824105825d236a00b429f8dfd090e1454349803b1c0225f44a780a12716474443f8caf0fde4e0a9c5c4c7195d0b566708cd519be0c4416a897292731d0c49c47d389821f4a9bfd1e5010125ee104820b12f625f40164939883a10bc182937f0412082c6f5938b005a0974338938f1c8e035c72f86c719f609746e582d3040a24e401c8671272225ec25280a3098247e4663539199f609746e582d30c36182429e857b0aa223cc0808d2a81af186c304939101ae12929c8c4e905694e3e20e842f060a37ac12e8dcb19f60b4c30d8609091a198429f882b12f645342878e71271b4e342a58e5ea71b1b1c032938ca7171074217830526fe4e2c67d538da5561544695538b9bd6121c72f86c7090a391c01d8cc702264e2626391f8a6ff0824105825f005a1214243937f19f6391c72f803b2702372c1508cc71cfe044c9c3c4dd270b1ae48fc5381890a391c34d803b090e397c66384c727014e0e02c8080a6ff182430d84850a7e4dfc304861b090a14fc16a86fd12f9))))) (q (q (q (ReplayFast.packedGroup 6 0x8248da82ff12724ec44d286110c3613a42b38f9b04160824243825f005a012c8da802f083a10ac27080091aaa0b4c0f28ced054e0e8c713838b148e2b5407481b7112933b60f286110c2e360c2ec8055035a1e8c73c4939a78632fa09ec085007604f465f93c3027a326c01d8085197e046c49c848719da4e8c8e553c38e72332a9cbc69d0856185c37786850f521e9c3b0413d807602149d8893900f21a7430d8609027a338402b9397278614e449e80810fca453485b85c919fd4f0e9cb813d19c2015c01d80852762082410591b52746359467f93af8102479485b5397827a02144d2c4e119e504f601d8085276226942438939272e4e8c09e84e11ce94e8e20e842f041608248da82ff010a00ec212855d02720cfc158840914b904f6217820b010a186c3088425040e1c5409e5397810a186c2178611084a182410582070a7233b409ec341027a159a733cde309ae376a431c05710c642da676c0790d3a10bc104841d04161bbc38682ff04e6097401649a5807602149d8893900f21a7430d8609134a14e42e48031090e08241058ced04ba00b40248e6700ae02043f387e522fe453485b8e751c9635842879276a33b07940004ced806233b46f18ddb1b6a3a763309177265133b6018805701021f9c3f291a3229a42dc6e686611c95269601d8085276224e4104820b236a269467680571ccd33b66768e679bc61ce46f74ced806202043f2914d041608248da90b71b9a149c34c82b10f523a724d2c4e90aba04e41588409150924e60428ea1007608241058cf7198639b46f389390e723a0c02b81130062143c26b80810fce1f948bf914d23a2197445593c6868b153469340859d420d1401d80850e6e3a0a49cd3a31c850d1649c842f010a10741a282ff134a4f125f6cce11bde377c4428d12934b0974104820b090e467249cc20b04121074217834505fe097403c869d010a10941508341127209cc016867d0e1124f6018803719d90d1601d89a5275e021403c9397134a399c2bb803b085e109410393c306820d14150854d054e4f249e58587127a0d9c6ca8cdd05a62fb249ec973127a0b4c5f953cb8a9a0a842bc8a8512e624f41698a54a79310742128470a7874f0c20e842524094f1630d86110ad54f0e7338939007604d452eca5d069e292a733c66d00f134ce7338e9d1b8a34ca94cc6bf23f137466748e231c3e36f402c869b0a4d34166828e530cc237424d2c08519961cdc01d408580f21bbc4d292990109359601a803119bd021603c89a527163a8401d8cf71986390c01880851b92198434d883107ba3594293928f00b24f226b2c4c71ac902169e186a9278a02129e4ce5b278f1574693537580924dd29e2c2070aee47624d2cea1085e107417f89a52786082c10491b5040e152c27991d986ce36aa6b2c54b1cb5277602c91d913c1269620e842f05fe269403c86ef0c2210943e586c9054210bc21287250aa20cfa4d2c41d085e0bfc9e1820b041246d412e86090c2e1e8c2db8273005a45941048205031a1ba44ee89a51aca252a9e1c20b041246d42a593c11976130c65b53c189b6133c71d53bf8a964efc26e84d127494efe65d84c5196d4ef69de84dd09c638fa9deccbf09aa32da09ec13d01f14eee0538a44a7731f9c03e53b7a70a4ed63998e62a7171a9c9c553b38e9633ca9d8c121022633ca9d7c11d022633729d6c61b0c2215829d5c73319954ea62bf8366910b02240808884a74f1d2c65f53a58a9638ea9d0c04b0e1d4e2e2958084929f00c41048207001602040e581ef03b6015c6de8d6b129e36d29c4c001001604846794ea18e9200ea6facea10daa1b446fa4ea19d421b646f7525180b212ca249c3a10319035e37791e8807701e4672803b1c12035c6fc8caf006213940f7800b0fce0f748bf91a31176124c24284871bfa380470dc6b922d1124e9288dfd0d1a49f45629169272a385c6e986b30d6a386c352875704be124c70952518412082c8da93891b7200b4347825f0dc21aec6e9492984ba097c1594499896e0d9a06bc40d0076382403c8209040e12640e081bf075e0f241e58dd301ae4e2c9cf824300ae32ba06bc617040e4e8492880d6893308241058d73093224a424293a5005a097c6e949298412182430b820b1bfa0e7c6a385b90b46074c494892500590e7e10482050c12185c0c3839f03094e9601d82830412082c9d1d1b505694e8626084d909be4c2e6fe8e0511ab1a9c98544999ae600ec7048ce50932374c46a938b89ca32ba46ac6bb273e3394370802f11760f7465781db0015126624c8e011c1200bc6b9842f0c22109430b8caf09ca076c46a8dfd2742386c2ec85c31f3613dc2bf919b271628529d0c00b0fce45fc93e87a51c2d235602a84e5273e00bc026804b1b72351c94087e707ba468c45d826f0722385c9ca87a51c3512660178d731c120814308861709561ae426685c10aca018c2eb888b0fde32bc0ed88d5157a01fc279849901462c5a9cfc68d0d1e37f40268db8a72b1adc3705389809a012c6dc918d1a8d4c2e29584a4809f1a74384403b99ca082c104804f261600b42428dfd0076121c700867d00f21a74217841d09864e2417f8db90e1a1a6c28391d110f221fc8e687ef195e27849ca8e1b0f4e37e29cac05926bd4e262438e01090a37f401d84c305420ab46e98df9195e) (ReplayFast.packedGroup 6 0x2ac74e83db1bd601a414e807887b702ac6638115093234ac2b6809707b639fc2d982ab00f116ce02b828300d6019c15682d687b7331c08a803100ae02043f3917f01561264695856d0c36182404b853d0412082c36f90d11c8e46d4440806b09e902ae6638031022a12640fe8dcb015639fc2718e791bd6015c39880810b660f6a73ccdcb198e02ac73f84e30062126469580970412082c12f806900f236bc1518e2d03d2002c3f3917f234643448c68e471aba121494240ab893234ac04b80ab1bd60a94034800e8157372c0558e471cf23a762708cc69cf3331c02b8031022a081c04087e5239a09ac333c4e91162397a055ccc70062045426b80ab2652383c43f82a50fde37ac2afc0570101126666380d30ada186c04b86110932157c8e1800e8abf157c71684990062082410284e1053a0a949478dcb1cfe1f9c347917f234609bc9948555231a0dfc7238e931aba012c2da818c8abf0a8c24cc4e1251e4794044810300a637ac24c8d8904b600c494787e70fca0f748bf91a3239a036c45d88b10622397c7078e7925da495c33386c51cfe148c05481410f4e3574716855f0556372a2afc56d0c36182404b853d26521554723855f00964c4273cc3b5050e0ef471680a90f4e39fc15492d11b9512666f5803100a6138494787e70fca45fc8e688b11cbe39e48a692ed075e126273cc65d0d761b1473f8e990cca13a48ae8e4689331f948e68209040e22c472f806f039212646d747d1863e1b0485a40db84b61fd48a6828b0512036c333819b0fa1326e265938e97cf381473a90b71bc52f860ea8862896b38242688e0085af37ac6c48e5f1c5a39c436384cb23cd083e0078be1193a01a465580671946083c73c82ad19660ed464d8caf096a331c16b841d085e0c14215842507aa11c45f34e79801e2f8464e8069041e12d46638c9b00d632ec6558067194632a4158826d1056453460f83bd0f4e334225accaf096a20e639b8cca896b083c0078be1193a20e40338ca300d232ac0358cbb1966224441e88890d8e01442e084b49073007c01086c9272d083e6578cc3274e003c5f08c9d00d232ac6578a4d1936083c18985511995083e64e8069195e330c15c80e5193a01a4655805100d632ec363828b0e7e331c41b91a326a232a43548067194600441028839059e0a04200839b1942329c10781cd140120e664e8069195601440358cbb0d8e20e41454be1801e2f8465d806f194632bc0388cab06221094069842f067e034c5268207026a329c1158a3297c3034c526800f026a329c73c806d17c232aa73cc4ab0c22185c1038ca30bae08ac2e08a3e97c3003c65786c719360224526805123f52b560ed85c10d2d29365268ad519ca04446574ad5823a045c64d4a4d9b3633740898ca6943b11c44de42d38c361844304861719e20b4c6e149d99bce1ccc6f749739a4e0c446f349399b6a0c44688427d9b6a454c6e4413d952228940538a4c8137186c25591ec810b10bc212820b040e03e42ae8340807712ac9d6400f810a09f465f800f1cae016449c803b276233cc750809b0c3618442b08973255e378c150813d001125ce042800f04fa395c65f803b1d42026c03c842f0412107410584c70f0a38fc8da82fe929f4abc6ed49398412082c6b291b5127923d607481388fb7100415847858d3a45ba248c0810fce45fc96791d084fb1d3401d41598542377a04dc61b04120814304820b19ee330c7368e5b00624ec4265847f00b21f6c13e82d31b9209748da853909e2390c5b989d913b6026c01680491ab205643f3808082b345fc2918159092109f667b8cc31cda396c9d887db00b2132c018861b04120814304820b11ea372412e91b50a7213c47218b7317ea276c016804904fa356461b815d02ca01fc3c2849091eb0164265803102791f6e02c84cb00620824105850f1c8646d46e4813da59e149a007c0851d4200ec3ed8e6d001e1ce4741400f8076021475087db198639b467b820b0412121c09e825f005a00bc03c861b0c12003c29c8e430156372437786a9273902ae26b8e9c801f01e43778ea10fb633dc1058209090e04f412f802d010a00ec217841d0d4e46d417f8dc904b20b4c388804b1ab2330c9d88cf7005e0814283849d0aba04e46938a51143a23d402980890156056400747db827a01e4217841d0d3a1f6c37782a105fe1c2a3edc13d054e1f6c49c80850c22186c2b3894f0c1214e420e84250f9a11cc4af8cbf196e143c639495f89b6138471f494f92e6326a49cc6e9010a00ec49c813d054200ec0428611027a3e6c3ed820b0412121c12f802d005e10bc20e842505fe253c33287cf12be2b545f082d317f5337e0f78e1e97c307bc6de4ad5840e0d9c9c487e723462b543308d9495ab081c4d2c3671b49257e103836719b9253e9d886110c36159c103836712be253c66e495f884a10ac52680e9112a1e5c1ec47db84160824243813d04be00b4042803b0c3610bc20e8611085646d4274804b05fe159c49c93b1134a0a9c1d187db0cca07dc66f8be1129f0b4c00487391b991f6e20e842b07463e6c30884250c2e1f3c2ec8ad5112a0ebc0db8cdf17c20b4c4a78d3f1b7a1fac4af87da97c3081459c8be115b205740f78d4a99bf107421583a319be335c67481e319db0e2c5774ad581d22a624d2c03b010a04f420e842f0416)) (q (ReplayFast.packedGroup 6 0x397c02c84ed1cfe1ae4260820701061f948a691cd24a215942de8d8900ce01b46958deb22a6307c70783af055207ec0e1426b8326372c026808b1ce2094c663803109ce397c02c84ed1cfe1304104820504d6020c1ee88bb11663a4c2da849284d701346638209040a072c0f78185073638b20c9ccc7006209ac6ae804b011639c41298cc7006209ac6ae84ed1cfe1a3c2738e5f0d72130410282d71d2622cc45b819311be468c6c481cb066609ba16bc26b1aba022c7388253198e13b473f868f09ce397c10482050b6a061c0e588de84d7022c7388253198e13b473f868f09ce397c0f288de84a70b5c9c3826b1a5601ac12941678d320e440b3426ba70e0b5c1358d8900de094a135c26b1c8e0b5c008808b1ce2198c66380350062372c67d86af10f5198e1358e47011639c4747826b1c8e0b5c028808b1ce2198c1ed8cfb011236bc1158cc70cce46ac3f2466785ae0144333466390fa09ac72382d70022022c7388e990cc5199e333807c9d334cbc43d81330d5e0ad2331c2d700a2331c6d781d500fa1f943fa822b0cc633ea747c0fb07b633ec07f8dae90fb4e1c16b807104a7094c72f485580624a3c04480db81b61f92135c20704d6136c663432f811639c410582070a9a03e472f832f0d7213146f580650b67082c10380f906160cbc258909d1bd514de52380a714dd0b5e16b8e7f040e331c6d784e506cd0f6e023852d23fd0b5e663808b1ce20b5c9978e47006e0f6c70785371aba16cc6e5869b10aa37ac1538e2d03c64c1c4158831239a0f742998d2b0a9a154472f8e8f00b21afc414485585ae0f6c29b8d5d0b66372c707808b1ce2015c42a8879229a42dc9c68e8e90ab022c738932f1c8e1a6c0a14829898e12c22d9c08b1ce24cbc72380370412082c12e804505420ab40168deb1c5a121c02b81e30b6514de1ed808b1ce24cbc7238037085e082420e82050416010c29b830104ba0a84138802d1bd606142438057039616ce72f84c7234114de102820b018e15ec06743db811639c49978e47006e081c09982ab055e372c716869b07b620c443e83e906c60d5c90e8d2b0286357402191ff0af236bc0828a8c87d3022c738932f1c8e1a6c102820b018e010c0a18d5c87b71a6c102820b23924c1c1678d5d0086031a16bc08b1ce233ec03c82d71cbe15342a58d2b1d1e022466380fd00a60a943e88dea85af081c1358253899e331a0adc1111b5d02ae42a8f02811702ac67d808b008e12141ed8d2b05ae372c0fe8cc7006a0424029815b045a37ac1298e2d1d3a02043f387e507d2468c8a68e7f0aaa021c1c1ce930f463a62129ccc709c2022c24280ab19f6011c0ad822d1bd6331c12983db1a56014c08482d71b9600d40fe808107d20abc73f415b87b6056a129c3db05ae02ac67d856d085e1074180813b0b6508b6104820b04be01c4016415b8c22186c2b6856281170b5c6e58e470d36010423e856d0c12186c29b83db1a5609640558cfb03fa081410590b501f6331c26b805301023a843f387e9059e45fc8d18829019e12541378043087235741c1816102ca056c291808b027636bc1a583e5045a094a85ac56d1c8e0f6c69582d71b9602ac67d85b3059e331c08484d700a63a8634d80411cf347848e443db9cf202ac67d83db1c1e04b42b68ea100d237ac72f8cc709960b5c6e580350d8e47e408f8dae9d43186c308820b040e03e419a85609cf302ac67d856d07b6383c09685b30416081c035835701f10f6e16b80ab19f615b430d842f083a0814304820b06960c046638daf07b639e4067853709c2081c1b384e91d4139e616b8dcb015633ec2b6842f083a0d2c18085b3198e36bc07d80470086391c6ae84d70d36077c244c0010fce45fc0a143db85ae372c0558cfb0ada10bc20e834b060216cc6638daf01f60f6c104820b040e397c2658367091237ac12f8069005a011c0218e4709e2357434d8331054e38b2244c0ab19f615b421782d7083a0d2c18084890b67186c10286090416033406380470a6d122616b8dcb01f6331c01a939a87b70814304820b0032122406742d7815633ec2b6861b04121824105825d008a0f6c6f58e9d05ae46d40168e470a6e121c8ff8e5f01f6331c01b92ae85af3a741ed8deb0b66397c16b8d8900ce39e46958cc71c1e22c4084888b0fde0aa46d7800103d238b216bc5b30ada186c3088563015633ec022820504160b5c707812d05e2031a16bccc71d3a081c09090b505ae09aa85ac0010ccf07546d742d787b637ac74e82d70fca47343338ea18e9639fa16bc5b300a23a741ed80ab19f601142b6861b040a182410582070a6e47fc06780fb05e2383c73c8cc71b5e0b5c1b382ad09e139e62d98e5f1d3a0f6c6f58067218234aa2d9c0511d3a0f6c6f580ab19f601142b6861b040a1824105806b00de331c6958d89021216cc7238537006e033c1788e0f06221d2c0408e7f0fca453414582890d8a0ed474c87a71c5916ce037806b198e014469581091b123a741ed8deb0b6639fc35d91e71c5a0aa43a58e0e8b6736246958deb085e109421584e905560ab4707833f1c5a0f5418883b518190f6e66383db0412082c26584d71cbe391c03891b487b715b430d8611238a0f6a24cc1d900010f6e0558cfb041601142b68209236a09740168487040e36bc1b382a109e102ae04b84991a56) (q (ReplayFast.packedGroup 6 0x37342d9c877239e12c218ad1a710ed0b5e03982d7062a4eda2cfc2cf019d12d61f4820504160c4c06480cf025e0bf400443e98a5e14d471f431580f200bc01b80350e660c520fec61b040a184430486170416370c0fe8e3a862b08141058e4b03fa3732189c205041634740fe8d1085af01cc03c820504160fa414cc02f006e00d46fe8db903fb14d406fc2fd019d037601791f880e7003c039806901ba037c4ec8dd281bf003c039806901ba01e416b80df03fa0a64018897485331aec0078051149a02043f2914d22ae0a6418991f91c010a6635d8a4d23f2398a0fec00f00a229347048cf71bce3a0c01893ae81bf12d406f84cf1cb5037e26881fc81bb01cc2a8800f00e601a416b8a4d01ba037c72d8cf71bce00c495740df85ae01cc06e8a4d01be1ae48fc80312766339206fc2d71c021d2c72b40dd993639b42688e5680e70b5c00780510042293403c82990d5201cc72d8e011a3e33c404481fd251e1f948a687f522a6377c0368d7f01ba037c18583151cc61bbc36a91e9052a1bbc028861b0c22185c2b1859f0e12177c2bd8577237107f62718e57098213741688e3a80e7003c0288a4d00e6134435c85b300da4ce435c84d119aa47cc0fe45b389a2003c02885b30062339466a90a719c116ce35c84d1149a47e2169c68d23a101ce0078051149a382467b8d270062133c04087e5229a01cc6c2806d1bce1b1c455407380f238246938cf7001e133c4428e830dde2934028803101021f943fa91cd01120a6435482d70042064445180731d161b548f482d30616167e377861b0c221c9438485630aee1e6c3cc857b23720372169c4cf00a200c404087e50fea20d214cc2d7001e014452680791aca12d404087e723460a64169429385260cfa169ce5b1c020b4c43b8dc0853329346b2807905ae12d49c2800f056a0a640368a4d00a2359403c82d7096a02043f291cd0fce468c00f8e091b9233dc6938d850cc2149c44288a31c861a647418e8b0a1748ec74344b5a3d612d42678e5b09c6137472b8e3b27164ed2249cd111b8a37321f4c4b51c02382470986b523f10b5e007807105ae0ad21c1c4e711a90dc670484dd1bf90cce36090b705160c7c68b42d7801e01ac038806f00a2293403c82d70a960d541998e131bfa374c68b8e0919ca137418e433386660dc469787331a4d0dc60fe87e5229a276445788091d050d5627382d0866701e426082d109ca0c6e26d8e4285af003c52682d7063613942708e6c863701ac037807100a20c6c67b8d851a4e379c4b9885486370144038806f00d61d2c06dcd231b0633cc6f181fd0062022418880da83fb000494781fc85af38243a38e0485a314ac440426b8e1215dc2b1425397da374a119c4b909dd08c69d48ca6845f0be429780cc843b1a9c24284e504be186c10486110c12185c105804b045a00b46e1806d0d7235ac0ed85c10aca221c8cf91af24c212a429584f483fb33740ea8cda8327351c2d18dfc82b714bc8ff409da4062832045c209041619f433f802c80f3331c0c98e4704a6130403c87e722fe1f948e6809d1cbe056c2794079811603ec04e8e5f00b2064c72380791b96010416b82528117027472f80590326391c03c8dcb0082094c260808b1b12076c0418253013a064c2798e5f1c8e13043f387e522fe47340add2b513c20e0a045c253013a064c2798e5f00b2391c03c8dcb00821304045835501023a846f587e7059e01b48bf82a507d2003a045c253013a064c27981fd1a56019c0ad808a83fb04146d7415b813a397c02c825309820a946f586c70b65022e03c8253011639c4217841d040a0c040078577019902760c98e4700f2372c02082530982056c04e808303d636ba04ec15b04d6357403c8dcb011639c412984eb1cfe064c723869b0082096423e84c10866186c10481fd040a184430b82070fce45fc8d1849523a209bc43b859d0c42167c1bf8439043a33ec16880a50a16029c04e852306e21534695831b143608c440185ff045e36ba118c23104661e0a18dc253011615fc738415b8116056c738426b811639c412984eb1cfe064c72384c10636056e029937c80f3064c72382530982022c738826b0092331c6ae815b1cbe13ac73f81e5103601e4197c87f0fde000216bc4c1010101e61358cc70022011403c8cfb0326391c07d80fd065e34aa0adc26b198e01640248d5d008a33ec01782530982079416b815b00fd0b5e13582530956064c2798e47009235742d18cc703ca016401784c10fce45fc12082d71d2509ae0c98e4704a613040458e7104d639fc2758cc71cbe00dc02c82ad1c5a0a840f78083264637aa16bc7a3100e02a2135ccc70326391c346825d04a613041048205041600dc1358e5f090e00b4028806f063636246ae81db01061f9c8bf8495256a16742498e9284d71ae413586b900b2064c723803704a6130416b87e502b6020216bc0590326391c8e6882884d7094c0458e71040a082c67d826b1a5604bc2bb80c884d733ec0c98e4704a61304102820b263e03ec08380c705e2383a0c9c2530982022c738842f04121074102820b09da139c73f8e5f198e1ae40c98cfb0a5a0f6c02380cf01f604bc0998d2b1b5e383c18081eb236a00043f2914d239a454c2b28deb00da36220c9c08b1ce2094c663826b1aba07940c98dcb041608248da803109ce) (ReplayFast.packedGroup 6 0x11cc3288c7486371a6c9834313862628240af8a20862705940b08a0085af01cc008800f01ba087402182d7054e352a16bc011001e01140218d3f008e353c34d8d55005e01cc03c81ef00021f9c8bf91a31e06472428382cf25ca1ce46b0427d9c7e355400492fb1c4d087606e80730022003c0228043008e00bc6ed8d411b6a1a6c0fe8de302420c4c8ce41fd8022003c02282090c22185c10391b1056210343d383f9037e176206ec4db0022003c02180471a9e376c0f28011001e01140238dbf0086353c039802f085e10944af82a70a9a466c70f8d1d112a0e2c29983af079901ce03c807301ba13043f6837103fa13749de93bf0b6507f606e807300f213043f6831a81bb07f470484891bce0d1472d821d0fbe1b1c06e421d83fa12246f3805700e6382410e8e43006e01e413e82d7010237243f386a905fa0a048bf82b907360e746ac82411d0d0d160fe84891bce015c0398e09043a390c01b8079040a082c1a2801100d609f416b8d27010237243f387e505fa45fc8a680cf2556141c8d64345890e07f4039820904160d146e4825d008a00b21a2c073091207f46f38e0900ae08747218037068a02043f2914d216e3a0c2a587e722fe08147508f03059e141c8ef80cc891307f40398e09043a390c10384f1090e08b402180451ab2372434d83450662142c71480551b0a265c0e58488868b048408383451cd9142e0fe80731c12087472184f1090e08b40228dc90d36010c2858d5889e3087403c82050416081c72d86671b920bf402280cf0a5e13c48ec466780b2087472182d70086356433387df823a36aa333c69b00b2142e01b84b581020c4e3f3917f25f10b5e10e8e430d3600dc03c8205041609f40408ea10fce0b3c8bf933f019d09f607d812102b639b210ec079041208141058485008e14d43f680cf23fe0b3c17e80fb1b9200d410e8de704be08b40168e5b00a201a403680811a4e36143f387e5234647348e48dc511461a647418e8b1bea142a10ec03501f6015c04087e70fca468c8a691c9216e197474188ab1a4e04bc2ae84f483fb01cc03c8205041607f4243827d05ae00bc01b8035006608b41f4821d019e199c17e800485af09f40fe807305ae0c4c25a8487095608b402393a51c7d0c4e03981fd05ae121c189822d008e37f42d9c7331c950c4e03981fd04fa0b5c03c83130cce39d43998e04862737f46ed85b300ae37f468e810706260202333c6a7266d0c4e6fe93830ccd0b5e13e81fd00e601e4102820b06260b5c008805100d61f7c297854b02b6033c07d82cf05fa02047508db91272199a3efce050fbe378a16bc31304fa07f416b84b58a96378c02b84b50a9615743efcd23020e4dfc45742d7862609f40fe848700e60b5c6e98e0500ae1e6402282b48f3301e42978209040a082c0ad802d019e03ec12e82cf0f073a846dc42d78b664e0c16b80530cce041c04046678fca45348ab89d88b67034c16bc73305ad0c4e13e81fd0b660c4c702854d1a2e04146cd43138cce041c18946678aba152c7028663820e348a2ffcd47020e34222d9c07303fa121c116804304fa16cc6a38d550e66152c6b045b3a33a1f9c8bf881a896b152c702431386260b5c3998d16862712ac06982d70e66463a16bc61b0c22182430b897b1a6109f63a5827d00e6011c2b682071b3613dc1b3427d84fa07f4243807300f20824105822d05ae141c29a84b50b6617fc04087e70fca45fc8a68667238236fc6ed825d115e00b403583128bff0824105805100ae00b412e8db48b6707f4243822d04ca0ad225ac079040a082c07d8121018e198c8bb866685af07f4243822d00e601e4102820b019e0bf415a427d80e601e43a58298843b36fc6a786a905fa0a041cd82b883fb01cc03c820705ae16cc2ff802f006e00d401981fd043a15b413e85350f3109f6102820b019e0bf46df84f50fd9087603c820504160fa425a80cf05fa36fc69f86a7095216d410e8dcf04fa477445945ff80f2081410587830e961f7c07d80c902b6031c40182cf05fa21fc2ff80048fbf1d2c3c193850fbd200e28382d307d11f7e03c82050416395c297815b025e033c68f82cf05fa014c6e08081105a21da3ccc4f113491e0e03c86ef00221f7c3c1850701721e648bf82d30e960fa23efc0450022186c30886090c2e0b3c05b8799234621dc6e19385023a36523ccc7990fce220c040811d257e369a3ccc20b040e016402b80531bbe347c19e80f88f0701140218047040a081c06680fb0f061f9c040800100b2015c02a81cb1c76354c6e08ddf1afe1a3419889971c451e0e03c91a30f06353c6df868f04de1c341c886a51c9d1e0e8bf93851036354a2d9c079040a082c70080590b660a6404087e707ba45fc8d188bb0cc6199c067939f2485199e283852f0a6a38148e08dfc8cc701e416782fd10ee36e214cc20504160a622d9c05900f2081410580fb0b6600bc01b80c90a6a37f22d9c0fb00f2081410585b30192056c06385070a6a381416782fd1bfa47046dc887f0bff1f7c43b45b381f61ae410280451b7216cc0238dfd273e1ae494a42d780e601e416b80fb0bfe380470980590cce00bc33146678c3618440ad85608cc71ae403c8205008a36e43988e050a5e16ce06682cf0b6517fe07d8079040a04849da80590d721ccc73a852f02b603340178045059e)))) (q (q (ReplayFast.packedGroup 6 0xc6c01b80810fca45343a68be6863735ec6ed8e4b1c3e1b048f340df803e1b34243869d01bd0b6618e82930e7238fc5f3803726fd0a4e102820b1b9a392c01a8ea101020b3c3f380cf22fe476a129cdb51bb600d48db8f0281b70a4c00740ab81ba064c002800f149a02ac02880211cae08b4037806b01b5037e377872506361a12055c74d0325001606e8073041208140028031006602ac5268d6519ae0ab467481ef00021fac68780df05b2063206fc073015600140188a4d1aca0ab467481ef00021fac8cf84a6815701e403980dd000a00ec01a803703261a7405580091b7e048429a84a90b3a36540f58001247e1faa055c07900e60374002803b006e12ac102820b040e0bf406785351b4a13bc1b3403b806a00dc102820b043a24f46df852f01bd001602c80dd00e601e4102820b04a6001401d821d0a5e056c09780cf01f60b3c17e80810fca47342498ea11a3a3714725403b8076001612984ab032601e4039869d0c221bbc384870b0a0e14bc29a82cf05fa02fc002924906620cf40908de301560fa219ec0591d42253a198c20b040e0cf403480f8863b0484331400580b200146df812109210a666d28ea11b2909ae01091f084a7003c03c807309560a64129826b00ce01a402c8a4d01021f948e68059255e12bc2e08d6e84d71a74377861b0c2209aa129c059149a02043f291cd229a064c039831d04a647e432e86bf19fe149c1508492863b2934007806906390a6600784ab00e601e4149803b00f201cc255800f0526081c1b38059149a02043f2914d0326037410e829904a6016404087e5239a0a8424987e7234612ac1538dd10aaa34cc3d189dd1a09094e2558253270616b214cc059149a02043f2914d001e01a414c431da55e47e435f8dee853336cc85b8d968527007c010869d085e109437786c90d0a0c6c39282990aa20a4a18dc611084a3e3a14cc61b0c220cc4392419380f2064c18d41ada3a245dc8e44193863a381403c80dd032638040d6805900e61a742778299149a339401893250102384c3f486ef11261c242838574866303d42b1429980f203740c98e01035a0164102820b053214d406791ff059e0bf407d8db901021f9c8d192cf23910c7603c80dd032638040d6805900e60814105821d1bfa0c74297815b019e03ec16782fd0f050c7601b8e0100b229349448080863703740c98e01035a2ff210ec4ed11a906b626084c709964c2a0c9c0dd00f2064c27084db1c0a0e0c6fe4193832601ac68b848701ba08b40378d731ba6015c12d820703b606b45268ce5000200c4044831d0fce384c2a58139097a12e454a8a39120249a20d6c19300de35cc0ed8425090e0374116842f00d60cfc00f8dd300ae01cc36680790d3a184414c92c3010637f43f387e522fe453493e83331c2e384c37787250d0a1d5c3e54193890e03741168dd300ae01cc03c8209040a082c007802d01160a64961825d1bfa36e434d81ad0f32064c6b981db01061f9c8bf91a31e0647240fec5070b3d064e12e82b10c22182430b81fd03e616e40c9865313e507f61048609040e07041cf93771a8e064c0f28924835b1a7426b8e050a5e1c2206ec011001e011c06e8dfd09b60044007804301ba351c0228db9008e37f403981ad054e4bec6fc41ad81ba06b47008011001e011c6fe80451b721a6c0218d47005e01cc03c81fd1ba6381402b82d71c264c5c68b808501f612d20d6c011001e010c06e8d47008a36e40238dfd005e01e40398059063637e415380c31ba612ac70981ad11ae345a06ec011001e01140218047005e01cc06e821d06820d141b882a7066201641e6841d03c610ac041831b0fca4734249442b9c963474083930c883b00440078043005e35842ff9298879b38c468c86bf26a50c6e18d81e324c620c2198ce3b1aa6370468f8e230d36041c1984371840a00440078047008603741a08079068a0dc430d8611040e158429780cd059e0114017841d084a0f341b3811d0afa11dc54643cd9a7636549738da486e3186c308812f0ac10d16008800f008e4f021a0c07905ae01ca10ec21d01ba0044007807900e6030c008800f008e376c6ef84c7005e37bc0d686bf26a6344a16bc0110186003a10ec011001e011c06e93c100f201cc061821c84fb1b1c85f421d850600bc00881ad043a347c9668d2e843b015c08380810fca45348e690b71162398a0d6c42f084a0d04007820b040e4eb409780f881bb0044007807301ba0a0c0fe80570d9a01140218047005e005c00c80790d3a257c0d6821d1a7e355409080811d421f9c3f282cf22fe453478190b70a0e4b946b0421d808e257c02b92810fce1f948bf914d216e050c02280790d363734061c69d0dde1c24061870a835b257c02b80791a9e36fc71f81e502424a0443181ad0fca392c727914d0dde1a143ab8e530d8a22ac2ae8d1c81bb01cc008800f008a010c023842f083a184421286090856185c06e821d04fa13ac8d8919b112a0a9c3cb83a30bb216e40db834505ae36fc70f8cdf19d90d1610383670022003c0218d3a85af07948c0427d843a03740398011001e0114021804705ae0484153827c85af01cc008800f008a037410e8047005e0b5c15381e500021f9c3f5917f1a1e0d1470f93311b790d16008800f008e010c02286170c1216e42888dbf0b46107430884250c12) (ReplayFast.packedGroup 6 0xcf2117c133045d01060208f028b5b01942d6424189b64ad201fc03f0481167e22093148acf113c74d45638c6a42f22aac06311450e6622f90ba8447112411141938d52064a06ec39901b9036e35580da845b121c116453980e23e6a299c04d117d149e22f82e48a2318a49bd450b8c861952284c8810fda0bfa278c62302be110c10a44b58c824d22253c4fb0af2159a249c6251655094e31482528923076c81544898bba14e223bc423082e0d94180439f86ce11b41cf442f84721d6c094442b8c76065c11b441d8c9a0fa6073914887b7193c23687ca879b06c423283d4873f45241b3438388521064138830086e3112c86a9160868b18ac10b43418e3e1e343e3433d89f615e429e4333866611849898c68866f15c4093433388c231a4320846b182a11b45d98a8501aa0d9c22986030c3e18c43178b6718ca028c22182171026207c11c82350c760644633878f0bb10cc6320831d8f1e1f1a18dc06924250b6632082d78c5e15e432b42318462159a14cc04b247a4982149c637044909f638c868484a7028c10b4231a43a01ac2b0420f8f1a4a7a0fec46d234906b61d883208327011417e828082b713ec30e85290acd056629285310c39052601b868d11be1ae43469243006e22dc45a917f239a12542f1925081bf234c2fa40dd82921bd206dc04b2551033e31980c389f6486a055c39104dd026e15483a681170ed412140858a561c22039c0670391017e5b980a117e9000e03c861b085e082430884250416000c1078caf00e6327402f8cbf010a022c65d8487258632dc269809b19560cfc18880ab0186264c01680df0acd030e001808b1976021403c8073013632bc64e8cab0622017c0558487197e043c25c8425085e0cfc104820b005a04ec47c40ab8c36184416b85668137000c02f8cbf010a083c03c808b19764b0c65b84d3090e036a045c05f00e6026a042c00300be32fc0458cae80bf000c1078079040e017c9978cb7010a152c0618cbb02b6130c1184085907232ba02fc003195e330c9d580031986083c03c852f00e63274377854b1976017c26686b90962222445d88b325ea333a039c003041e01e40398011010a04bc0ad4085800601cc0358cbb00ce328c2e0806919561b1c30886170bae01443048cbf09924ba4452888b111233443a888bb112232cc3d28651199e22cc64386e9198501ce001820f040e02ac90e830b019e32fc0398cab010a32ec264804e80e7033c055833100e5033e0558003041e01e4102852f02b615341ed80cd005e010c0228cbb196e0b3c6508ca909864b9a039c003199601cc65740ab8006083c03c86110c12081c0978cbf194e194c0558cb709a60d9c27784f7090e033c06dc22d05420a9c0218ca919664bec65040cf890e081c10482050416036c016895912da0924067892e81b732bc16b93c2819f097418d40ab841208141058207090a011c8da802d04be25644b682b10492273c203892e80771a6c01d408b8e96330a039c739197d013e032827c807701040d6400f80ca235a002c0410d364722001c07900e603740028003278208749c0400381ba01cc03c861b085e18442128487045a000c007806b067e037c2b3848701ba08b403c8073000a087401d84db1bb500ee0398193000a121c06e822d00062934007806b00f21094217833f01be087401d804f055a10248f5866d0af62972027c4db1c96337c4314003890e037411680050982064c03c87ed009e000c02b80531cce1534689404f890e08b407d8121020e056c691806b0109000e00284c100f21fb4001854d12bd000e00284c100f21fb4001854b12bd000e212848701ba08b4217833f000a130403c87ed00e6064c34e820904164e0c001804f00de022c016895f11f215ec3844003800600dc6ed8d1d0fa2392a027c005098201e43f6848701ba08b40c984db1bb636947258be11af500160c980dd00f201cc2178209040a10941058207009e087401d8005090e08b4275854d067e0d9c2a59383132600b4028806f015614bc0ad80cf01f60b3c17e829881571094217833f270626444ca8a4d01021f9c3f2914d0fea1cdc30d86110c12185c67f8def1a6214246c6400580f201cc06e804f0076087400281931c7602ac0078a4d00a202043f2914d01b601a46ef90b70aa2398a06dc611000a182430d861700f201cc06e804f043a38ec0558cf1032600ec526800f00a202043f391a30cc2370c3f2914d01b6398c1998158815701e4102820b0a5e056c09780cf01f6347c17e805301563702027c193000a013c3a68e56815700d404087e722fe08141058ea103fa3c0a027c0ab03260374039807904121844304820b090e08b496182d9005a0974027808501f60cdc129831d1b49094e243822d04160824016825d04a600dc04087e5229a42dc2ae829284a7094c6ed433784ba184430480571b2e0c7632981eb125e0c6e1588407139d013e24380dd045a013c02b80531a25013e212848701ba08b4217833f03260c74105820905b200b404580ab00e601e4961804f1a3a376c18886e91325013e12e807300f24b0c24380dd045a064c01b80810fce1f948bf914d04a6013c2838f0323a224e419b404f80e6013c03c4253840a082c6da825303fa3a8216cc0ab00e601e4961848701ba08b40c9842f084a0144037806b063a0cfc06f82d9055a)) (q (ReplayFast.packedGroup 6 0x4da22f9c5f30f811f463e88c628bfb0b8c1f288470bfa21d428e4ce5869a2fca670c0cd1ec1335e4af82e299ab335466b8b6e99bf0a0c1eb4cdd8dce0ada66ac06919ae33521e2c287050a0f1266dc067037d335e0348cd7088a27cc6594cd7888a27cc61748bf8c961f3438c871f117d335660e8cd1995e2fca655c34d057e02846554caf81420afc1a88cae8b3f11042cf92470f05333e32690589997034c80e4cc787621712659cc0706a22e2c15f80a1195f1e64655c819108a230a0d6c821104a200442781ac879b2d3c5ee83cd0c56110c37f8ca9903a4cb2651c45917ad32865c580a1180d326e22a81ff0fa90b8640c884505c1225e89a812a80ef4874008920080d301a403b845d08d631f22fcc44304a501de2018069193611844e789d30842112c13885dd07461d8c03b8b0b0fea0d043b787750c961a1463a87190bc61f1c092c78f18f101de0aa80691936118460e846d17760354229842308960dfc07d807702fa05d46508c6918ea2dbc4098817103a188c221881f112e239c11c87c10bf21be42d48301060e136c1a580970249326e64d8c7c994305540ba8b6f193b110c8ad4c9b87fe4462469c5970f121dbc4694c5f876e4142034c069230e31f41ff883300d3100c0344c1f8ae21472600cf190f7a3c525fec5f500ce45225f6c44b02fe030410f4ad19d863d3408a8fa490c71804302856a82073b0c75781031e211b3e5f083c0852f3c1c7ce80fd1ed10a5625b86450ac108fe21482fe80d32b442258069253a0a542388c1d139e274c07d823f1776218c06a8d0d052d08fe2258471139e274c103829680d309c494e844b08e2307415d86cf232a01a4036823f177603541a88f8695a3100c5684be78e2a4d5a092c345226a049213ec64b068209f43e641f1888607c48ad4be190b6204a595c1b107b5264e32685f51326452258fcc7d07b61e444664ad186c6273c4e98c7d0c961f343e58719041e1dcc37387b4952b1ba463449f388c211d213fc27f06e11e2e26086e0852f0dcc2ee844b0fea1dbc40186850f160a5c1eb49dd8f220f6a4ecc7050d09265e0ca83c0830718d40c1416f82de265a463c0d502511dae463876a919b193c23688cc934b0344932871501a60c9a4cbc0f3229126563228538932706ac07949918ee609e41d4487d980a18ec43e497b8a021c6437b4975896e13ba4accd9f10011c5e1618717064d221606a83ba901310841d148038f760b2421a47f5889609fc3b983a48777080440f88490776171216fc6ff057e0b7a3cec0c50f391f8e59980d5169d1f0e236865f81a6499232ec1270fc6211a209c6f90f810f365ee8799169d0d264ac8bea81e703cc91c41b1831e083a078c5f30c5608e45994077986a31f4442807701e22fcc1a986ff03621fd460e41b186e6197463c82bf0cbe208442587df177603441e681b10e2a0a0c0fe80d306490a3e22c823880ef313c3e18723189e1f0c1478c4f0f8611ac0788bf30dfe0d4c3db877901a22eec22b807718f218ec0d082371042208c3ff865f10be1e6415e841316de0f0c102844d02ea0a0c21a834906ea01cc0fb47c381e22fcc37f8353183a0dac15f84550cbe208442587c310060f6c5dd480388aa035411a8321077a0ed486d47c381e22fcc1a986ff183a0afc32f884b10061c543e287c3064e034c06a91491775200e1a986ff183a0afc32f882101a21e3c5dd880918f1197e22087ff10861e64171878316de025c638844d02ea1e72078c803177603c43fa83730cba31e431d8467183a0d4406a845904722094427879107ae0a0c19487150f9103c68c389d312ea1c6407882710dd21ec415b87730cbd25d64018bbb189e307432580d508ae112c3e6842104e20e8c0aa817516de18ac22182151026207c4b9c235032207e24b6c32108260f0a49ec6df0e9d200e327905910061c8c068480388da193c068893d12d903c64e789d3041e1dcc40140eb81e203aa4b6c6e904e20ada3efc0d508b21f7a4afc845103125663cc8b64929f193c82c48cd919a01a4932493d8bd22334036824690fb2fac602887d172d24e658f81a115a124be214841b074903ae075802c920313d429584f291f317d48b181c491af2bfc62f81971761235631187c091a70ddc3b048bf930a262434248af8dfe300203bc78f00ed22ae28086f691470dd401648898ee61eb21ddc321077608d23cec637044d1e6e3ce879a910b100c61a487d834208da43dd133044a010c0654877a4f231e2431d091243a459242ac1151eb520e621a881505921a1241ac047095120c632587c6905b18dc112852f20c520a60c883c09037193c23687ce8307060c11347218e421a123cdc79b0d091e0e3818782901303543ef48038f6a1ebc372820e8feb1e4414747df8c7608e23e8c0d5032a08d22b1c44d0ac51e7e0d0863b046d1e663158b2a8f2b1ba43da478b8f161e543424783814a0b8a3abc2710575038602e80e0829313140a4475180ae4d7a37ac4cf13b9199e34d92fe878f13641e341a9898a06a2244c4fb0911198e345939481571a64055466180b220a232ec4670f3d194e2cc93648c3700cc9cc4617889a45ea2ffc43b2205002e018800a8bbb112c8b0454189ca1502101c0472519051610181448b6710fc28844a78c7e129a16bc63f05ad0d1622183448683192c1a0433d8c5e) (q (ReplayFast.packedGroup 6 0xa143ee858e901f46640614593917a2dbc45e8069186a030c45e895b0b25165615e84350b2a15a22c9c43b03fe11b41a58069183a313c22a836f0b260af4400884b1349164e1ed878708da1edc103864f086a164c1be46cf86de203c58585f50bfe0644367495b93ba030a32dc4470cb5255e1f183c0917b030c04c8885888e0d8c941487d88aa3b7a3eac45506de1f523cdc64b0d0a1e6c38f87ce8187030c63e4849887608548b98d1e901f0f34585437b86f60f5a340c68100560df237dc0230191164e0a685f48187030c84c8098866f0d4419b40c38df6026463e8b8b185e2f5c204836319461e04631880f06c60d1404b8a4d00d2312421d82531922085464b86330c56456c0aa8409088e30bc5eb84730846109c18286f90186208446e87c10ec613ec90d85bb0f5e164c3da40c38c661f7c0618c98901f01a4624835101aa204c40c8817103a207c42487fd10b2239c3ef82351932203c64880a3066d203e223836f0c5610ec2398425084e033c64b87691a3e1f041da87290649104e3e08d1707290e0646e843b0c56456c1c0838f08251e061fc844706c64b023bdc4b709e91d9e0b08b848ecb11940348b6f186a31c421d80a304a615c440c87fd1996049a1c0c1ff087a1ffc1a2915b012e0e0469147558f2e1eca38bc35118391bee63e847f013119a622f916688ff0d8c22f8447240903c623f80f08b5b103482e45938dc6164c3d0433581a20cd4826451182ba3f6a1e2c45d26350d2622d9304865b1b3434242e19a8a2002134d155189d099e021880f0f01066e98c895f0a2103c603291850b590266170832d0132461c5c5409996820d4c37f806916b610f4599820112b6255c5a787e3057e1164659919916ca0dbc442841510024d3c1f288db104e212c1348267013203c411a871706421f040cd83c4865b0cb45f98b2b05c20cb41a48bdd180e2fcc1a88461172e03540348be517d60dbc22b89871306110c31581ff17ce0d1c43e8c051042209441387ff11ba2004427834522b60b041618325013e055c14382850fba163c3b387650cd1163e3e086fb0cd21dec2c7875486930cb48cc8c06865b0b8445e8bd300d20d2461a918706590d268c384610f32204c40f8347069232bc615879f17412f4e6598c7d185e2cae1ae920a917b46646598c2f18fa0fc445e48298ec61ed21e6c3e3189d0cb66278d0d18390b861e68b6f00d2114441482e1081a2caa170c2e1065916562ca859306f90cb60348c3485c320a45fc806908a2081c07d8c7d08da03441ed8787065a2f4c5688bf319f60b846884bd38f6e20545688cd1183a313c5f9836f088603ec05087991eda205c5e988590e421b9c68f8c750ee21ed2196c32d06d52fe60348451165731f449ec2070f6e11b4327904d01a20d1c2fa8bfd038a053421a80938672024a414c9dd18f90f361e689dd081222f45c583cd10521e6440c884501422774617834d057e230a414c9dd180d0f362048245079a2fac5ee845500d22f945a0843b0c56117c1a88829180e23345f3893d0876304a49ec9851312206440e87e111ce24f43e086f90e762fe43738b2a97f30adc84b937503f524f63b187bd0f2a2fe42b9893d0f69326e3ff8c13a2b625660aa81fa905301a45f2836f16822b7c68c83e31026216c60383db068e1de48018c04879b091403483cd181232bc5ad43cd88820914204845f06920dbc23c834b079a2d3c5c582bf08aa1bfc068904d0e2a034c193884b10862374400895905be17dc1c687c0879b0dbc05087991936204c40c83cd185e216c422864f07b6230c17085f50ef21044414434998262d946558348878b1d941e248bd86ba11e2170c38d05c10ca63b688bc83e305740f84325865210441924d23860a0af44004d1f82ca3fba3b8c7710eda1c8268cc62b1a3134763b887b4842b10ec3128165042934662ff879915bd345e13286f906011e7e22b879e865b11a419680d107b60cd43af81fd03560df2170c0a10f321ef41704d13834218ec1e091f7046d344637f8ca89a1b0dbc64dc2bf0882326c3cc4d098ee21a12654c62b088632a41a24d05804a005c0644cff891612142db4cfb97e602845b74cf397762c2c0ca8c4e8137026c1d547218e361c82378c6f10ad53396008818699ab0e9c02483a497a7009c00c80c680d3100c5e9918700d12f4e63e8069088a45e2196c2070f6e0cb40684b1f8bca31e2568c35317e520b60cc819517a51d6e3ad82348dcb1bfc67b44f989f214fa1d8c6a50e150b36280921a84631aa4385417f808601141d441758c6646ca034c40300d1024e04982cc8207040c56880fd02123dba0b7c467269501a6679806902ea339466a80fb04620344236864f06d62fcc4e789d3076245bc35286a9075205fc0b743b18dfe110460e82bf1c1a436458f90cd13ba313c22a83b1269e0994158423182ea01a45f986ff01f60dac6798ce519aa113432590670cda18dc27d882d044a15b42b98747046231a483286e522dd33de22082e3248e1f02679c17518f933966728c1c99e3167c648417599aa11344f981748fa3189c979417599aa11349168bd702ea01a466a844d180e30bc23a922d1946116c3e880d5057e0d3410081cb01f611046318195035a3e248058067243a464c10f4175964633540ba81fa99db209c20a4ce9812e45f243ac6170842) (ReplayFast.packedGroup 6 0x1e6e66e827c8f1303ac44282228ecb008c00e80f88ebf09ac01380f88d03205421a83070d021c1c4ec46cf989e070c585882d2015114620682b8852f0cd41b54239829a101a0d5d199044503ae14b823904461edc04c87dd040e0f6c068864f08da413482c85f50356024c22880eb0d9e2fca075c0990fba11b432785f503564164068904d0bd20cd43af89d3139e03aa3afc40104ee0ac2367c6ff0882088c3ee80d1209a034c38a8ad116de028462786cf183911462289216880f1d7c1be42978472088c230809926d20a5c5f2879b16b60d4c37f844101a2193c82680a10e2a41640698407186611e41ae8c090d9f0afc22a937088730cd48a043d986de10ec0ff82bf07110a5e1118099052e203c1ed8239080e11e41ae864f20b2413418d846107b61e1c4c289890d9e22fa14bc09904721d94203847906ba1e2415f88270446118423a8419069610f41a384390fc62e1c599863b08b20a5c3e6836f03420e04410823a852f11643c8829707b2064411d4439880e11e41ae8789057e209c37f834b044618ac0508be719ee10e43b187cd0f221eba3b2c23901321bfc203847906ba0d2c111846107b60344327904d0ef21c5482c85f501a60644425904d06361b443c3876490971bfc21e8b4f16ca0afc22a836f08720c9c2fb884b109a210c46e885f05be1f041c683c08ecb07fc38a871910ea10e44cd89990ec910e622a843890eb26d44d987658d0a1b3e4c9865f8dce09ec15b463988ae344a11cc23908f6026211cc2392412026211cc0990d9e088c230864f0bea064482680d30ece1d9411c865f066a482a11cc3530882034438a83db0ef20afc4ee863906de11541bc832703fe213455f885f12ad088e63e8223224208e2111c877180e0d4c37f82390446325c3118875115e0afc9b78c2e90eb102c43a48af99e233a467b48758446325c3b1876910ea312211cc239164609345eb826910ef08e45c5824b049e2f5c591845f231608e45c5824f1646092c5eb8ca1048a301c37f862b088630bc98c8847227208640aa840b03f5189621d862490a309141b546258c4a3dea21cc2bf06de10e41bc80ff07c9209e0ff82011665203e5a0824b172d1f765b7824b17751f365b2824b17611e6e5d5824b16b51e265d0824b169d1d9e1fd935c8ecb2bcc1278b5a8d9f2b7c1278b408cbf2d3c1278ae68c732d941278afe8bfb113c3ce45f38146225c129459581aa10ba2c9c15d0ecd07063cb81c08a7715cc63f4047808e4862288d0fd05e9127e3c485970ba9104e78984cd1e1d0fde31a921a861b0c341df43c58dae47521c2c82310be0bea1c0c2bf08722002190c44924290bee1b783e3132d0bd621e87c085df1aa415d428787c60e4a11cc099050e31f42049119013211241e28c0706a62f5c0348c2f1892110415f8ca301aa0bbc0618239267633c4648873518c61efc052836f0bf90bbe04c8449078a30bc6518c07057e11040348c4906a62f5c10086ff2676318c1b78ce907c908e637f82bf088208041bc83271096214442188dd104e0b7c11c83850be50a5e41088251002213c1b68cdf06410a1e63e82698892117c092c40908e9030e37e88ae813302648c380c2813322f45b788bd00d2026461a409f8aa21f3204cc8bd0132049420b80c3101e2eec60e83510c96027c3e54099917a01a461a8287024a030c04c88bd0c9e105c3e585f507a6413406989dd04d2105c32787cd0e2a1f2c0ff8437183a0bd4627835118e20dbc22a829706f109a660e835104d10a5e21b825310321ff405189cf13a630741a8833701a60c5c3c382ef052d0bd646684170c9e1f2c4e789d3082e1e1c17782f50e0e09f217ac787139e274c181827504f90bbe206841705f60acc373827c850f22f40348c35024a026417b82ef05ea0d2c20b88bd018630741c087650c560a1c627845507ed0e06092809905ee0bd420b80c3117a30744ad862b189e11541c083f78c9e1f2c3bc86ce8703273c4e9864f0f961e1c82687cd0aa209f44c9849f0a750a1e63880a30dfa32a47b3840d071a3dc2092c8bd024a2dba142c72f20c909a6327846d17fa17d41a381c5028e14445854125917a01a461a843b024a164c45e8125018601a461a846d087631c412988190ffa028c60e865f066d049603488bd186a307414280c3013216545dd80d507ee18ac134863900d230d422c8c4f06de104c63a838110421f7c092828687031ffc1c046398b5a30721fbc62b183a2eec22c8069186a227c63c87df10421ffc2ff838116160fdc31c4595917a0a1406180990f8601a461a89dd189e0dbc60e84550826165463a45ad86a216b2209c62b087607fc3b4821502ca204c40b881d0b8a216447382bd082516564ee863301a21c5460e8c4f08aa01a461a836f0c9e11b4103843b03fe1edc1a8859506f118e61a8905c8b2730745dd8c7101aa028c1299135066d163e012801f01f10b0e233864b0f361c643e74285917a2dbc45e8069186a203c45e8593050a3072143c0d5046a08e43ef81910c7221da142cbbb01aa313c22b862b088609a4206828519362082142c40d01aa25ca134cbbb189e115c6798b0b046a4ae42ff409f81aa313c22b836f13a22734315844303fe1de43c78c790fbe068441088251046209c3ff88dd1002213c42f834522b60b04161896d04d2027c0ab838f050e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa5e0ff845506de06641e0885d0702460c52a41ab881206aa148c64d08be0fa20d5c1ab08f1088e40f885b0b8a08d418b83be83630a441cb41ab86d2001c55440998d4a19ec384403b8d3a1a943d64007800e0d2c04c8223230e00ec38b414d829a235a0c0c45707090546230876681d7163c3af8684800f088c8c3800681831ab43bb40b38d520a02003c2230182192c3e3816f068203ac04c8007007602cc903840d0672313c0a88fa31f5a0edc1dc8f9d03023dfa0a8c40d0bd215440a886e906ce15cc87b90c9076e435a060c0eb0446026400380b30f1a1e3c3c387910076481c20689d3183a0ce46278c7908aa06ac4e78bbb034218ec7bf823b104a213c06086e90dce1994342864b0e3214042b540c19f4e0304397924117e506ae3c787910076481c20680fb00e607e20c0c06d232902ce1118099000e00ec075833901663e1a0bbc6e30f6502ce11180eb000e026401d8339016606ac6278177183a192c3e385e920d6317c2d6417781f641ac7c3864b05da1f1c80485e9077a4142059c0eb04460264003803b067203ec3c8878f189e02cc2068f8720ba0c6c0399051076a4022060c9291f4e0aec397873b04ea3eac7d486ef041d02ce0e1814d201100ee2249282800f088c8c381ab056603ac0038339016603ac903840d01f60dac04c913d0446274c62781770dd20a9437186e706ce162c2b9803b0b1e030432587c70aba1c6424f868480773efc01d8fae818331e462780eb044603ec039864b0f8e1c640604177816603ac9038151881a1eca060c709177631c40d086fd207502ce075833904461e3c075920701f60dac04c8181227a02cc20680fb0dd201d41b3858b03f215cc0398ec909b63ed2059c0fb06d602644e982230f1e03ac9038181227a05441b3858b0ae602cc0608fb90e7631d46388fbb091e1bbc38486a71f6903062278205081a06c2059c0b301810546206879503f607e40b480db039201bc27940c181f60d9c2c585731f7a1cbc7dc40b3881a0c6c0bb82b6800f0acc07583390446026415980fb06d603ac32580070f8e274c3e584230e3205440c0913d081a01a42278c1d05d21ba415586e70e120b7c18387f9018202cc40f82970ca61ebc0fc8777036a48ca174c151081a1ecc003c0eb05660ce4111878f056603ec1b5809902a21034034844f035603ac10287b7000e274c6278c1d052e1c543e281b108aa20947c4884f064a0c9c1da82bd1efa08e421a42df8e120c1c04b8127066e14ea14bcc1d18f21f7c5dd41b18f6e1f1440a87870bd21e6c0bbc25d04ea0bcc0d840738eca01ca01dc3b71f3d001e111878f03560acc0758c4f18f2001c0d08bba800f0acc0d58c4f183a088c3c78c7902a201a407d836b059e03ac04c829702aa05dc5dd8c3518ea1f7c1b7843d0c461da42c6882110ae001c46e85e1072a16a43e8803a852f026415980fb06d6113c3ce82230f1e1de40a8840d00d206ac0758c4f183a31e422a8bbb186a31c410087df06de10f437e862710422094411863910022374427885f0f8225b4414838d071e0c641558ff082a30acc0d580eb0132088c174829705460aa415780fb06d601a41678b0b0672054416f855d05da33cc80290111dba4064803900d0d6e1a3c03d922485bf3e5c7c28f831f223afc36280350d1e01ec18a4151989e0f843db87c50f0e1e3c1d687a5029a054480b82f90f7a404a14bc0eb05be03ec0348297189e41e419c8f890bd20bb482983bd20150ce660e80d517750bb63b28cda85d3088c32582e90f8e0abc07582230f1e0eb4627814d202a1cbc80842e9844620c416fc0eb00d2088c3c782970d9d0ace04c8223029f11242308124829b20b449c40eb844611b432785f5209a0264075832101a20f6c10287b7029e1c5c568871b0672113c89e8815086a08e40a68bed070603cc135c66f0e1106462018990829f053c075822305d2034482685e908a21b9c111809907b61e1c075832113a611b44e7827c829f088c23683470f6e026432780d101d60c844e9904d05d217a42fa8bfd07b61b4410281c5005205340a781470322113c4018435043e083c17686e705661e94135419184460ba48c3809901d60c84111893d089a0a5c21b846d0c9e17d41a38bfd038a051c0c883db0ef20b7c62742e993ba088a135c9d304d62c2c63c849b0f121a9c31a85b885c30afc1bc42df983a11545f98c350dfe0afc1b783c110ba210c46e838105c20b7c2fb839105e90a5e1e58b0a81d703ac111846d0c9e026410287b701f60f3c14b904d0bea113c174881513a603cc0b9c0c102e6087a1e7c22308da193c04c87b7079e2ff42fa82e9080f11b44ee834703890ba62278205029a051c174821e862b0c543704151889e1b4438a8779040a2c2c6278c790332307422a8c3506de0f04430884f064e0af421a8681060e101c3c486ef0e12054431a937889372c2c63c89d304d61ac42f185e518ea126c63447898bc631d21e7c0eb044603ec14b4239879e08e21e6c73b1e7d09ae3c3820f04d600a40e243cb879a30d2075c2230132112491683ff01270f6c224922d08da193c2fa83cb17fa413406882050f6e08e421a809305d2087c1a39082813302643c489cf13a61f7423d82230fc603aa08bd1c71d6e045c78847e388da264c13987cd87b61e1c206864f20b2034482685e908da) (ReplayFast.packedGroup 6 0xa06362825b26da0a0474486870d521d4c74092cb0dda152c7424999808a33e407e854d1a5126461558de9254e20f41ee81d90ef2215c4c4853306fe21a24c4c2ab1bd2015c1788cf9006201f407e81151a5239bc2a685510db915564c280610aaa202c4c487271bd92626405856500ae4a9c41e83dd0e4e362c0ec886906fe26240d18e489313202c29982f119fa00c403e81111b6124e66f28ddd1bc20d546f6455580c226142b286b7101624e46f68d711be21a2439e805503b2264437088b5117647341ee8555034626224c8c4dd09a226264488de09273202c35b8057010e453445a89391b1e362c945873d09ba13444488d8090171eec405493980ae021c8a688b5107a0f7435b81d910d20dfc272829b0106002c9458687005e0a0417982f119f922463698857127115961558cc5195a32942b2883b199a1b4c65e84cd114920ee3dd87271992202e17982308acb49c48a688b50f761ee412e88571972202c70d84d5197a330424386850d523324393808b8a963332030c985055601840458cc5195a329466986bb24da1b5c8a68857116a45a465c408b890e1eec30c84330c1e181c12e808b1bd235c46fb805503b21b5c1e288570d5a37746f9883b0345022e02b808b0d661b5c7468d9324da076441e914d07ba22d42728990834713749a6408b80ae121c3dd87b904ba215c34286870d5a068c44886bb00ae022c3708d7d1b22159445b48918346361c7228e8903b200dc041883b8fce15968bf82408347139426d8e4480c32614155842d084e0f542b288571306018444881a3198a32b496a8cb88347224441d81a291231ee43db8d871b2636046be884b0f4216f425992871c3520ee1da81d9107622449368e5c90771ee43db883b107a49541ee9273010616f401b87a11ca9068e6f48d711bc237740ec868d03451596030898505561acc4c48de9195a35c46f084d1133215943f2499983b21344005808319c600cc1788d4326ea37cc91788b50acb47342b249898d6601844c282ab13121b447468cd31b2639ac268926d03b220f48a683dd116a26460058083245e341c0198ea505e24dd46b3498980c226141558989076a26424cbd1cd257d262635992ed1076343c15589891323361c3978d8e931326444c48ccc93231cbc662898983b20f9a4c2c2b90dc6097415c86a30f761ee442b89850d09261e6ec8d791c4a229471c4985890e260c37487b713c9260e4c18cb9099e38f24c1c4c309b632f24b9c73f1c91257e585895b977609245b7493d8e5e385249cc54b1c8123a63998e768f271e4c2ea48d78e963962467c7491bfd22fe3968e80917b1b5c2e987a0915f1b4c451c7331be121de3a58e7c90eb1cc470348618e62380c3698e1490bb1eec3dc825d10ae1a1472286ad007e3a2242bc7bb0f72097424286af0d09215639f8dec909b1cfc9178e9490971ae435d8de090871d2c6f248398e9639da41ace5d1c8a131c662482d8d1a1a2c72848298d561a7a413c18726d20632407c6c90daa0ad23f1c4610f951f76321845f0be91f6e01b869309291f3e01890b88f9b00d404047c580aa020a3cec7bd21e11e6e87f84db1e3d1e5623685f48f1318bc438476d9e1a130c78747659e3a130c78f475f9e16130c78447179dfe130c78046f7888a126c23946cf803a3392358c445093611d2305c62d0b6e182c32a469f8c5a451a340d3790e121eec467467b993a4ae411b464d8bfe4ae421546398afa46f22fbc363088e4b1a2f6c71f0c9615822d6c5ad09ba134486e423b88ae08ea1c2c62d0a1502ae01e80aa84ff1a7c13f428f8c8a0e1210bc43f042d054e0b58152821f035414741018206041c080810f1d6d175e32285d68237048408d8ea68bd301bc25f45b98db61a1219cc53506710b2e16586f68b5b438426390ec8b533c4c78684c51e1d162e26684ac8a7719ac25f449b8842105c1d2445180460054065444d8296061a21bc25d086d060e2268182886f098418043258cca1ec20bfc17f2431054e2cc81528643220425087d70d560ea2091c6a125b904665b88c7301462a3a08bc321022e471c08c81231d5d0c86192832081bf1b641e980de871f09741c7437581462c9205cc0b90059054e1ba815287d319ac47443cf910216e41d085b68027004c00880f88783112c41c4397882e1f3a1c7c25f05610e162f6856087071a9c25043398d4e20d2193c0a501422cb2192c3251ebe044c77a4325823604847554321a0c62154776431781462cda18ac44d040a2054451843485db09c43ed4293817a0a4a174c6350acd0b7e10a82b3a5721e7a14bc01d00220632111c4590402088a11dc63b034208ea0d5c76d1a11039e073904c8337029c380819a82f71164215414f82f607ea049c8110356192c2309187000e29d4532816f15020dbc22a8093148208040a783e3142e4c74516865b14aa0afc1a7822b887618ac37f85c5269e236c1c682f4829f05bc5408a7508c21f2c7c68715029e29043bc8a2d0cb629541a782bf0876080422a836f0c561bfc2e2886b06f24d3c40988db10be0bd41e083910456456a049c64b02de2a0453a82b3052e024c19042b3920e24143258f8d0e3211843e583e3142e0acc107429794ea28b4325816f150210248c38a65120e241432584610f961de47c68719068e083c5528297142e0ace3e6827b1325)) (q (ReplayFast.packedGroup 6 0x18414080870516076415c8de9001e0f5c74681e3009a0a2412b81431ab50a2674692a7107a0f7402b82f119f200c40f7832d00f9078e0078e8d076e186430387b71c8a078c17982f11d0214fc67c851518b9078e01b8e8d254e20f41ee805704ae356c0f184db0105095e9ba87b08287078c45688691d120dfc9b6400f8c1e0a2412e86070f76186421981431c8a12141e28e5d099e050c72288570da23a14307828904ba181c3dd8619086612141e28e5d00ae003c6ad803304ad003e0078d2900ce215c3598147236a023c67c8dad006204448fc41438512123401b83e9075e1d443f3917f0aaa3a04349830b02864dd46ad45558f760bcc38893750a0e49dc6ad43af875e202c74043e98982199441a43af8f7a3a22185c03700ae0bc467c851523a221fc3f7808303d236b2144c0570f721edc33586a90d5a09ec35782791d023a2472280370512397441a86c707d24bb41d787a10b7a07bc34b42899c8a3a2402b87bb0f721edc33285d309821e841d783e925da0a24360830b0e4a3a121f4c037106e20f48bf83dd007e1f6c0418d5b0b3a0f460e5921e865b04446d6429b9cba133c04041d98dc60974351817f05561eec3dc885703b10a2e043825d198a0aac35186e310ae05fc3dd87b903b31a144c1841f084e1ba450e417f8f761ee4243832c810f0a0403086df057205fc0ec8cad1972488c65e808700ba327c41d855d199904b60969218810f488c65e86bb0f721edc56288b5229a021c9768cd3075e22f20ecc17f0dbe0ae40ec80590352134435c829b0487134402c855a83b305fc36f82b90502018412e81d91bba38f402b8243254e453445a83d109c639042a58e4d0e4e0a2a1e8c6bb05374a2c145c80b1c91090e71e87b90f6e395414d85d30dae199434387a109820ebc12141d98dbe0ae434684dd03b245fc45b86e1015a1ad4425880b1be237b42a5873d1bc9076614081d909ba1a3414583dd117602b41e8428b806e0a040ec828b07a309046f941d989ba1a3401b87bb0f721ab41e886b70dc222dc45a88bb22fe45341ee929b23a24a9c2ce85070eee09dc13883a10e22350c6f681e303b2020c0008ce300a603ec90c8d1487a31ab426e868d0f7618643dc84330c1e181c12e83e9090e1a141e286b30dc222dc45d917f07ba4a6c1e8859d07421dda1f4c4dd0d1a00dc6f080ad11760f7414543d19bee359c02b81e303450a6e3dd86190866183c3038e551c7a121c1e2417f85021b7c15c829b0aaa0f440bf83e90d121a2c4058e9487d300c40f788de87a315942da83d082ff1b7c15c817f10ae1a243458d031d2a0bc429a83e882ff0a0436f82b9053615542b2817f09a2489a0bfc4d110ae07bc448803119c60bc429993751be622cc45a88bb239a0f744f080011bee03ec3688df11b8a1cc468a8de50a5a05fa448c1ef130a237c179868b26ea37ca2b2c5651a8600cc40589848acb07bc268805910ae15948d084d10066355c9518d670da21cc46b1456583de134442b804d112200cc2b2813305e214b495192191ace342c368800f1ac50f46268805909561abc02686df0f7212a496b877709ea0dfc1d0852d0aca07bc1e88082930b37b40f7868911bd24e6910922e9123134493d4565806200cc66c455585361b7c15c8281195a215c26692a319a61b442aa429b90ae1b7c15c829b197a1b4c2aac83b19990a6e36f82b90502215c40585551bc2398402b86890e4e3994368829b1cd5155642b86af090a1eec30c84330c1e181c12e83c50da6155475187270151155642b86d30aaa3a446f8868900ae0a6e272829a8aab1abc24687270e6224e473992a7266e20f467e83dd00620a2e272875085030a0471088570516389436686d305721554715428b8502388442b828b0dc638aa145c2811c42215c65a8dd900ae1b7c26882b90d66202c717855b25150a066ec82811c4a0a2c7158cb500ae06a2145ccb5050238942638dd9055637ec14586c90ac90a2e6fd8dd9051615969668e3285171eec3db87250616013a140c7bb0f72097424382811c561a8c19642819bb209740308cb500ae0a0471c84870dbe0ae414586d30aab38cc393880b1c5d0a2e34686c5196a11f402b825b0f761ee43db825d0d0a1aa43568e2f1c6a42243a988b7116a4b2c8a686ed051638cc18587248503121c3dd86190f7210cc30786070f6e19942e986d7078a13043d086870dce0ebc1218e2a80c326141558061196a37647158d7900ae1aec1408e390aaa1594710925f11760f740ed81a28acb32d41558e2b0aaa015c3dd86190866183c303825d090a1abc1e28e250ab6183c12e84850c0e1eec30c84330d5e0f147128cb5055638ac2aa86bb116638d42b282f3251638ba2b2c60f04ba121430387bb0c3210cc35783c51c4a4dd46a6803315a9155626e84d11c42389436b88568503018465a8dd900ae35e44c282ab1c5649c441e914d07ba22d414084e50cc638d49ba8d4d006644b2140c9850556018471582f305021cf47174281930a0aac0308e2b1bb235e4938883722fe32d417982f11c5e33ac0ec855509a20a0471245558ef2261c140c8910e4e38ca0ecc0310d124e42030c98505561eec3dc825d00c21de42b285551bd2361c02b92a703b220dc41e83dd1322391423e8037010601f441a84d7090e39bc434837f13320a0413a89890d09) (ReplayFast.packedGroup 6 0x384474a884d024222dc45d917f07ba02b401f8499000216746af83d11b150206030800b001e0a7412e806500cf1d2c70140658f761ee424385b880c3002c00782a10f761ee412e8e5d1d02121c36d86a90d09013600782a1053a0134005800f053a1eec30c84330c1e181c12e80610e961adc7018e1d1c22121c35483c480c3002c007829d05421ee47058e5d1d021ce424386a901ae3a12026c7450e7a382a006c00b001e0a7415087bb0f7209746628cb1197a121c36d86850d521cfc664400b8016003c1508cc5053a32c40268061116a473435c87bb0e7e332435487090116141c65c800d257d01869218e1b0d0e022c65c404d801e0a8400584cd1989002e267800f053a0a840058e0b053e38ac02c84ab00c2215c36c8e8d00ca222c3f7804d006233e40f788070002167409093430a5a39ba032c06110ae1acc969406189560164005800f0542391401b804d0fca47343f3917f053a0a7c3dd87b9083e109c12e84f3048227847448e8d0d5a1b6450e8684809b003c14e82a11c16021c14d400b801e0a743dd87b90d72134400584850d5e47a412187bb2516013403087331cee021474840618f7638440428e06809b1d2c3988e148017134402c800f053e0a74026800b1bf6388471a806104ee09c470d8037116e22ec8bf83dd05a6020428380fb0226041c67592191a35002e02c81a90015018635687b90eee167470d91710159002e0f7804d1ca2003c14e8dff09a21ae402c84b111161fbc041800b0e7e00cc6778e491aa20e840c9404d89a21ae402c8938801f003c1548061009a375465680651bba019c0a48de080cf121c3dd86190866183c303825d00ce37dc1e286a910a9019e26e868d006e1ee435b9395051a22dc6a1917f073602b493e859d018237ca032c04d001e0aa46ea806100ca3784457885680cb013400782a91baa0184421804d00c232b4268805900ca00c40198ce31a8614b406d8df30ab622ca032c04d001e0aa46ea8cad00ca04746cc4065809a003c03082a91baa32b442b86f51bee1b44451404d80c201340ea8cbd099a01340308067116a075465e8065132d0756026800f055232c40308067116a45348a98c9f0aba0134666800f055232c4399806081171eec3a5873f198202146644067809a019c65c86af001e0aa465880610d761eec045928b19921d2c384852b1981022e02680671972003c1548cb100c21304045414389be3302045c74b0e7e33041688cc880cf003c154804d1962018435d868d1c361b8465e84d50e66022c660404d80c2013403384d100ae16c2033c04d229a22d441e83dd106e45fc030800f0552019c0a181d510ad050e0a1806780ce078c416825083c71ee41ce86ad0eee167446780ad8d1a137494d40678ada019c0f180ac80cf019c0f1c74903c5019e35d828100ce095c2738e0285031e2c168425780ce139c39f8e6080cf1abc218841f0c0e185496b93270b760c1403341d583aa1d2c43041d59c0e396436988e88287050c27184dd1c81050e0a18dff0e9639020a1c057006e0b4c04085711c0e39643998107028639da026c06109ca01320a1c55d1a4902b6344868b1d2a39ec1aa8e68809b018400782a9009a1d2435d80571bfe00dc34680ad1c321b8434688b7117645fc1ee929b007e068c2ce8d49039601241cd818b028e35d40ea8d9c815b1a343dc839d0d5a1ddc2ce849522e202b2026c061001e0aa442b804d02861b4c49e41438286015c7018aeb1c324b640f1c6af0f720e743bb85b50a8235220a1c85700ae22d48e681431c2a1b4c95f8e02828721d445d83dd116a050c0f18ce7022236720f1c6af266e499c7014143800207ac6ce404d80ae018485b804d10720134030885700ae003c368814325b21f3c43b81e30e7e198c12b828103261d2c67a42818e9639ca12bc6af0f760e741388e951a0614d438841e380c2015c026855b0287215c36988d6809b015c85b806122a6215c02688b511760f743e781430da6078c2a88d2083c7018402b855b0099050e3578d01266e499c732404d80ae42dc42b86af090a018400782ad0f761864219860f0c0e097402686d1078a399445987a51d3d013639f8057216e454c42b86af0f76050c369804d010a02a20a1c8570dba0d54748404d8cc6215c02680570dba19dc2a8859d1a6a16d46858d2103ca201a033c39b0a65018600782ad1bd23314154840300ce361c0a181d91c8a14cc03084cf1cb9076626d8cc48287100c1568cc500ae0aa470587bb0f72097404381431c8a00dc04087e70fca45fc8a690b71d0a2b5472e84870da61a1434386a923a23a04286854b1cdd050e70588570a66018472e88a502863a32033c00f080610341568de9198a0aa470580671c8a00dc0ec84db03c6021c2af41e3890e331402b87bb0f7209743f387e522fe453485b8e850da61a1442e868704f6356c94d814725dd07666628e451bd2382c72e8835006e021c95740679c16215c299806702871b4439b8e84810f04746d640679bd2018472e8e0b1d1a019c67c803102261bd2033c0611cba1abc026848500ae097403393270a5a13049a1859d100e07ac6d640679c1639bc09084cb218234a4033808f005a051c6ad8033255d018642b8e0b0da63a140308cf905fa22fa030c8570da63a147058431083e025c18283550e7239ba007c427085a))) (q (q (ReplayFast.packedGroup 6 0x196430184b48a6b11741ae91428487117412144d5889218c43ec84d52265090e20482428a2b18fc2ed85d90a96180c32844d58fba10cc1cc44c5a09a154406844b58a96175224cc6410fc5122e32387c6890f162432c44858e3e1c641e2447b800e2412239c64b201d0cbe34984d7065e4742219c08f00860062216c791096901f6029803100f9109e12585f8880f18f443343ed8c5e161c32b416da1663d2a00cc01902d90f0600c83c0829f00640a7431580320c520d5c01903550b0e00c82c287d7006439043e980321dc213ec01904f90f9e00c899281e70064079420f8032083a0ddc019037505c600c817087a3006496443c580321a12016c0190059095e2228256863b191c18e43af821247e21d0c3ef232d0e7601f87e487370e6c77984c31de10e6e26d84cf20f50d565818a85049e2d9a196c0350f890c962958a6a86171bfc37e8be2860b016426788d080af015c3e6414389ca050a17cd19307da1c3a179c5910b6d0bc629e8299237d0b9622180a7266902e6214841b074502c600c80b1017107360e6900b1dde073c7ee41cd94163b4c0e68ee285bb005492d42d38c821f1a168c44706c619a2150c3eb232d090e1ae8242853b43cc86f84c521d5084e0aa80970425066e21f819a8487112423840198032090a14dc19501aa3df2145c46126390a262038794850311b41a3427b903e1e7a13cc4590c9909ae22c859484af202423942518ed23fa2121c007120e20444e9414986d2449207cc637017a089a015c46d05c9009e22d83d48043117c9ad4019804200ac00c913b03d2240c013836701f218c4316894b049e24844de840b08be209c0fd40f9804207a498989e4804f00840f482d713b618fc04381e90042252c89d89030032009c28380a3019203e40a441e98afa19620f1c6110ca903fe07f81051d75044676581111ea1076628f81d58aa219620d4c7770f69052637e8f60823b108c17f40cb8c86021e31886548043021c2428487099e04743cd81ef0042032a08ec485090e021c09080210f4e103449885e50239048626784e509b6441a083c4c3099a3ca2056c64b0fc5021e24380ad010e130c26c8f330f46008408e85e5019724c40658ee513a502b63378487010e130c79c867d020e02b438487bd1e69041e04385a1004227d2043c021090a021c0838f0d06d2032a08ec9fb090e122c41741078696482c04340cb800e241a043c9d30043021c2c080cb0042130c2678485010e23fc08e8f2d0e52041c795411d890a3bc42a88ec501fe3acc2bc8019004e44ac31880c88197008426184cf090a13347948487010e00640138811081211e415583630e2e04740908f2b0af244ac06586311d660b7449d80a312f9047633e866f0e16121408e8f2a81e313647994021810e121c07880211e1e041c3a18f34820f15e407cc67d04d500862438087090a3c9426c8f33054a0aac3af87170b02121c77982af1e3e07b433e866f020e3cd40108ec70e16121c17c83631d6a03fc47f4021890e0084013855102420bdc17c836306ae1f6475a88ff01f2251c2bc80d1014627ba090c67d0cde15e43864107890a121c7928019004e1ef479c87a31e760edc1f38865234609b40028eb5059e15e406540f1810e121424384db20f607ac242848720f603c40839109024223fc08287291f6615448854121890a121c884907b0032102423c8363023a04140888fb31ee615e490c411d8dfe23da083c0f1090a121c83d867d0cde041c47688ff22421c2a083c487003212140138111023a3dcc86e852f05f2032a078c485090e19f433785871022270c0788709221103c624384850e021d0c4bc836521b9021e0438487090a03c479284c91e4d03c626984c31e61021e26d8086818303042fc40d786ca09c418140c181461462056c63319fd022e0aa8c9c810f121c24284e1099e441203ec0fd00f902168a691cd24564bb2040c059006a39e2033c5ad0b510196032900d0b86422a032c5c10b7e4062030c0611fbe16847f440618b4a168c840404d90f200fe8e68660801f11ec546400d84b603c2005c00f0542003400586db10ae00fc26c81d8807f32e42728e4480170034005800f054232f42728e5c801b003401f800b00c23964007829d1c060a8472e87bb0f721cfc3998e611cca1aa438480d70af615dc481400d80c2002c007829d1c0601340064061807e0034007829d0542097403286a900c2020403381070e7e39cc2a68d2c8103021c705406184ba003c03286a9007e0a7415080611c16019e7088e070e4e152c70a4061801e0a8414f800d007e097403286a90d5a01840338e6f0e7e39ca033c0670e7e1ccc2a58e9080cf00dc7158e8903de0cbc93e406180c2002c007829d0542097471e8e451bfe0194354897280c3002c007829d05421eec3dc825d090a1abc8f480651cca39743998e02809b04746d4403f8016003c14e82a104ba00fc356806500ce397201fc00d001e0a7c14e82a104ba00fc02686db00ca215c34380610e7a382c7228d87024200dc286805525b501862b684f70649013601f86f9009a0034005800f053e0a741508e251cba380c4268121010100fe026800d0016003c14f829d04ba018401f86af00ca38947018e69024248bc040c8bb07ba00040f48da8807f0184026800d001e0a7c14e80810d5209ec13c8e2f1c92) (ReplayFast.packedGroup 6 0x7c012836b04c60cd44ea87b708d60c541da4335800e078a131c0eb06d6078c338867f0e1625dc37f83d512ca0cd44ea40eb81d61114013847a81d7078c33f86790ce21a0c131825d000e0e3c23a845308b6118422f845d136e25bc4ce80eb0402035401383a50ec61dd44fb862306c619fc338825f0e16262c22086ff057e1f047d88fa1198e236a0f1c38d11f611bc0f1438f87fe009a1c6c38d11f5078e33f867106c61c2c47986ff00f2078c484438d871a111423a846112110e360138904811306ac044438b8b22191425d8792811318d40b8914680b7016c04487f682cf132c1d741418282059a1afc6e71a390bee26b82f3823e00020e2c015002207120e8c141077207440d3426786ca48da10dc21b04cd0616306818485cb18a41724021888a0082083c4cf020d06c623181b08543116c15042ef8c5a0bca005c00b1b7508ae0ff822a835b11540d6429b97fa23e2144c45512d906c61af81b084ff1a7417742738886347a128c4410f05082634e827e819f115c17d40b18af6033c958820b041212f4058802d093a472a0f6c461068d078e13082630f6e118421a402991f6246c4c7801f0052119c08889af037e163c14d896483af273c2018026830b184c2a985d4823718240f14111840e1edc2368814804f044412883df004e245c49287690c4610241c7881106960d741b188eb122a244c15f86ff0b3e09cc67b40278222094401383df002e00a40c58409018f07840f581ed1da502460f081eb03ae3b32030c1eb03da1d92013c251102200a4088801704a202442248185051219fc3388683004e190c2aa8f4b0caa18bc906871100c2245c486892502ca1192030c061135225440ae8464804f094408880c707ea009a063c289002e009412880910892031c0148111030a007c12e81bf071a11bc389891711d6046c7ac8f5307163d721c6d20b04a102461288111002e098400f802904c6445c04881852256181c304843508be06fc204871307190a2614491ef01210a26128844704c2097414486590a7a0d8c21b852f05fd14f633f867104c209746828709060d0a26408825182220ed414488fb2612246c4d08671002e00a43418777031609444e244659fca3fa43b485770e0625fa144c2890c620ed492988fa8513119408889430492259414489d484a3058412843b581f60ed4048c63f0c6221c41028111002e00a43418f4b0cae062c46c859b2266107c22780910c390ed6088853d076a246c1278942876b190c7a58465076a271229ec111240619641ef80290222005c0c286710d061ddc4e280610952160c96e44658222246a144c01f0052190c14443df8c7e3d2a1eac97701f6005c0128943018e0f540508f60822310340fd83df225503fe07f811087bf005c01483de884b10340fd43df8c5a18c40c641c18c5a4c4a013c25f003e00a4131845b0382009a1c6c38d1231009e12f8263004d0ed60e589a11286178c4e483df135e0ed41b7884887bf097c1318465037a1e5c1ef43d78c5a19421eac943049623ea1c6c58707ae26842c383d7127e245c1c68029002e06141ea8261003e098c212843508be06fc4b081950492402a212c9170c1e35340af89a91e9626b21ebc38d07ae109429e894308ea007c014845f037e24dc0ca900a8a7b10944a1842507ae11d422f8937049a2044477442587ae0e3401480170b0e06141ea867104c2098c0ae8d4d086a109412782490b2a117c4e788fb0c8614f47a584a9137e27147fd848f090e26e22cac965102223c2212c3d702ba00a400b8587030a0e347ee43d7923616c41ea88150f6e24ca1c6c0290b0e0f5400f838d037e0ed422f88150f6e16541eb84248b2b00a400b81850b2a245c0f68d3c8b2b1edc1ebc3e312650ed64d083e312350e3601480170b0e06141ea825f04c2098c2ca85a9086a0e3448b893f1342117c4b0819504923f121c6c029002e061412f825d07c6243448d845f12220ed47e48fc7076e0e347ea8fd30f4624a41b488eb04963f121dac3e31236117c488845d04be09741da83b91fd63fd41c68ff30f4624a41b488eb04960f5a2d4cd43076a34e22cac58707aa0984131825d0b5216dc1da859507c60e2c48d8d6d0b6916de12f826104c616dc48b81d1134235c42da45b784be0984131825d07c60e2c48d8db70b6b117c21a45a98b0e097c12e85b5076a0ee40e88911122e06841c5892b0b52427a2dac3d504c2098c12e859507c60e2c48d8d6d086a16c623089328b2b161c212c1e7122d0f5600b801f0052081c1028587030a0f540df84250b2a245c4b0893f032a09246b445958052007c10383d5037e097c2ca8dd71aee352c1de8e3703a624440d0892b0b531e3c499459584be09742ca838b1ad60ed46da45959a820ed469b44258052081c1ea8017040a161c0c2891912c625044cf824902ba34ea1eac425040e0f522c3c0170052098c12e83a507461dd40c343d584be007c014826307a90f5e07d858f04be097482990451f0a3f641c5896101aa26321eac3d5038307041eb4577934e1da44f34273812e046c8be892282372434050891282270dbc4ab410384e60ac2080c1030202046c76481131e9d159605280a31685157e37f86fd149d156e0838f248037006c00880c88aab3d2c3bb453f8c4621b229ec64307d911a623490ba896b19043c7848b2626)) (q (ReplayFast.packedGroup 6 0x49a23dcc470ed23252231c753048505ce227817283c7102c22f894f119a083c32f81e2886f10dc05280a3167d10de5ff80a116fd095e37e86ff17fd052e0a5918880b709c412b402b8056016a1ecc02b0a45090e01588ca8227044c12191871641090e089843316120b5c57283eb06a2090c55e862b162e1bf42b88393159e190c1cc80d31642147c0b7802108fe1c5457e8af107b22b721c9c0a30496049a121d36b1641044e121846308660b5c0898393086e11ec8c38c8e88f70fac8c3824f0bf220644478813103e028c31586fd09aa2f542fd904b18c20fd4419866d19c110de22e843307d6190c0108f4b2132127405180a117fd044e1f58393049e10cc2458113191e028c23d8bd482270fac127862b08c2190424c816f0ef212f46128bc918b6116406a8195046a044c4108c410ffe450c1b18436897b0fac12785f91032223c409881f014619040b7862b110a12f45cf819b172912f625e85fb09ab1bf460f44bd821e412c608448b87d60e4c219864308be00847a5849d0146122c647449d8312093c32d866d019a3d847a9815d0615122e215843288cb188c3b482f4872710cc1f58b890c820e4c5bf862f09161194598448b8a3e0e642a8880c872719040b78b6307262cc4245824d0ae203541c78885167d0e4e0108f4b16b22e0c21e83e302c20dbc3b48393090345b43e84465a30e2d340b7848116c611945bb448ba30e2d32128c34d057e0942231c3eb04862db42198463090b0b5c637448388ae06540af867a890318bc2c1880c88fb44dc1a24463849e18ac2fc80a30ae21bf44098819103e1ff44478c7b0a3a146c21685fb091a31348c3904b18362ee41a880d107b604ac38c81d700f61b9c63383d58afa13da121c3d508c610cc16b8433048611f41f5447b991e15c423d447da6d61fc404b8bd5049a18c48de856d08f730b464783510c4e1bf4093446387aa10cc2318473a30e31ea110d3550fae0882231c3eb177218c460d8c7b0c8210b4626846318de11948c88c6688cb0d44126807b0ae604a2231c351049a15c4094807b0c72319a093c0d5024e1fe43fd881f111a431c08743d58866098c1ea84c518f5114e31585fe886f1e642fc8bfe8867001c1f5ca8b07d60d8c21b43eb886610dc4288a5308662a9432182631e9628ac0108aa114e63f0c1f54433954e10cc54584612316294c553843308a60a2c515445388662a9c230936914e62a943208f4b26262a843178fc3153910ce51f8433142a09245158aa526d62a9a21bd20b15150c3641088231002217c186443395162a9455386410866021c5154433954e10cc5538885154a2a9c2168a7f08aa110c31581ff14a60afc37f834f086e29cc1b785c507234d3c40988db193a0e443e0443782a22a9a107c64b041d06060c0904a841f1f2c3c3820e8867461c53143eb85ae2a721acc35926010f46350827c878b1aac250424788e60d7c107402b8056091c4ff43498af61df216fc4470691091e01589d1005611843b38092837719240dd8246818312f42eb402b85be03040f4802b0bc2278c9b5894880570b7c01589fd26d6255216fc3c50182167401581e905be277c4fe864108c20fac32a916b23c618bc4d5844713d63f0c4c042df87a208a41e280c103d217842f189e306ce247c8b5842d13460b7c4d843d1878a07a41e889e312d210ae28f842783aa0e621e8c5e101810f16060802b139607a42f089ba818303044eb81c1138d03061ef89f9225e254c28f864103fe00ac4f886590ada195431789e9018218ec4b5855107310ed6124842a825311540ca80d50251030623e84830902189c219402b876a275c1da81e9137600ac989861f0c6218bc4a289c10ade10dc23e848101810ed631e8087076a114c0f683d10a0e00ac0f4847d0902109c2939333078a03044a489530bce243a213c507078a25c44ae847d0902028c28c842687a318f432a862f03da27b2015c63d010e118c01581ed12ba0f44125852712e100ae4a289d7049e092c48e802b12cd118e21b8453a27607b44854437a27623f2219c6fd0a2d0f461e8895c82531d6c09443eb87d6179c2f289f087d7249c2f0892c87d3128c25080110a750f9e318844f11520b0c89943d58c8618c432b43d1849e24d21e2c62b0c4e25321dac56d0cb1044e2ff8be1022501ae0358f94830f010c37d8186873b1b8c138913f04120dc4164876f01d50cb6363839d06590ebe2958382871f029415f834d0cba09421c6d1bb0719069631f857903490e3640d848b03850cd619a838d156e0594587438d82ba05845ba433596aa2bbc0af8c38862b1bbc37842f389c60bca044c3910ed609ba00bc017011102c600b80b08587005c219427d802e1212131c01709a9006600b801882ff005c0bf414f802e053a0d5c0170355098600b82c284bf005c1f5425d802e0fa2107c01704f9078e00b83e681e7005c07941d7802e083a0ddc017037505c600b81708283005c1e84111802e229a075c017078900b600b802c80531ea4857402783a6079477040258b4a00f40a04017804a005c12f825d03ae0ac2012d20b002f005c01283690cb2273a012c0170b02273c1b48016803f0dbc400401784c603ac0f1801704c2007c01289d508f61edc013844b0222461c19a9159062a48d40144335804e112c16c853c84c703ac0f1801704c2) (q (ReplayFast.packedGroup 6 0x3c5217ac6e704ea0aea13fc64b06b6039c5dd9199081a0d94627827f0e1219cc0a08c79058e0bf41588895059346540728314858f10f4131813501a6039411d814f104231d446e87690fa10506206836506b61e3c32981f9036a46540a0810304c606ba14dc2c912f504ae63e9187183a4664627845517e60afc1a784410c4e1c040738bbb04020a6c5b7812b118633dc1f288470ec60db41b79139186a08642028155074e105c0c8820e853711043138701053630d42029363012e33dc1f2876306da185a14dc4410e020dbc1f28873012e239c6e387d10ed231d2042c40506ca02143ab428987b24ee20b5c16b02f200b210ac4430ed2085446087d084c70b1c95e412b97e6029c5b7401f803e04ac144829b071e098c2158b1884c70bd41c7839904c607645608a190c52028c37e9333163a00842248af4866315f4198438f87260bd40f6838e87ab18c443843938c6221c417ac2f514222c6428f936b1572092c2138aca85eb0f7c17a82630042189c37e842b14322c74560847d15e90bd6089912f071e1184320849902de054437e83ad072618848c3820f07aa11fc5558aaf156210bc31d845901aa1da494b82f488ff18841258ac308fb028c224c76905ea10de4608624885f2aac0d08ab287ab06245018a0906263f443b486a51fa50e4e5668a1304962aea1c7ca191582092c5694331896e0b4e907924c85372044144c12b003e0a2458680d103aa4132144cb0d22764dac04e428581ca04ea095c12b16150a06140873705090a068348749212909ee06990ba844f443c26d8f3c830740a42e190e8824f04842ad401f824e007c095c0071022285a093c01f025619b40c18adb0dfe2c649b5842d03da2ae457d8b17102228440508799024e204c13d8aca8307007c095866d0dfa089c0c186310892098c9b58ad310e2445c59081c305362c020c1c0cd1ec2060c05280a31559089e0c2822715c22ba40cd8487069e2b0458a90670fe215bc2cf422786d2126423c90670e921e9c849418586c2482a0c1ca01014e2812095c12b110a2c62095c62710221bf40c187f104c64dac04b909902562b4a0c1c183213222145698ae914322b041cc83510ae2028c069847c83071bf43139099110a04ac50c80a3158104ae5748a1906a211fa093c26319c1007e5868b0b160a1bf4216913b141a15c400f8ac708da03441408715156a17e405188190ffa223c3f0851b091a461c1078ae30dce0d44095874f09ba0f54581401f941a15c437e86270452461c571835101aa049c1c98097156a18c431c8b03003e0e3c584818515ad007e37e86270ae20d441c98ab5024e025c06a842d15ee115c100863b0f3e06842178821104a208c42787e110be089c38a82d30ef20a2418c85e1160e060c576843d003d089e272874e830b113c3188227040a10b432087b7063a1e3c1a383310ca2061492e91a907ee487c24f843685370684809428181a20a04318829a86631e3c28a83308537193c23687b7209a155c14d45ff86d2450a044c699011106660cc8197175917662ec8b5702c22df22ecc15d02be30fa2dcc811022516de22291168a13064c09c42e78a12297205cc2e70171084e138852304260ea22dac5d30f5516c61c581aa8b53286c0538a3086eb02941ba459f8266423a040c68f09a202022b2c5650146029459a4565a776287a26ac565145e029c52b439d86a61e0a0e3c62709a90216201839c80c7018c04240c7818e071a1fbc20507ed0a1e21d82868b37112c97540858d8e02120b6c62d02d909e612482788b2f09243264595a326177a14ac645096e127c3c792c50529163e0538a4a8a130d441a98bd88a0b234c3b980ea8597141416542cd8f760b32180c8810a120c022c3c27f0b9115de15a880f2329155632285f5037203ca2a9d0f309b2437a29ec6030c021e4a29dc1ab0f5d071e0e38ecf03ce3bba297c66b2521148e138892f22c9147644a92130bb505de2048176835343140d445198c0612148a585d4850f0dbc0ae82868a2f139426c8f2686fb06e41be450b8896457a21bc43704f9135e2c885d500de49e2189c3131452284c0ae8a70897b4b5c930830687a31a842544295896e0a544ba83d109e9031606285fc85e31ddc3d840c5840a18dc06284fb05e112763eb9355043d1216301930288f716442eb43ab8e0e1c1407543a387561e941d143c18fea0f02239c8030e1110de21084030fe90bfe2cb8760835f06d40d7802c85c30bfc181869d1d2d097e00e80110315095e3c3825e8227095c1a58113228211cc1f582e104ad10ce1af81d685c30d4460d4257890a127412b82d70865095e24284330cb215b417083eb08f6095c3158c2d191e2f5437e839284af11ec089820d07d61184320916b23c63d2c22380cd086e19b425e824b04ae3d8225ecbc9179a2ea47e18b9488f7044c20584430c5608341f58399004248b41c28447086e0764647847b12b2086223dc81d11ce11ec3e842e1890a0b8424ec11306ba4502245c62f0a150b862198113090a0fac170912f17110b8628f936b22d62d345ac843d084e2cc4100845901aa4dac8b58b590a3e1c54230842d23c62d8c223836f05c22cfa242c47318f610cc24583eb16da12141258659098a2ee2242cc1b08660fac242862b01461bf42b8839308fa1f0c5dc448b98f64dac219447f8ae2) (ReplayFast.packedGroup 6 0x2e745938035173105a607f8ef91ec203f47c9413585ae03347b0812f8dfe1bf45ed412b814a02845a482d916a1049e09381ef03ce3b32093cee303ca3f32081c4d501422e02074c6ff024d036637f8b3a816f1bf437f8b90815f0f8c1b787690a2102161a8826a8033186c19582d4802b47d4074836502d2006400a835b18f900661b280e923ea103400c844b015e09c43ab82ed041214e41708085016e1c2406c812f062a192c63e40d982760a14178812a815f103400c80af02fa15fc0fd816b02f212e406c823281d310340fc840d015e06bc074804502f207ea074c0af081a06d40d780b7036e006409a80e903f60124181852f232a040a0b4c1730176113c0b4821e82cf106411f41619d9e3be477883251de904b62048fdc811f0c448a34083888610f451040638f721eec0754057856617e2020c04108d60cea020c25726b100fe20b87f2806b10dc23240059dde412401a905305620adc363800520da01047c4803f042101068248eef1b42368c020907109da064c2a3854f0a560a64026c0c703f6007a020c0d306961b1c01a8d9f099622c48fc804f2542220c07d811508aa468c7ae808f040641d434a91c904de0afc16d836f0e560de201fc16701fa41c49978f5c800b1b1c2638005009a0102002c12d1f121b1c01f84c70d36016401a87e5105621e402b8083000a09bc24a80a5059e05847ae80631fb904b6263869b00b200d4096849523a2141c0d487e51056015c041928f000a09bc07d81cb1eba0b3c0b084511fba010c3bf41a9898e499a096c6c70099018e02184c7025a0b0c283900b00820b0403188788327412483a932f1eba3bbc26792f104d900560588bbb186a2dbc21d81ff18f2011460e845918fa00545f982bf2332313c109887d01a6210409d857b04fd00662bd8266802b31e40229199081a005417a8c750bc22a540d44015868202bc02281f9002a0bd4212814f003201b409a82b103260a6c0eb853a862f1e9c8584311859a16c2186d0e709b63c62145c4c10105084e100843d06de33b411d4175857e1b920a5d12f000e2a341458aa881f3001c54640c58c6e17f410280bf0f6e192c2bd84fb0296415c06240178f1e191c10287b70b2205d42ea84fd09fe135c00b81710da60e5c07c414ba6e6052c10942fd862e2fba17cc4092015097638d825d08661eba0b1c45902c509ce00a827285e3008c200816b0b3505a609a8169025702bc09542c78492120a14ac0910715098e2868294815f02bc13142c1898e0cb2154c6010a310a5601b832e811307cc17c403d807a0222149c40b03f1091e230824684e7051c0c640c1836a0302130c6fd17dd085e26a8a9e82fb05f40fd41278dfa300a090c375064e2e42083c43f19ae085a078c1270242041c078422b8852106c66a422580da0ad2109c7b70c9615a20abc6e9057504de1f787548263023c01640e3817e459206cc3d109e9030e3b18212817b028c0508be2816b08040ca830d046a0c441879340807700ec8b7404586d20114058c0e718f901161b28c7d186a01140ab8bf318fa0d2c60e80bd1776116415f86ff040210f45b780b112be10342bd9199189e0dbc0dd886b0456025c42c8273026e31d407280e3029d02c63158459057e1bfc100843d0162034c8cc8c4f06de0eec1c840b18dfe1edc100843d057e11648cc8c4f06de0e042e2882111b61e7c05a8c79016231d205ec0bd0c6e0a4c20b857b0912083a05ac76911a901161b4804518f9005600a801103910116073809301b20d9416080c3008a0abc37382a504c204c2022c36501860b0406c80b5044a0aa4022813126da1e443d6422586ca030c16080d9044a0b041b280c301b2072c05a813301f60a8c1fc82f101860a5416342f185e20bf2113c37b0a2e089a1bdc4d309be138479440b581b20dec63886fd016a0b0415786e7054a09841e581eb1e450dee05a82c106ca0abc37382a507260986233879106f609821c9c0c301b20f2c83a438f9df207947f240b586ca02d21c5cfc503b63b3a1a4cf3d099a3cc2164c5e70bca324a12fc04b094902d605a82c101860364112d19902630f2c79181eb20e902d616082a305520b2409883f9018603640e587b701f602d4634864b06920c741a3878f0a96151420b838b12b6087c1fb822504be180c2ca438ba1263be426890868693072c0a681c31dd2139481e40b58396130417e83470f1e191c20b80b512b6087c28c8224816b3e4c849904f1df23d8482d80b5251d0bf60a681c3204a407c774903d00ae02d634780b48593030c06c81cb05820b24163cc69058e0bf2164c3f9052a0b2217ecf3f09ca448a178c14d038640ec81e84e31dd10b260a681c320761d1c81e42c798e215bc63442c186ca19b2013c0271f96076c7684289963e31a213fcc71043310fc9b341bb869e4d820b1c23b267a49020abc64b01d2055a03fc4c100fd055e39183488283140c0dd40d981b231c2095c0e50059036600f8c7d025646641ad864b06ca103417a80d9010a4a943ab8709112a1b8c16440d9803e04ac1b28c7d06b6039c5dd9199081a0bd46278c1d186a09fc14d81d702ae036463c81410cea0e2c37182f081b310f437e8627139a03ec1638097017603645b74157887a1f443b187ae81b30dbc22c820111b6239440f85c5227208ec160821901b20c3c0ab81630512))))) (q (q (q (ReplayFast.packedGroup 6 0x319402b8bb2824328840528b56817b02f429b4117824216a451d40918122007a083c60d0ca903e607c8abf15e6059458d40f98b2603e45ad409b81364e4a064cb7b16f219040648ab7020e2ddc7a585e316e9041e5bd81ed16cd03265bd8b7901920b645b940c996ce19047a58b750192238c422846123c645042238135009e20441288a2481931bf45b3846522d62d52036cc4b019231440368c5502fa0d9c62b936b02a24c245af8c31042a314a064c2d718a901b662a806d06ce122c625806d06ce29e41348b5f049e2be422f918b18963154036836714f209a45af8c510dfa15c405183990cda03347bc85510a3e315a036cc5500da2d7c9b58c5680db29e4315806d181a03245f480a1069a0afc37f81068193312c4428c5680db461c62b4023881a06e4153877b042e0a8c1e4806d232a06e415381bd04da089c4ca85cb03c201a492e9193037e08b401181430456129425186ab0b7618d495d81a50192045a115d2b311ea045c0d24143828639bc2708cc483c30a9c0de81b9044e0f24036822b24ba464c16b84a51052128a0dec1bd03c108ce1068335193908ae0368217079209148ca421783721b6c36c86d5051d003e00780b112bd06f60dc83c900da461c8ca9213112a4b142f641b983720f2444a840d252506e615381b909ea06f40f0c659191506f61e4840d0386461c46641b9854e09b20d8c2bf069e0e220d2caa9034a054454641a581262a320ccc27104dd06462208bf281c7038c2e441618206007a0a0c737207d04f6123819918b5049695b90a88207062406340f387e211741b08471083606c206fc2cf0206085a04dc2cf013604f40508b7280c31b0497b400580d200144318870800b01a4002823d0bae180c8954005800a15540028649028215aa02fc0a505fa02845b4400580d200140688331083a03cc0d981a500c2017c065820700d20014198841d048a10640d281b306aa037c2258189066a3f9c39787290e6e3f8c7f28fdb0dce08ca06fc2e706d619b4833872920d1017e00f8269088a111c0c483350cda033406f81250136017a092cf53049e2dea06fc0cd0abe04f47aa4061881e004412280df232a01a40028649066203cc20d81b3034a007c0308269088a111c0c4866d115604944408075018e11bc15a4125893e03ac37380f080c301a432480d10662107407981b3034a007c2de8295019604940b087a7018e01840c44161803e03c4440804b0942064411c829903c2095418941258f461e94063804b01e1037e29e80de81e7001420f8069040e061c85d8547249d03b6177804b0d3d001603480052175037639d872f1e8d026e052813c800b01a406881610afa16042d381b9037a00142188429034a06cc32482070b7a03b407b80f30a8e03740c382950636026c115801f018e1e943d380f111020e8c11c829903c20c4c092825483c3078476a409b81ee06cc092831b003e026c115c189080645143d1822a81370d5421480c70f4a1e9c14082eb01360e3c19a87291fcd09561278b70847301ec18984cf03d63f820f0c1e1099a3b620c3c62d24350586169806882bf0d4460c4005800a01a43038870800b01a40d2841d217619242fa80ed01ba0014103843508ea0a541fd823881bf01a4324865481bb18c41f3887a800b01a416980690c920a5410380690c9217d485d854702be15541988bfd083a103c12284350366069411c85cd01be1874316832106fe007c13b806106aa00141d487a301ba3f840f3906e81bb03740f38fd71fbe199c7f140dd9fba41dc83690730d7e0a32002c3550ada007c0aa818701ba0ac41b583070df20584002906e82c307bc0b08eeb04aa3bea030c321003e01841cd415f840e10d432485f5093e100c0af42999dd63bec7798ef70d32162a14ac6c30ca9057e0de837c80d3001c03440f982be3112052c0a3014a04d2034c0b1151a024c03481ed052901a605881b301f209a4554924500d106ce20681b303f10a5605880f8850b1ba415a427fa066076c790426f88960ddc3b783a484db09b427084df09923cca136c34909ca133c88d426b8c064bf212bd19918f9091e0cc819517910246048829503ca074c76e423f983a11645dd423385ee11ca108c60523f908260ae82490cf5080e3ba816c831716442cc818a836f1dd434f41af97e60d3c60e40b1852202c20d4c76d09b6133c86e41938826133c27290ec82fb039c1488c6a82e710b458a4035806a022e12587df10421ffc04581fa826b2cdc5a08b43026a18b459e865903da2cfc2f0857d167104d69898b40825f10fc99082e2825715c42f9404f86ba0da401a800714c900d61b4836306ba00d4027812b171a0b5c5228b35049619b45ed8565026904ae01a836306ba013c1b48bdf0732291428f855105ae04bc33680cd17b615c42b28f78809f0d741b1803526d62f7a01ac63f010e0d741b18369006a18fc0278a67146605bc0f6840914b6044c31d8247143e29841638a0722d60b5c0be404f86ba0d8c1b480350dfe18fc16b812b0cda04d47a5804f02a22e8c1258b50809f05cc1258b4b16a207b432c81130afa17845a340358c7e1bfc1cc826908be2ff416b87670cda033401a851f067615442ae80df101a18b40be812b1ed63ddc7bc8573009d05f650f8a5914be3f0c530403584d2299c5a88c0b070a04ac01a8c2882e7) (ReplayFast.packedGroup 6 0x25e11285768077070c0a68ee0802b01b463e918700da001c0d280b1177602bc627801517e61bfc0c88c7d035e307401d831d18f2068432583410f8e02e4336818f012e075a05cc2bf040213ec2bd85610efa034c0728163047612fc3978735035a1ba4880403b80da00545f98c1d057e06bc00381a501622eec0578c4f08ae1bfc0c8820118fa1c6401d878f03ae31e437381a1012e0ec43da40978dce025c02287730f69025e81783d3057100ee38a8007034a00ec054809721b20edc1d98322812f011405c86e7111100560368c7d002a461c60e4015800e06941b2806d01622eec63e80970176030c61a9199189e00540628b0b032a0f8c0648587060600fc13a820e81930c740e190270e6e40d2061c007034a31f405d820506ca1edc13891650a46035c137816708461bcc3b983c103ae203c3e4409780da001c0d280b1177611641b28c7d16de18ac0648b0b12be030c82e80cb186a4664627819520120eb40e1838d012e0d1a065c59707c631e444f8c4e818701b400381a5016203244af8b0b16de110c5dd845906ca080463e8743018620840bd825718f2313c18e8347032a025c11a8c35061e1f5422940c3888618ac3ff88dd08a61f040618c348193001c00a81a48173083c13e87870ede126c15587ac815f01b412b409b80da461c63e409784e20d94210842308ee1fd4071409388ae0654104406d800e20440d2406989ea09b401a405b81e200d202bc48f006b00d4971803518d6015c63380fb06660d1a02bc03518d631a421680690a0e016c01a8c6901260324036809700ae44ec5424097806a31ac04b80e71509025e01a8c6b08da01a402d80930192110c6348253014620643fe8245182a09ec19b4069806a319401a8c690af218bc4068c6a80b700d46348c6b0c820e7c1b381d501a100d6079803506ce0a4404d8173006a0d9c1c2805b0226024c064824f0bc62a4a02dc03506ce026c04980c9081e01b40348021070a21c402d86590c3e18bc2c0801f049e2a445498a6d08861bf40574069806a01a41b3403581e6025c01a809b0126032401083850465025e04b803501e6024c06480b9019617e416b8c368197025c079913b14d902e605c80350126114c06440b9806a026c04980c90172283c58a8799110a2b6205cc09b003e03cc0a18b14812f0524067812d07fe03cc04980c9006a0d1404b8c9d02aa111404d81ff025e007c58a8b0f141e032c3178641093211840f6900f0f1a124c036914302262b6405c879f0c7616341d5850b097a208427c853e825f04b404980c9006a13c46428a9308c21e648a1836317ed04b62db815101e64ccc079862d088a1dd41ff87b50f5e1b2c3d083770eba0e9416b83ce819f00d4079809b012603245648453193a13c45d2815504062f0201ac12f01e6033c409881f02ea16f40ae8035174a0e142f18c38806b03cc409881f02ea16f40ae8021025a0ffc2de8535173600d45c7836304e21bda01ac0930192110c40c88450dfe086498c8bbf006a02840a18a38825b1dd4096417582ea16e40be81ed00422f1a0bac0f3019e20644478813103e024c2dc81ed02ea065c03684572096065454c8c3d046a17ec06a8c2305ae0d6464084d5038d065e1fa87970f6605f442982a5054105f60f680cf187905d689d80f2819f204c40f80f3019e05f40cb815d022605d43b49309190505763cf815c832f026c588879f019601b20bec0f3013605f400f848b159105f607980cf02fa0e640ec803482fb033c01a80f3019e2f0c2f181c1178105d640b885901260324143815d80da10b401a412d8bc62f02067c17500da03cc04980c906fe026c0f6817d003e05741f180cf178e0e140c4812c819f205c42c809301920a1c3b1843b07c60dbc409885b103e44e40ff819508ae033c11183bf082a08d43bc8c2305060af406987ab0f5e1174157833e82fb1e24079417581e6024c1bf809b07ea21c4999862f02c104be079809b02e503ce6458007152e05f45e280f300da115c04d8b13012603243158461068e321c2cb85ff187503ce04980c9000e2a5c315817d178a026c58980f318421164645889f190e165c2db8c3a8137026c1b38527048a078c097409ba2820da41b181970126026c066866d02ea3d820cbc2d7032e45040dc8044812744bc6348093037305446454093a25e024a0cbc007152d024e0498c68830b164434041758dfa1bfc5fa417385ae007a0a1c64107d9032e0b98b1280b705548218334806b016c0648143006a158c61e40359916016c064803501962f1a01acc6b006a2c5464481970452016c064812f267601b40e183e305f1050e6428c89006a178c58a413385561ac202dc12f006a2c546448c6b026630f40108bc700b6204454c4133991618ac22184531026206440f88450bc632141c28bc70c76065c3cf823704f201b42088c2307ea06144198a9917f60b5c1ce8c8080b7065c31d853518461f7c41087ff0a6a308c22c83fb0f3219ec5fd815506c6016a097cc8b06ce190c01a8b1519123d2c2f18c84806b31ac6448c8b025e2f1c32c9141081604cc0648143153200d464541438b02322a099c14b02661fc2097c45f231605f454c8c8b100a01b413480c917f602841a9812f048a308a097c6ff0c56110c0ff8455057e05d40dd812f0ec60e1c1b68155187a11141fe83a680af)) (q (ReplayFast.packedGroup 6 0x3bf406f86bb0f1622ec1ee81b8837b06f48528efd01be139c011909b0d761e2c45d83dd0a823fb40c9c1f3032506f677e802f0327047c00f412da33e0522092c0cf0011047e0f59046805f00bc07340918f4e42a2017c1c7214601640e5802f2036170404890af023e13b485486b911664a1c097411fa08e0164004811f024a475c0004091805e06f43d281f8805f071c85180590956072c0e684ed215204b435c802f01223fb40198193051500be0e681c7214613b409685830b1242a40e590af0d1622cc45c88df233e00bc019803102823fb47b1814b0b3a051c0f98339019a0dc40c641cd838e428c25581cb001201a40e786a10096411c08f80010fd21fac449919f028216740e641cf80b2072c7f6803305161fac8cf81cf215e16940a041cf837a12ac3d1806883230644004412d80b242a435c812d0396222c3f78007000106f60e581bc839b12a4283814c838f072c0de84ab091a13cc0e587a3215e06fe2d0824122ea05020dec30521610446377811083730bcc82341afa4b242a20d6c57b034906a63f48507032f224c0a641938fa61f920c8c11f208d063e2a590ac8317037c01a90a9017e428a0bec249033505ee79e85131d710436086811f02123e0a086ceeb021a3b020b7c24f049a2cb2050cbb717a222145c9817d147a2f3c9b58b2f014207fc320816f175e05ec204847902a2013c5d3845506de1bfc0dd417d90222eda0bdc443088204d2088c6d1022105d6242887082cf2ca40518bb48257110c095416384962eda0aec0af150d041e3028106829b13042ba4149898217ba0a1c4c123a1050626085f0825f1304259400189820002096c4c10961049626084ae806b136c01a412189b200d208ec573006903ce270803481e3179401a40eb8bc200d2073c4cf00690396264803481c7130c01a40df89ca00d206bc4df0069020626a8080819f4154092406788ae084a030c1cb00cd017602e80608197012c064c4a5018b0b5c00740bf8d42097a05ec2dd0e1d02ee01a81a900ea064a05cc4d3006902d625a800e802b005413f40b38a3a0ac2058c5e7006902be5da824b16d1026e37e8b2c812f16142c181a4812313cc034858301b501ee03d80348113172c2e881588103037c601406d817a0482033c205040e01469018a370492288a022c1cd03ba049a01fc1f5012100560f78014807700ec0e981e51dcd00ee7e781db1dad009e11384f70069005e2b78034802b0774773400f800e069400a800f08060112007c007034a01b463e800f24960c7405880271616070c0a680170dd20a22013c40d0029005e00b87490281005e818872f2059003e00a83e1000e06940368c7d0162100c1fc840d161600ec04080170e9a1d0c01380510f4a00fc9a38347047e06bc20b8bbb186a30741b7843d016a003c05d85670552087a01fc1c3029a00fc81c86a50af61722028c027002e005400381a500da0fe401d840d1616100c63e80b100a2070c0a69041230e01b400381a5016208fc0d787bf177630d463c87690b2e31d41748b6e80a301b463e878f0f5500fe0e1814d2079009e00b8015000e06940368403008a31f43d486e7055a009c1078007034a01b463e846b08ee06ba013c6c90dde45bc95680eb017e059c46484170239005e00a8007034a01b401d840d1616100c0228017004e1ea401f8c00804f100c0228f12802f005400381a500da0fe4040840d161602c45dd81950076100c0228c7d002e00fc013902d268e497404b80b30d5217240338266807f1bbc20180450f521e9c37386c9055a1ba43c292ad01d600d405f816705fe0ca416440178076001c0d2806d002a100c0228c7d0162005c01f82a70f521ba401a830d0f7a0144866403f802a001c0d2806d07f200ec2068403008a31f405890f9004e0d1c0368007034a1bfc37e8bf318e202fc01f408180da313a00bc03b000e06940368015081a2c2c201804507f231f405880170102009c86593470f1e191c14f86d5112a465404b85df002240b40c581cf1ff102062018045054e07ac82840178076001c0d2806d002a10345858403008a0fe463e80b1050601443a080810f4e005a040c045056a14cc0138347007e02ec4af9064804f070c0a6902c802f06942018045081a0fe43d486e70dd2009c96e84a50c6602040e18647002e451c26b8088810306942bd8490804f012c92e802680a3096c20683f921f202bc3d487a70dce1b2415685bd068e43ec05490ab08421a643a986c505fe090c37580ea8077001c0d280150806011436f87490e8e1cec04d803b00a243d42a590ee80a30694201804507f2020433685c9059e09d435380511e1e22542a582850aa600d2028c577056a014403890a521ba16b47504081808a019c8758895056a157428440678a96019a01dc7470e921b7c00381a5002a100c022840d07f202c425580b9007602042de82cf018a19b48b792290af61a1c14e84ac818b001c0d28015080601143a4873b1e29030e2668034817312ac00381a50dbe134401a857f00d102be0e1814d205d020604084ab0e8e1d2400381a5002a100c0228f11000e069400a873b0e921b7c20180451e2a3bf4377823104ea1724033c5850a56019c01a408189561d2400381a500da00542018045081a0fe463e80b104ca020401d878f0bb6005400381a507f2026c20180450dbe) (q (ReplayFast.packedGroup 6 0x7747b840dd80b2092c05b40d9a35217a2067cf8b006a3afa004c009006a039c83d40cb81963cbc0718f388197039c01a910c819300d476540978382003a048d10b01ce3cb2044c0890186037c79a40899e82039c88e407f80fe3cac0908f4080ff00d406f911280fb00a4035406f80de3cd40718f2a80df00d4073910880d719640074059826a1c0406c4055839606242ec838300d6016400b8055079901660359355070601d42ec805903be005c846406b89421aac1c1807500d601bc7a087bd1e8901be03593550706072c07c858100de0c4a038c0c31de501be39d80dd0aa205a2035c1cb01f201ec2c0831280b305ec7a0405583ca00d406f80f31ffa01d47ff401980323bda029c7970741010e0b9800e8067157433281fc805f1ed48a380bf05dd008e0738f7280330484778400b9d66038c75a40099de6038c778400782c62daa001c0fb0231000600386cd0012153400085390bd2152c1a180031d863c5c7838ee1063e00640058c2a80331604089800b8b861e9c78d4003806a3e5400886cd0bd21e9c007854b0a9a129c2c091d30306044a000c0070012153400180010a96002c01a80190f52003c17784a701da44c200cc54b0a9a16f412c87a70f52003c253807521ca438c87490e70dda1a5435e846280130024350800700323e5400880c880330024007924f0c7a49d403a4009801203cc05c8f0c80133c4401a90de8007000400380090d9a1e9c0118f111e3602e478680190fda1a740bf86f9000600ba011c69d02fe1be400186cd01e600d487b90df0fda008c017c02f001e493c135863d02b20e0a017c06b020204e41f540238b7a170c2f4902a80131b34153840d0f4e1ea4004803500663e540178011004608748744033806600de2bc800e806700d400f81eb20be0ebc05f869f001d00be08980298b02003a011c5bd01e2170c2f4801f0a5640a2004c6cd1e36002400cc5bd0b8617a47704009801e15e478c8753001e153400f80b1007a3b4405f8581001e3c1c76181130a9602d41778f1706860c7c61440078012006407380e31e1a001c10e804b075e1ea40b6800e80330024073800b9e2a1ea43de8f188013001c787803521ba002410e852b00963fdc0f28058801343bc3d4879c800f001c78880e721d5001e07280f31e1d000600382bb000e428477e8001203601540ed800b2162484418283b9214a00640a484e909d6226c45090a30012453434887ef006e4a9c0e881a700fe426c7f6813f022a04240388f631f32010c09840199dfa000480d81db001642c418290a5000e03cc01a800921464cbc2a68f631f3203f4158932f132a14e493c83af00ea0cf40d6400b800e3bf415880191fda008c005818a8047001c0ab4019800e0ac477e80012036076c0aa81f7003e055c005cefd001636e407980e7006a002485290a30a5214842e78538800f3bf401180df21521e9c77e802301be42a401a90a301e600249978f63000e42942a68f9901fa00a47f68001203642c490882a700320ef484d40238002406c77e8007214a076c0118efd00523fb40198007214a000480d805503b642a41e390a309ce0024017921105161fac8cf81410b4a1cf406790af022242aa017cefd00523fb40198001203601540ed814911421fbc1454029800e429477e80012036076c01490a901be00bc27390a3006e1a340299211029222748bf81430a0e0166206801e80a700a48548efd0002406c0ed8007214a037c01784e7214606fc3d290ae805f06bc014c007214a3bf40058db9005203cc01a818b0012428c350804b0a424b742a4923c8053001c8528efd0002406c0ed802389d2428c0df8028800f3bf4000901b00aa076c07385c1060a0524858889b239a04bc35c809080033bf400081ef00464282000cefd00024294017806f214600d4277801f0b06001c04b40239dfa0004852805900de428c01a802321520a9c84d86c700a604bc44381a30259014e00090a5004642a42df831680033bf408f8efd00de428c01a8023215213ac00480011ec6014c3f487eb1126467c0a085a31fda0b0c086813b04c605340d290ab0a0e4ab441f40539dfa01bc8518035004642a4275800905f6411a000c0350a1e0454029800080df008c8548efd001636e4350808901e6039c00490a5264e15340378f631f3215242a580cb23623fb42de85cb03ca056c03e80750fd616748cf85ea8113022477e8023215213b40c840899dfa008c85484e9214a00bc27680090346007c0d4800080a7065c3f44023831e064c01188bb07ba04940294023831e008c77e80df0326125c36f800b1b721e2c3458689215e42ac480852b0112149429880091eca156406740239dfa037c36f86b90d76429484d84e70045049677e80311ec614b4004904703d60bca029c3dd031e3bf406f86df03460a2c0298f99024a0164852412589ce157409241a3823e3bf20c7c1930a0e3bf406f90a3031e00dc346916922e2050a0c9cefd01be1b7c0dc90a309e6009c0c79169051a22ec7f683dd1dfa064c85081ef0346014c2a68f988327064c77e418f8dbe009c77e80df09e61ad40c741b99dfa037c36f81bd01b63fb40f2801f005e42942738009038e426c0dc868921561c7406741c79dfa037c0de80db1fda079400f802f214a139c36f802380460aea0dec6df215e1a2c0de82ba8373) (ReplayFast.packedGroup 6 0x5340a285910346053a038c0711dee039c842407f80fa026c23c82a500fd026e28386e7014a007c04d8478814b141c0fc81fb02a2009443182c300164484052409b86c6020e283807d019a0294758800b03ce097c754407f8a0e15341b1804f019a02947568ea7063e3af2026c029009901e6028801880df163c511405d80ba0132030c7bd00350176126824f0135013637e800c807b3b640618ed4806300c406f80351c8500c66618121196d00ae0308ca68037006c044801b00de05243508157035e0502012c0bf0099006e012801b091a01fa00dc151004a00d40188145027600a4012848d0056006c00680571452020c544401b80623be42a68025019204ec014848d0056042c07f8f15003603347ca80b506c6051409d8255003e06cc0578057000d00c6018802501723cfa018c035004900ae09c8037261d0096062802500563a0472486a102fd00ae01280790156150c015803d0062061c03a80bb0f5500c603c803d110215342a5853907d204340ba805c805702ac2a6854b015200948898fb70d9a035c00f81250056041483f402ba06e00948899115005202a400785391f2a0fac0a590cf0036096c18f8f75006200ac0ce819f01c1003e0fc87a7001d04962a68fb7005201e406c85e9027602d483f8105151e03ce0418a2e81af02a40f5907e815702ac05480f3222102ae054802500f2035c055818700ea049206bc0a9004a035c055c10d024901768618fc1224e434c894900100ba453c05540d78c0a02a4012807901ae0496079912281af01d405f808e8153009403c8f2b1e82332435080c5094212940a280111f2a486c2a18124804b01e406f8f2b1992035c79f80251e9200dc01ec3c50292150c2d5402581ae3cfc03e8cc900f200f405485490cca3ba401b88811e0a150c05d83e9247a044c76d80f1004902ee01b85430cca061c3eb803e807b035c79f8753006e035c79f8cc900f2220478280bb0b3a00f476d81758292150c91e40bb91023c143eb8edb0b4a00f2059c07502ea02ea024c5d725be454422686cf009202ca098c4a104be129401f804d02b20fe40e240198032037c09841b18dfa31ca048c1b101c60242098c019006a41f2038c0df00e103f60a28124813b016409880fd016d0146028809c8247048c02581fa82bb1bf40ae41b1812200d479b41af827212820d6c115008506a60a48156834f2a3c5de824b16e1069605a8a8e8347082c18440598abe092c02c402d805a0634165850481bb03742af4185829a06120cbc591032d06160a2818482eb022439f872d223e039c7a1400f82ea003a017c02f001d065e935800e8327122c0074191836e003a083c107001d046e08d800e830f061c007418f87ae003a0c5c211001d060e0f4800e80830104007417d8442003a043c087001d05ee203800e82e711a4007416d85de003a0b2c60b001d058e1c2800e82b721c40074159a666003a0abcf4b001d0546895800e829b18f400741498c7e003a0a2c62d001d050e2be800e82831954007413f8ca2003a09dc631001d04e6317800e826b003c303860f0ca904c602c824f0abd04be2a192c4825b0f54007412b8ba6016a08ec11d151d04968de800e823f44bc007411d849a2ef208cc5db022b03c40894017823a005c006405b89e6016a088c00f0c1e0f5a086cf95002244c204fc09f18ed04065448b0700f631d416b81008213225c1a24101960e31b4122815f18ea04045b5936b18ed0406127812a813f31d432c846d18ea190c04f90ba814f029c73680df197d029e07980d71985020e0d283df010502361fa84450eea0dcc42987b505560e92041c083020229f40538083011a04045348a7d001a102c7e18a49088e27cc5414101811a0694216810114ee05945514101820206942fb80fb0ec610b4086800c82030234106818906260694216800d222e111c066855f0cda13547aa408d8b6e020c53e808d014f007c54180b50bc60faa046d16b1505020e0d283df011a020c551408d834a0234080801e811b029c01080830119029e084801f014e020c006912506c6013c52b817d148504361728a56814f029c084c1a5020307a407d859d0106003402b83c52242157c336820d019a003426a8f7481f7102c0d287b50f5e07ec0fc81e9017e1994890855f0cda01ba053c083003e023653b8769087600342408286810700340a88083011a029c51a8fc3110a28c2053c42b0349023604181a5011a10ac050408d83820692041c0b507d6115c0a8800d0c52020c00f82490b2e0ed441087ff0b662214523408382a20834041803908ae11840d2864103fe00348a091e31e96111c5388a510abe0dbc05381bb009d00e605a83eb034a07a4075400d801a29bc5438151153d0036080801f153e10f407d8a3b04020694320842d016a4dac53d83eb144e0dbc22b81a10c7618ac54384610932478c7a58779088e2a6c527855f0ed216340b287c111b62384472885b113205142e2886f10b244e41e185c7011a0afc1ca862500720032080c0fb1476069454f842d016a29ec1f5863b01264dac51340fb953e03ec00f81a50c863d2c05a8a9b0bc6044a07dca8701f62a7a07ec1b3003d03ee07d82d1149d03ee0d2846d0296289c0ff8443100a29ec85d80d3150e147c8b5871514de0dbc21c81b114bd03e6028801e81db16bc9a240e59eae)))) (q (q (ReplayFast.packedGroup 6 0x6a4008401d802607e40274011868202d406281830002001433284bf003a004402c86e70f46083c21085dd031a00fa02cc001002607e402c405d816a46640e1405980fa01e2027c07d009d015603e811c805701f4015402982ce00a2029c07d0201014603e8118800f001c0144003800600a2026c07b0051012e03e8112809301f4039404780fa01da01ec0a3005100e603e80cc806f05242b5403182921872017c24b005100b63808260805301f40098a8f00fa004c04b8a8900fa00e2013c145005d00860a283108033100c0cc400f801e027a00bc75901d9005603e814a801b01f402f806f0019004e00981830001004e0a48157030605240368087001e006401381890d9e1114010807d22f204540a4807d0026003c8c986e7010e02d401480c5002e006c016801500f6152c03f4029829202d4009800f2326021c0248363018a0524043801b005200b2013c0c700d9006603680c5029201f40028087004e016c2a6927f0162028402880188027003c021814900261e5c3d7878102ee00c40a2818f035616440bd812f018a152c33688c48063052400780870026014c0814013818a004c0a4807d010e1e0406640138f02004a016c14900fa021c0794013829200b4009806d2332021c336803101d20392018c07d010100b60a48087001e064c0b1802102c100a603d8082802701b40638149001e0b7404380bd011a4182002c00100ea0f143da4001800200b4034803700fa00c40098001005a103400f80f1022602d402c805b000a00a40258084800b016c2509231000a05f402e403180fa103400f80f102920004016805900b60ffc043803101120134089807b008e1f5c02a803c808f00a49d0847a806301f4032401380fa0004016805900b6004c0078047003e03c40188065875e0614089403180fa004c0238149010e003c00f8245005a0004018404780fa004c007813902b606b2009c0370292461c009801f0162055c63b4013805a000402d8047012a02240b9807d002601c2023c001005a00dc032809b081a016c0498047058a113c180404780fa03bc07a85510a8e016c02c80470132107c0c3866d0165026e03e8065006e03bc07a8547000200b402c805b081a0d5c04980470132107c0c3817c8133087c0b8849c812b052418a926e812703dc02ec07d01f201c2018c07100ba0222016c031005a019620680370077019400f4031818a0004013802d01fa0fa2016c07d00620004053802701261034016801f012a0f143eb80170b6a00ea04ac1450222486a016c0310059024e0c580318236024c01881350175024e01887a5081a00dc00f8409016a05b40474031829a021c00087ab097600dc201840d081200c404986ab0261024e01b801f016a065c047c0b118ed00c699581890062051416681aa81170024020c07d001e069a000c40d0002022c02140018dce10240a480c5003e00040ab80b102be010463b408b80fa045403e84090349000615782ad000102160d484a280db003c021406580fa0452030c6cd01b1016603080c300b1018666180e71cb5016606f8cba80a309341248a28809f0144032402d8272053409f4029828a023a00dc06b003631cc01480b5022600b42f1809718d900b600d8c73005a13145da402d803e00a4006811f003631cc5b480b50226461c60b840d0115006e0a1801b005a003c00f8bcb02c602c4646401b801e007c014800d049a00b408f856d1702013c621845310321ff402c8c5d00360fd4007801f001a093403082df10660d2c4638c2680c32e04006808118060d4c08440598052003412683e3032a006c0f8404f801e007c014800d049a15b4027863b0226050c03d805318ba14d461383510251014e429845b026e0a94029404f87fe2e04007801f005200341268059011a214c64684f11026207c087804e80b3007c014800d049a08a462e8457058e065433d8c8d02aa06440e18126805b003c00f811f005200342b69357015a466405a8779022600b41d6813d02de016431d8885081201849708551009e035404281ef1f01018605a81130c764664030862b0bc601b413c8093181e097462c406d819a19b4036830b1ead01865b0818116ad0166007801f233202d409e80ad075a221433680cd016e045c7ab402da6ae154493f401b828601ea009c00f02960572007c183018a003c20587b30f6a07ec0fc80db0cca016a007c02d001e102c035807d22821ebc0fd814b03064cac0048363018a19b400d8059016e49fc2a887290121003e8a0806b0052052c04a800f08b6333c1f981fb03f2051c3d191e3030616dc2fb816504360024413835d002603140a580fb0cda03740b4400f812a003c03580290296102c3d1816503f607e40a381830266032c89082970392064c3368060812b01ac276840b018a0092016c02d09d601aa016c6cd001e17a4149400f8a4e026c0c1807d02b2102c0359141025a056c0918139014a003c01680950a9a174c3d79121009e026400d809d016e035406740958136056c09c818302b2102c091812d00fa0024890866d013a006a016d3690846054c0ad860300d60304083812d2282102c04d815903f605ac0bc81330f4600b42a5882e805b1e8c417854d0d9a0254117802c814b056c09c80b5025a01f4079409b881607e40fd80c50136060c3d987d70255026e0fc81b5026a) (ReplayFast.packedGroup 3 0x6400e827303f5000e00580031062152c0354003801200540058041002a031400080130f5e1d8c5b88003036232a2004c00100161ecc37386e300c61ebc0628013003e01ac026802b0012150c2a58831011e051401080610062005c0224009818a007c005801300a2017402a80088017031400581a90009002e08f8001018a004c008805b0dce1e8c00d8023016a46648c3878703ae083c13e804b0a02108404880370bba034c02480470636002c014803d168a2d745a9806703420c6481180e32041008e008811f00262dc45de802f0011002e0058035004500460088151002619940008145011e07e40214011823e)) (q (ReplayFast.packedGroup 2 0xb47ba4001818a004c0018207030600240d9800100a6002e058801e800300040628021004d00260d48013009600240758c768013000406280d107b61e1c13e80330dce0d7c002805a8007060c062800100161ecc01280010016002400a8003011600543d986e30dce1ebc05a91991062012c38c827d0356) (q (ReplayFast.packedGroup 1 0x6c075800f17e22dac0038c770336461c60c4005818a00ec001c183002602d463b80c50016004c05a8183018a001400a800d0072006c3368c7700ae) (ReplayFast.packedGroup 0 0x35200040c180130006012c0628005002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33775 : (runProg 6 (evenMask 217) (s33775,get4 s33775 0) p33775).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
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
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [12] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 53] [12] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h44 h56 h62 h64 h68 h80 h84 h103 h108 h124 h126
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u128 := (R u64 Z3264 64)
  have u63 := (R u64 (R u62 (R u56 Z3266 56) 62) 64)
  have u48 := (R u64 (R u62 (R u56 Z3278 56) 62) 64)
  have u32 := (R u64 (R u62 (R u56 Z3279 56) 62) 64)
  have good : Claims4 f s33775 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3401,Z7278,(R u1 Z3 1)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4733,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u84 Z1453 84),(R Z5476 u48 48),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u109 Z2313 109),Z6458,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R Z164 u20 20),Z3642,(R Z7450 u80 80),(R Z164 u20 20)⟩,⟨Z934,(R Z4844 u48 48),Z934,Z934⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5760 u63 63),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2518 113),Z6656,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z356,Z4011,Z7706,Z356⟩,⟨Z1143,(R Z5001 u63 63),Z1143,Z1143⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6088,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u56 Z2750 56),(R Z6797 u68 68),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z503,Z4347,Z503,Z503⟩,⟨Z1310,(R Z5164 u63 63),Z1310,Z1310⟩,⟨(R u103 Z2065 103),Z6260,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R (R Z3022 u60 60) u63 63),Z7057,(R (R Z3022 u60 60) u63 63),(R (R Z3022 u60 60) u63 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3462,Z7322,(R u65 Z27 65)⟩,⟨(R Z719 u80 80),Z4755,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1489 93),(R Z5546 u48 48),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2334 45),Z6496,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z261,Z3732,Z7501,Z261⟩,⟨(R u84 Z1019 84),Z4883,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1759,(R Z5962 u68 68),Z1759,Z1759⟩,⟨(R u113 Z2551 113),Z6694,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z372,Z4084,Z7789,Z372⟩,⟨Z1169,(R Z5046 u63 63),Z1169,Z1169⟩,⟨Z1951,Z6136,Z1951,Z1951⟩,⟨Z2831,(R Z6831 u68 68),Z2831,Z2831⟩⟩,⟨⟨Z531,(R Z4426 u32 32),Z531,Z531⟩,⟨Z1353,(R Z5230 u48 48),Z1353,Z1353⟩,⟨(R u44 Z2150 44),(R Z6306 u80 80),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z3051,Z7102,Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3527,Z7385,(R u1 Z45 1)⟩,⟨(R Z772 u80 80),(R Z4779 u48 48),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5619,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u109 Z2411 109),Z6540,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z290,Z3829,Z7544,Z290⟩,⟨(R u29 Z1056 29),(R Z4920 u63 63),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1818,(R Z6000 u68 68),Z1818,Z1818⟩,⟨(R u49 Z2588 49),(R Z6734 u68 68),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u1 Z408 1),Z4142,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1196,(R Z5097 u48 48),Z1196,Z1196⟩,⟨Z1976,Z6182,Z1976,Z1976⟩,⟨(R u64 (R u56 Z2854 56) 64),(R Z6869 u68 68),(R u64 (R u56 Z2854 56) 64),(R u64 (R u56 Z2854 56) 64)⟩⟩,⟨⟨Z560,(R Z4519 u32 32),Z560,Z560⟩,⟨Z1383,Z5270,Z1383,Z1383⟩,⟨(R u44 Z2198 44),Z6366,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u62 (R Z3183 u61 61) 62),Z7158,(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3577,(R Z7425 u80 80),(R u1 Z102 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4819,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1583 93),(R Z5697 u63 63),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2493 49),Z6584,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R Z325 u39 39),Z3876,Z7646,(R Z325 u39 39)⟩,⟨Z1118,(R Z4965 u63 63),Z1118,Z1118⟩,⟨(R u44 Z1836 44),Z6050,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R (R Z2652 u20 20) u60 60),(R Z6767 u68 68),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z475,Z4202,Z475,Z475⟩,⟨Z1235,Z5129,Z1235,Z1235⟩,⟨(R u103 Z2024 103),Z6218,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2942,(R Z6941 u80 80),Z2942,Z2942⟩⟩,⟨⟨(R u44 Z578 44),Z4568,(R u44 Z578 44),(R u44 Z578 44)⟩,⟨Z1413,Z5433,Z1413,Z1413⟩,⟨(R u44 Z2244 44),Z6416,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3335,(R Z7193 u80 80),Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3417,(R Z7295 u80 80),(R u1 Z9 1)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4738,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u124 (R u84 Z1457 84) 124),(R Z5516 u48 48),(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R u109 Z2317 109),Z6470,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3649,(R Z7457 u80 80),(R u1 Z195 1)⟩,⟨(R Z957 u20 20),(R Z4852 u32 32),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5778 u63 63),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2523 49),Z6664,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z360,(R Z4046 u63 63),Z7736,Z360⟩,⟨Z1147,(R Z5006 u32 32),Z1147,Z1147⟩,⟨Z1928,Z6102,Z1928,Z1928⟩,⟨(R (R Z2781 u120 120) u126 126),(R Z6808 u68 68),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨Z508,(R Z4352 u48 48),Z508,Z508⟩,⟨Z1318,(R Z5182 u63 63),Z1318,Z1318⟩,⟨Z2074,Z6274,Z2074,Z2074⟩,⟨(R u124 Z3028 124),(R Z7071 u80 80),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3471,Z7333,(R u65 Z31 65)⟩,⟨Z724,Z4761,Z724,Z724⟩,⟨(R u93 Z1493 93),(R Z5571 u63 63),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2338 45),Z6510,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z268,Z3739,Z7506,Z268⟩,⟨(R u84 Z1026 84),(R (R Z4897 u48 48) u63 63),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1763,(R Z5974 u68 68),Z1763,Z1763⟩,⟨(R u113 Z2555 113),(R Z6714 u68 68),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z378,Z4096,Z7834,Z378⟩,⟨Z1173,(R Z5062 u32 32),Z1173,Z1173⟩,⟨Z1961,Z6148,Z1961,Z1961⟩,⟨(R u64 (R u56 Z2842 56) 64),(R Z6842 u68 68),(R u64 (R u56 Z2842 56) 64),(R u64 (R u56 Z2842 56) 64)⟩⟩,⟨⟨Z537,Z4442,Z537,Z537⟩,⟨Z1357,Z5241,Z1357,Z1357⟩,⟨Z2161,(R Z6316 u80 80),Z2161,Z2161⟩,⟨(R u124 Z3093 124),Z7113,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3536,(R Z7400 u80 80),(R u65 Z69 65)⟩,⟨Z778,Z4801,Z778,Z778⟩,⟨(R u93 Z1529 93),(R (R Z5646 u48 48) u63 63),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2421 109),Z6552,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z295,Z3850,Z7570,Z295⟩,⟨(R u93 Z1077 93),Z4927,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u44 Z1823 44),(R Z6012 u68 68),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u113 Z2602 113),(R Z6740 u68 68),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4151,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1200,Z5106,Z1200,Z1200⟩,⟨(R u103 Z2008 103),Z6188,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u64 (R u56 Z2858 56) 64),(R Z6875 u68 68),(R u64 (R u56 Z2858 56) 64),(R u64 (R u56 Z2858 56) 64)⟩⟩,⟨⟨Z564,(R Z4530 u32 32),Z564,Z564⟩,⟨Z1394,Z5279,Z1394,Z1394⟩,⟨Z2229,Z6378,Z2229,Z2229⟩,⟨(R Z3259 u128 128),Z7175,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3589,(R Z7430 u80 80),(R u65 Z126 65)⟩,⟨Z901,Z4826,Z901,Z901⟩,⟨(R u93 Z1593 93),(R (R Z5712 u32 32) u48 48),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2505 49),Z6592,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u103 Z336 103),Z3881,Z7650,(R u103 Z336 103)⟩,⟨Z1124,(R Z4978 u63 63),Z1124,Z1124⟩,⟨Z1847,Z6058,Z1847,Z1847⟩,⟨(R u124 (R u84 Z2674 84) 124),(R Z6774 u68 68),(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨Z486,Z4215,Z486,Z486⟩,⟨(R u84 Z1244 84),(R Z5139 u32 32),(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨(R u103 Z2028 103),(R Z6234 u80 80),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u62 Z2965 62),Z6959,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z582,Z4595,Z582,Z582⟩,⟨(R (R (R Z1439 u20 20) u32 32) u60 60),Z5444,(R (R (R Z1439 u20 20) u32 32) u60 60),(R (R (R Z1439 u20 20) u32 32) u60 60)⟩,⟨(R (R u44 Z2264 44) u48 48),Z6428,(R (R u44 Z2264 44) u48 48),(R (R u44 Z2264 44) u48 48)⟩,⟨Z3353,(R Z7199 u80 80),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3433,(R Z7301 u80 80),(R u65 Z19 65)⟩,⟨Z688,Z4742,Z688,Z688⟩,⟨(R u29 Z1474 29),Z5526,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2321 109),Z6476,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3677,(R Z7464 u80 80),(R u65 Z227 65)⟩,⟨(R u84 Z967 84),Z4859,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1734,(R (R Z5810 u48 48) u63 63),Z1734,Z1734⟩,⟨(R u49 Z2527 49),Z6676,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z364,Z4054,Z7743,Z364⟩,⟨Z1154,Z5015,Z1154,Z1154⟩,⟨Z1939,Z6114,Z1939,Z1939⟩,⟨(R Z2785 u126 126),(R Z6821 u68 68),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z512,Z4381,Z512,Z512⟩,⟨Z1327,Z5213,Z1327,Z1327⟩,⟨(R u109 Z2110 109),Z6284,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z3032 124),(R Z7076 u80 80),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3495,Z7339,(R u1 Z36 1)⟩,⟨Z741,Z4769,Z741,Z741⟩,⟨(R u93 Z1497 93),Z5588,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2359 109),Z6518,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z277,Z3767,Z7510,Z277⟩,⟨(R u84 (R Z1036 u68 68) 84),Z4908,(R u84 (R Z1036 u68 68) 84),(R u84 (R Z1036 u68 68) 84)⟩,⟨(R Z1788 u39 39),(R Z5984 u68 68),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2574,(R Z6720 u68 68),Z2574,Z2574⟩⟩,⟨⟨Z389,(R Z4104 u48 48),Z389,Z389⟩,⟨Z1181,Z5067,Z1181,Z1181⟩,⟨Z1967,Z6156,Z1967,Z1967⟩,⟨(R u56 Z2846 56),(R Z6848 u68 68),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z544,Z4475,Z544,Z544⟩,⟨Z1362,(R Z5253 u48 48),Z1362,Z1362⟩,⟨Z2179,(R Z6332 u80 80),Z2179,Z2179⟩,⟨(R u124 (R Z3102 u108 108) 124),Z7123,(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩⟩,⟨⟨⟨Z88,Z3542,(R Z7411 u80 80),Z88⟩,⟨(R Z798 u32 32),Z4806,(R Z798 u32 32),(R Z798 u32 32)⟩,⟨(R Z1552 u126 126),Z5663,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R (R Z2482 u108 108) u128 128),Z6560,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩⟩,⟨⟨Z299,Z3856,Z7597,Z299⟩,⟨Z1101,(R Z4932 u48 48),Z1101,Z1101⟩,⟨Z1828,(R Z6022 u68 68),Z1828,Z1828⟩,⟨(R u113 Z2612 113),(R Z6752 u68 68),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z452 65),Z4162,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u56 Z1211 56),(R Z5114 u63 63),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨(R u103 Z2013 103),Z6196,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2893,Z6896,Z2893,Z2893⟩⟩,⟨⟨Z568,(R (R Z4535 u32 32) u48 48),Z568,Z568⟩,⟨Z1403,(R Z5297 u63 63),Z1403,Z1403⟩,⟨Z2233,Z6394,Z2233,Z2233⟩,⟨Z3317,Z7183,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3595,(R Z7436 u80 80),(R u65 Z130 65)⟩,⟨(R u84 Z920 84),Z4831,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R Z1653 u80 80),(R (R Z5720 u32 32) u48 48),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2510 113),Z6610,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z343,Z3982,Z7657,Z343⟩,⟨Z1133,Z4985,Z1133,Z1133⟩,⟨(R Z1867 u68 68),Z6066,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u113 Z2713 113),(R (R Z6783 u68 68) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z492,(R Z4251 u63 63),Z492,Z492⟩,⟨(R u29 Z1260 29),(R (R Z5147 u32 32) u63 63),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u56 Z2046 56),Z6244,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u124 Z2986 124),Z6987,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z586,Z4651,Z586,Z586⟩,⟨(R u84 Z1444 84),(R Z5457 u32 32),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R (R (R u44 Z2268 44) u48 48) u60 60),Z6436,(R (R (R u44 Z2268 44) u48 48) u60 60),(R (R (R u44 Z2268 44) u48 48) u60 60)⟩,⟨Z3373,Z7211,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3455,(R Z7305 u80 80),(R u65 Z23 65)⟩,⟨Z696,(R Z4750 u63 63),Z696,Z696⟩,⟨(R u93 Z1485 93),(R Z5535 u32 32),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2325 109),Z6484,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z250,Z3716,(R Z7481 u80 80),Z250⟩,⟨(R u84 Z972 84),(R Z4867 u63 63),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1751,(R (R Z5856 u48 48) u63 63),Z1751,Z1751⟩,⟨(R u49 Z2531 49),Z6682,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z368,Z4074,Z7761,Z368⟩,⟨Z1161,(R Z5028 u63 63),Z1161,Z1161⟩,⟨Z1946,Z6126,Z1946,Z1946⟩,⟨(R u103 Z2827 103),(R Z6826 u68 68),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z522,(R Z4402 u48 48),Z522,Z522⟩,⟨Z1343,Z5222,Z1343,Z1343⟩,⟨(R u109 Z2122 109),(R Z6300 u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3037,Z7083,Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3501,Z7371,(R u1 Z41 1)⟩,⟨Z748,Z4774,Z748,Z748⟩,⟨(R u29 Z1505 29),Z5610,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2382,Z6528,Z2382,Z2382⟩⟩,⟨⟨Z286,Z3797,Z7540,Z286⟩,⟨(R u84 (R Z1040 u68 68) 84),Z4912,(R u84 (R Z1040 u68 68) 84),(R u84 (R Z1040 u68 68) 84)⟩,⟨(R u103 Z1798 103),(R Z5992 u68 68),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2578 49),(R Z6725 u68 68),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z402 u68 68),Z4130,(R Z402 u68 68),(R Z402 u68 68)⟩,⟨Z1190,Z5092,Z1190,Z1190⟩,⟨Z1972,Z6172,Z1972,Z1972⟩,⟨(R u56 Z2850 56),(R Z6853 u68 68),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z551,(R Z4514 u32 32),Z551,Z551⟩,⟨Z1370,(R Z5262 u32 32),Z1370,Z1370⟩,⟨(R Z2184 u108 108),Z6354,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7146,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3566,(R Z7415 u80 80),(R u1 Z92 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4813,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1567 29),Z5673,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R (R Z2486 u80 80) u108 108) u128 128),Z6572,(R (R (R Z2486 u80 80) u108 108) u128 128),(R (R (R Z2486 u80 80) u108 108) u128 128)⟩⟩,⟨⟨Z317,Z3868,Z7638,Z317⟩,⟨Z1112,Z4956,Z1112,Z1112⟩,⟨(R u44 Z1832 44),Z6036,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u113 Z2616 113),(R Z6758 u68 68),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z466,(R Z4170 u48 48),Z466,Z466⟩,⟨Z1229,Z5121,Z1229,Z1229⟩,⟨(R u103 Z2020 103),Z6210,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u113 Z2927 113),(R Z6932 u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z573,Z4553,Z573,Z573⟩,⟨Z1409,(R Z5420 u32 32),Z1409,Z1409⟩,⟨(R Z2238 u108 108),Z6408,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3321,(R Z7189 u80 80),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z150,Z3632,(R Z7442 u80 80),Z150⟩,⟨(R u84 Z924 84),Z4839,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R (R Z1657 u80 80) u128 128),(R (R Z5738 u32 32) u48 48),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u113 Z2514 113),Z6618,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z347,Z3994,Z7673,Z347⟩,⟨Z1137,Z4992,Z1137,Z1137⟩,⟨Z1871,Z6080,Z1871,Z1871⟩,⟨Z2734,(R (R Z6788 u68 68) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z499,(R Z4328 u32 32),Z499,Z499⟩,⟨(R u93 Z1292 93),(R Z5152 u48 48),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 Z2058 103),Z6252,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2999,Z7011,Z2999,Z2999⟩⟩,⟨⟨(R (R (R Z616 u68 68) u80 80) u108 108),(R Z4671 u63 63),(R (R (R Z616 u68 68) u80 80) u108 108),(R (R (R Z616 u68 68) u80 80) u108 108)⟩,⟨(R u124 (R u84 Z1448 84) 124),(R Z5468 u48 48),(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R u45 Z2302 45),Z6450,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3392,Z7232,Z3392,Z3392⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3405,Z7285,(R u1 Z4 1)⟩,⟨(R u45 (R u29 Z637 29) 45),Z4734,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u124 (R u84 Z1454 84) 124),(R Z5480 u63 63),(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R u109 Z2314 109),Z6460,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R Z165 u20 20),Z3644,(R Z7453 u80 80),(R Z165 u20 20)⟩,⟨Z936,(R Z4848 u63 63),Z936,Z936⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5768,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2519 113),Z6658,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z357,Z4012,Z7725,Z357⟩,⟨Z1144,(R Z5002 u32 32),Z1144,Z1144⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6092,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u62 Z2754 62),(R Z6798 u68 68),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z504,(R Z4349 u48 48),Z504,Z504⟩,⟨Z1315,Z5172,Z1315,Z1315⟩,⟨Z2067,Z6262,Z2067,Z2067⟩,⟨(R Z3023 u60 60),(R Z7068 u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3463,Z7323,(R u65 Z28 65)⟩,⟨(R Z720 u80 80),(R Z4757 u32 32),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1490 93),(R Z5550 u63 63),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6498,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩⟩,⟨⟨Z262,Z3733,Z7502,Z262⟩,⟨(R u84 Z1020 84),(R Z4888 u63 63),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1760,(R Z5966 u68 68),Z1760,Z1760⟩,⟨(R u113 Z2552 113),Z6696,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z373,Z4086,Z7803,Z373⟩,⟨Z1170,(R (R Z5050 u48 48) u63 63),Z1170,Z1170⟩,⟨Z1954,Z6138,Z1954,Z1954⟩,⟨(R u103 Z2833 103),(R Z6834 u68 68),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z533,Z4431,Z533,Z533⟩,⟨Z1354,(R Z5234 u63 63),Z1354,Z1354⟩,⟨(R u44 Z2151 44),(R Z6308 u80 80),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u124 Z3080 124),Z7107,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3528,Z7390,(R u65 Z66 65)⟩,⟨(R Z773 u80 80),(R Z4783 u63 63),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u62 (R u29 Z1510 29) 62),(R Z5624 u63 63),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u109 Z2412 109),Z6546,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z292,Z3830,Z7552,Z292⟩,⟨(R u29 Z1057 29),Z4924,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u44 Z1820 44),(R Z6006 u68 68),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u49 Z2589 49),(R Z6736 u68 68),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4146 u32 32),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1197,(R Z5101 u63 63),Z1197,Z1197⟩,⟨(R u103 Z2004 103),Z6184,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u64 (R u56 Z2855 56) 64),(R Z6870 u68 68),(R u64 (R u56 Z2855 56) 64),(R u64 (R u56 Z2855 56) 64)⟩⟩,⟨⟨Z561,(R Z4520 u32 32),Z561,Z561⟩,⟨Z1386,Z5271,Z1386,Z1386⟩,⟨(R u44 Z2199 44),Z6368,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z3254,Z7165,Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3581,(R Z7426 u80 80),(R u1 Z103 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4820,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1590 93),(R (R Z5701 u48 48) u63 63),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2494 49),Z6586,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u103 Z330 103),Z3877,Z7647,(R u103 Z330 103)⟩,⟨Z1119,(R Z4968 u32 32),Z1119,Z1119⟩,⟨Z1837,Z6052,Z1837,Z1837⟩,⟨(R u124 (R u84 Z2663 84) 124),(R Z6768 u68 68),(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨Z476,Z4206,Z476,Z476⟩,⟨(R u84 Z1238 84),Z5132,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u103 Z2025 103),Z6220,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2946,Z6947,Z2946,Z2946⟩⟩,⟨⟨Z579,(R Z4587 u63 63),Z579,Z579⟩,⟨Z1416,Z5434,Z1416,Z1416⟩,⟨(R u44 Z2246 44),Z6418,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3337,(R Z7196 u80 80),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3422,(R Z7296 u80 80),(R u1 Z10 1)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4739,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u124 Z1458 124),(R Z5520 u63 63),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2318 109),Z6472,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨(R u1 Z206 1),Z3651,(R Z7459 u80 80),(R u1 Z206 1)⟩,⟨(R Z959 u20 20),(R Z4853 u32 32),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5782 u48 48) u63 63),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2524 49),Z6666,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z361,(R Z4047 u63 63),Z7737,Z361⟩,⟨Z1148,(R (R Z5007 u32 32) u48 48),Z1148,Z1148⟩,⟨Z1931,Z6104,Z1931,Z1931⟩,⟨(R (R Z2782 u120 120) u126 126),(R Z6809 u68 68),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z509,(R Z4366 u63 63),Z509,Z509⟩,⟨Z1321,(R (R Z5186 u48 48) u63 63),Z1321,Z1321⟩,⟨(R Z2082 u120 120),Z6276,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u124 Z3029 124),(R Z7072 u80 80),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3488,Z7335,(R u65 Z32 65)⟩,⟨Z729,Z4762,Z729,Z729⟩,⟨(R u93 Z1494 93),(R Z5572 u48 48),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6512,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩⟩,⟨⟨Z270,Z3741,Z7507,Z270⟩,⟨(R u84 Z1028 84),Z4904,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1765,(R Z5978 u68 68),Z1765,Z1765⟩,⟨(R u113 Z2556 113),(R (R Z6716 u68 68) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z379,Z4098,Z7835,Z379⟩,⟨Z1177,Z5063,Z1177,Z1177⟩,⟨Z1962,Z6150,Z1962,Z1962⟩,⟨(R u56 Z2843 56),(R Z6843 u68 68),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z539,Z4447,Z539,Z539⟩,⟨Z1358,(R Z5242 u48 48),Z1358,Z1358⟩,⟨Z2170,(R Z6326 u80 80),Z2170,Z2170⟩,⟨(R (R u124 (R Z3099 u108 108) 124) u128 128),Z7114,(R (R u124 (R Z3099 u108 108) 124) u128 128),(R (R u124 (R Z3099 u108 108) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3538,(R Z7402 u80 80),(R u65 Z70 65)⟩,⟨Z779,(R Z4802 u32 32),Z779,Z779⟩,⟨(R u93 Z1531 93),(R Z5653 u32 32),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6554,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨Z296,Z3852,Z7572,Z296⟩,⟨(R u93 Z1088 93),Z4928,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1825,(R Z6014 u68 68),Z1825,Z1825⟩,⟨(R u113 Z2603 113),(R Z6743 u68 68),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4152,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1201,Z5108,Z1201,Z1201⟩,⟨(R u103 Z2009 103),Z6190,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u56 Z2859 56),(R Z6876 u68 68),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z565,(R Z4531 u32 32),Z565,Z565⟩,⟨Z1396,(R Z5284 u63 63),Z1396,Z1396⟩,⟨Z2230,Z6382,Z2230,Z2230⟩,⟨(R Z3260 u128 128),Z7176,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3591,(R Z7432 u80 80),(R u65 Z127 65)⟩,⟨(R Z904 u20 20),(R Z4827 u32 32),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u93 Z1594 93),(R (R Z5716 u32 32) u63 63),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2506 113),Z6596,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z340,Z3974,Z7652,Z340⟩,⟨Z1125,Z4979,Z1125,Z1125⟩,⟨Z1850,Z6060,Z1850,Z1850⟩,⟨Z2681,(R (R Z6779 u68 68) u80 80),Z2681,Z2681⟩⟩,⟨⟨Z488,Z4227,Z488,Z488⟩,⟨(R Z1251 u120 120),(R Z5141 u32 32),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u103 Z2029 103),Z6238,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R Z2970 u60 60),Z6966,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u44 Z583 44),Z4599,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1440,(R Z5449 u48 48),Z1440,Z1440⟩,⟨(R (R (R u44 Z2265 44) u48 48) u60 60),Z6430,(R (R (R u44 Z2265 44) u48 48) u60 60),(R (R (R u44 Z2265 44) u48 48) u60 60)⟩,⟨Z3355,Z7202,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3451,(R Z7302 u80 80),(R u65 Z20 65)⟩,⟨Z693,Z4744,Z693,Z693⟩,⟨(R u29 Z1477 29),(R Z5527 u48 48),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2322 109),Z6478,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3691,(R Z7474 u80 80),(R u65 Z232 65)⟩,⟨(R u84 Z968 84),Z4861,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1735,(R Z5838 u48 48),Z1735,Z1735⟩,⟨(R u49 Z2528 49),Z6678,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z365,Z4062,Z7754,Z365⟩,⟨Z1155,(R Z5016 u48 48),Z1155,Z1155⟩,⟨Z1940,Z6118,Z1940,Z1940⟩,⟨(R (R Z2786 u120 120) u126 126),(R Z6823 u68 68),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨Z516,Z4382,Z516,Z516⟩,⟨Z1330,Z5215,Z1330,Z1330⟩,⟨(R u109 Z2115 109),Z6288,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z3033 124),(R Z7077 u80 80),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3496,Z7345,(R u1 Z37 1)⟩,⟨Z742,Z4770,Z742,Z742⟩,⟨(R u93 Z1498 93),(R Z5593 u48 48),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2360 109),Z6520,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z281,Z3773,Z7514,Z281⟩,⟨(R u84 Z1037 84),Z4909,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1789,(R Z5986 u68 68),Z1789,Z1789⟩,⟨Z2575,(R Z6721 u68 68),Z2575,Z2575⟩⟩,⟨⟨Z395,(R Z4118 u63 63),Z395,Z395⟩,⟨Z1182,(R Z5068 u48 48),Z1182,Z1182⟩,⟨Z1968,Z6158,Z1968,Z1968⟩,⟨(R u56 Z2847 56),(R Z6850 u68 68),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z545,(R Z4494 u48 48),Z545,Z545⟩,⟨Z1364,(R Z5258 u32 32),Z1364,Z1364⟩,⟨Z2180,(R Z6334 u80 80),Z2180,Z2180⟩,⟨(R (R u124 (R Z3103 u108 108) 124) u128 128),Z7128,(R (R u124 (R Z3103 u108 108) 124) u128 128),(R (R u124 (R Z3103 u108 108) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3547,(R Z7412 u80 80),(R u1 Z89 1)⟩,⟨(R Z799 u48 48),Z4807,(R Z799 u48 48),(R Z799 u48 48)⟩,⟨Z1553,Z5665,Z1553,Z1553⟩,⟨(R (R Z2483 u80 80) u108 108),Z6562,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨Z300,Z3857,Z7618,Z300⟩,⟨Z1107,(R Z4936 u63 63),Z1107,Z1107⟩,⟨(R u44 Z1829 44),(R Z6024 u68 68),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u113 Z2613 113),(R Z6753 u68 68),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z455,Z4163,Z455,Z455⟩,⟨(R u56 Z1217 56),(R Z5116 u32 32),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R u103 Z2015 103),Z6198,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u49 Z2895 49),(R Z6902 u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u44 Z569 44),(R (R Z4536 u32 32) u48 48),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨Z1406,(R Z5298 u48 48),Z1406,Z1406⟩,⟨Z2235,Z6402,Z2235,Z2235⟩,⟨Z3318,Z7185,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3596,(R Z7438 u80 80),(R Z139 u68 68)⟩,⟨(R u84 Z921 84),Z4832,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R Z1654 u128 128),(R (R Z5724 u32 32) u63 63),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u113 Z2511 113),Z6612,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u103 Z344 103),Z3990,Z7661,(R u103 Z344 103)⟩,⟨Z1134,(R Z4986 u48 48),Z1134,Z1134⟩,⟨(R (R Z1868 u68 68) u108 108),Z6070,(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨(R u113 Z2714 113),(R (R Z6784 u68 68) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z496,Z4314,Z496,Z496⟩,⟨(R u93 Z1281 93),Z5148,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u56 Z2049 56),Z6246,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u124 Z2987 124),Z6992,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z594,(R Z4654 u48 48),Z594,Z594⟩,⟨Z1445,(R (R Z5459 u32 32) u48 48),Z1445,Z1445⟩,⟨(R u45 Z2297 45),Z6440,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3375,Z7224,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3456,Z7308,(R u65 Z24 65)⟩,⟨Z714,Z4751,Z714,Z714⟩,⟨(R u93 Z1486 93),(R Z5536 u32 32),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2326 109),Z6486,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z255,Z3725,Z7489,Z255⟩,⟨Z988,Z4869,Z988,Z988⟩,⟨Z1752,(R Z5954 u68 68),Z1752,Z1752⟩,⟨(R u49 Z2532 49),Z6684,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z369,(R Z4078 u32 32),Z7770,Z369⟩,⟨Z1165,(R Z5037 u48 48),Z1165,Z1165⟩,⟨Z1947,Z6128,Z1947,Z1947⟩,⟨Z2828,(R Z6827 u68 68),Z2828,Z2828⟩⟩,⟨⟨Z524,(R Z4404 u48 48),Z524,Z524⟩,⟨Z1347,Z5225,Z1347,Z1347⟩,⟨Z2133,(R Z6302 u80 80),Z2133,Z2133⟩,⟨Z3038,Z7087,Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3503,Z7372,(R u1 Z42 1)⟩,⟨Z750,Z4775,Z750,Z750⟩,⟨(R u29 Z1506 29),(R Z5612 u48 48),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2395 45),Z6534,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z287,Z3799,Z7541,Z287⟩,⟨(R u84 (R Z1041 u68 68) 84),Z4914,(R u84 (R Z1041 u68 68) 84),(R u84 (R Z1041 u68 68) 84)⟩,⟨(R u103 Z1808 103),(R Z5994 u68 68),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2579 49),(R Z6726 u68 68),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R (R Z404 u68 68) u80 80),Z4132,(R (R Z404 u68 68) u80 80),(R (R Z404 u68 68) u80 80)⟩,⟨Z1192,Z5093,Z1192,Z1192⟩,⟨Z1973,(R Z6174 u80 80),Z1973,Z1973⟩,⟨(R u64 (R u56 Z2851 56) 64),(R Z6854 u68 68),(R u64 (R u56 Z2851 56) 64),(R u64 (R u56 Z2851 56) 64)⟩⟩,⟨⟨Z556,(R Z4515 u32 32),Z556,Z556⟩,⟨Z1374,(R (R Z5263 u32 32) u48 48),Z1374,Z1374⟩,⟨(R Z2185 u108 108),Z6356,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7147,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3572,(R Z7418 u80 80),(R u1 Z99 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4814,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1580 93),Z5674,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R (R Z2487 u80 80) u108 108) u128 128),Z6578,(R (R (R Z2487 u80 80) u108 108) u128 128),(R (R (R Z2487 u80 80) u108 108) u128 128)⟩⟩,⟨⟨Z321,Z3873,Z7641,Z321⟩,⟨Z1113,Z4957,Z1113,Z1113⟩,⟨(R u44 Z1833 44),Z6038,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u113 Z2617 113),(R Z6759 u68 68),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z469,(R Z4171 u48 48),Z469,Z469⟩,⟨Z1230,(R Z5122 u48 48),Z1230,Z1230⟩,⟨(R u103 Z2021 103),Z6212,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u113 Z2928 113),(R Z6934 u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u44 Z574 44),Z4556,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1410,Z5422,Z1410,Z1410⟩,⟨(R Z2239 u108 108),Z6410,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3324,(R Z7190 u80 80),Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z159,Z3633,(R Z7444 u80 80),Z159⟩,⟨(R u84 Z925 84),Z4840,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R (R Z1658 u80 80) u128 128),(R (R Z5742 u32 32) u63 63),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u113 Z2515 113),Z6620,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z353,(R Z4006 u32 32),Z7679,Z353⟩,⟨Z1138,Z4993,Z1138,Z1138⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6082,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u62 (R u56 Z2745 56) 62),(R (R Z6790 u68 68) u80 80),(R u62 (R u56 Z2745 56) 62),(R u62 (R u56 Z2745 56) 62)⟩⟩,⟨⟨Z500,Z4334,Z500,Z500⟩,⟨(R u93 Z1293 93),(R Z5156 u63 63),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u103 Z2060 103),Z6254,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨Z3015,Z7029,Z3015,Z3015⟩⟩,⟨⟨(R (R (R Z617 u68 68) u80 80) u108 108),(R Z4676 u48 48),(R (R (R Z617 u68 68) u80 80) u108 108),(R (R (R Z617 u68 68) u80 80) u108 108)⟩,⟨(R u84 Z1450 84),(R Z5472 u63 63),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u45 Z2303 45),Z6452,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3393,Z7238,Z3393,Z3393⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3410,(R Z7293 u80 80),(R u1 Z5 1)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4736,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u124 Z1455 124),(R Z5494 u48 48),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2315 109),Z6462,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R Z166 u20 20),Z3645,(R Z7455 u80 80),(R Z166 u20 20)⟩,⟨Z953,(R Z4849 u32 32),Z953,Z953⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5773 u63 63),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2521 113),Z6660,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z358,(R Z4030 u48 48),Z7733,Z358⟩,⟨Z1145,(R Z5003 u32 32),Z1145,Z1145⟩,⟨(R u109 Z1917 109),Z6094,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2770,(R Z6801 u68 68),Z2770,Z2770⟩⟩,⟨⟨Z506,(R Z4350 u48 48),Z506,Z506⟩,⟨Z1316,(R Z5173 u48 48),Z1316,Z1316⟩,⟨Z2069,Z6270,Z2069,Z2069⟩,⟨(R (R Z3024 u60 60) u63 63),(R Z7069 u80 80),(R (R Z3024 u60 60) u63 63),(R (R Z3024 u60 60) u63 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3464,Z7327,(R u65 Z29 65)⟩,⟨(R Z721 u80 80),Z4758,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1491 93),Z5553,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2336 45),Z6500,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z263,Z3735,Z7503,Z263⟩,⟨(R u84 Z1022 84),(R Z4889 u48 48),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1761,(R Z5968 u68 68),Z1761,Z1761⟩,⟨(R u113 Z2553 113),Z6704,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z374,Z4094,Z7810,Z374⟩,⟨Z1171,Z5058,Z1171,Z1171⟩,⟨Z1956,Z6140,Z1956,Z1956⟩,⟨(R Z2835 u120 120),(R Z6839 u68 68),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z534,Z4432,Z534,Z534⟩,⟨Z1355,Z5237,Z1355,Z1355⟩,⟨(R u44 Z2152 44),(R Z6310 u80 80),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u124 Z3082 124),Z7110,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3531,(R Z7398 u80 80),(R u65 Z67 65)⟩,⟨(R Z774 u80 80),Z4799,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1527 93),(R Z5633 u48 48),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6548,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z293,Z3840,Z7553,Z293⟩,⟨(R u93 Z1070 93),Z4925,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1821,(R Z6008 u68 68),Z1821,Z1821⟩,⟨(R u49 Z2590 49),(R Z6738 u68 68),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z429,(R Z4147 u32 32),Z429,Z429⟩,⟨Z1198,(R Z5104 u32 32),Z1198,Z1198⟩,⟨(R u103 Z2006 103),Z6185,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R u56 Z2856 56),(R Z6871 u68 68),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z562,(R Z4526 u32 32),Z562,Z562⟩,⟨Z1390,(R Z5272 u48 48),Z1390,Z1390⟩,⟨Z2209,Z6370,Z2209,Z2209⟩,⟨Z3255,(R Z7173 u80 80),Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3582,(R Z7428 u80 80),(R u1 Z104 1)⟩,⟨Z883,(R Z4821 u48 48),Z883,Z883⟩,⟨(R u93 Z1591 93),(R Z5708 u32 32),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2496 49),Z6588,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u103 Z333 103),Z3878,Z7648,(R u103 Z333 103)⟩,⟨Z1121,Z4973,Z1121,Z1121⟩,⟨(R u44 Z1838 44),Z6054,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u124 Z2668 124),(R Z6770 u68 68),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z478,(R Z4210 u32 32),Z478,Z478⟩,⟨(R u84 Z1239 84),(R Z5133 u48 48),(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨(R u103 Z2026 103),Z6222,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u62 Z2953 62),Z6951,(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨(R u44 Z580 44),(R Z4588 u63 63),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R (R Z1437 u20 20) u60 60),(R Z5438 u48 48),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u44 Z2251 44),Z6420,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3351,(R Z7197 u80 80),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3427,(R Z7298 u80 80),(R u1 Z11 1)⟩,⟨Z671,(R Z4740 u32 32),Z671,Z671⟩,⟨(R u124 (R u84 Z1459 84) 124),Z5522,(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨(R u109 Z2319 109),Z6473,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R u1 Z213 1),Z3672,(R Z7462 u80 80),(R u1 Z213 1)⟩,⟨(R Z960 u20 20),(R (R Z4854 u32 32) u48 48),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1712,(R Z5801 u63 63),Z1712,Z1712⟩,⟨(R u49 Z2525 49),Z6668,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z362,Z4050,Z7738,Z362⟩,⟨Z1149,(R (R Z5011 u32 32) u63 63),Z1149,Z1149⟩,⟨Z1936,(R Z6110 u80 80),Z1936,Z1936⟩,⟨(R Z2783 u120 120),(R Z6819 u68 68),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z510,Z4370,Z510,Z510⟩,⟨Z1322,Z5208,Z1322,Z1322⟩,⟨(R u45 Z2084 45),Z6278,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z3030 124),(R Z7073 u80 80),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3489,Z7337,(R u65 Z34 65)⟩,⟨Z732,(R Z4763 u48 48),Z732,Z732⟩,⟨(R u93 Z1495 93),(R Z5576 u63 63),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2356 109),Z6514,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z275,Z3756,Z7508,Z275⟩,⟨(R u84 Z1030 84),Z4906,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R Z1786 u39 39),(R Z5980 u68 68),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2557 113),(R Z6718 u68 68),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z382,Z4099,Z7844,Z382⟩,⟨Z1178,Z5064,Z1178,Z1178⟩,⟨Z1963,Z6152,Z1963,Z1963⟩,⟨(R u56 Z2844 56),(R Z6844 u68 68),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z541,(R Z4450 u48 48),Z541,Z541⟩,⟨Z1359,Z5249,Z1359,Z1359⟩,⟨Z2171,(R Z6328 u80 80),Z2171,Z2171⟩,⟨(R (R u124 Z3100 124) u128 128),Z7116,(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3539,(R Z7403 u80 80),(R u65 Z71 65)⟩,⟨Z782,Z4803,Z782,Z782⟩,⟨(R u93 Z1532 93),(R Z5657 u32 32),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6556,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z297,Z3854,Z7573,Z297⟩,⟨Z1091,Z4930,Z1091,Z1091⟩,⟨(R u44 Z1826 44),(R Z6016 u68 68),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u113 Z2604 113),(R Z6748 u68 68),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4155,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1204,Z5109,Z1204,Z1204⟩,⟨(R u103 Z2010 103),Z6192,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u64 (R u56 Z2860 56) 64),Z6889,(R u64 (R u56 Z2860 56) 64),(R u64 (R u56 Z2860 56) 64)⟩⟩,⟨⟨Z566,(R (R Z4533 u32 32) u48 48),Z566,Z566⟩,⟨Z1400,Z5292,Z1400,Z1400⟩,⟨Z2231,Z6386,Z2231,Z2231⟩,⟨(R Z3261 u128 128),Z7177,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3593,(R Z7434 u80 80),(R u65 Z128 65)⟩,⟨(R Z906 u20 20),Z4828,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u93 Z1595 93),(R Z5718 u32 32),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2507 113),Z6606,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u103 Z341 103),Z3976,Z7654,(R u103 Z341 103)⟩,⟨Z1127,(R Z4980 u32 32),Z1127,Z1127⟩,⟨Z1856,Z6062,Z1856,Z1856⟩,⟨(R u49 Z2682 49),(R (R Z6781 u68 68) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z489,(R Z4234 u48 48),Z489,Z489⟩,⟨Z1254,(R Z5142 u32 32),Z1254,Z1254⟩,⟨Z2030,Z6240,Z2030,Z2030⟩,⟨(R u124 Z2975 124),Z6971,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u44 Z584 44),(R Z4619 u63 63),(R u44 Z584 44),(R u44 Z584 44)⟩,⟨(R u84 Z1441 84),(R Z5454 u32 32),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R (R u44 Z2266 44) u60 60),Z6432,(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩,⟨Z3357,Z7203,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3452,(R Z7303 u80 80),(R u65 Z21 65)⟩,⟨Z694,Z4745,Z694,Z694⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5532 u32 32),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2323 109),Z6480,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z244,Z3708,(R Z7475 u80 80),Z244⟩,⟨(R u84 Z970 84),Z4862,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1736,(R Z5842 u63 63),Z1736,Z1736⟩,⟨(R u49 Z2529 49),Z6680,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z366,Z4066,Z7759,Z366⟩,⟨Z1158,(R Z5020 u63 63),Z1158,Z1158⟩,⟨Z1943,Z6120,Z1943,Z1943⟩,⟨Z2787,(R Z6824 u68 68),Z2787,Z2787⟩⟩,⟨⟨Z518,Z4383,Z518,Z518⟩,⟨Z1332,Z5216,Z1332,Z1332⟩,⟨(R u109 Z2116 109),(R Z6294 u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z3034 124),(R Z7078 u80 80),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3498,Z7349,(R u1 Z38 1)⟩,⟨Z745,Z4771,Z745,Z745⟩,⟨(R u93 Z1499 93),(R (R Z5603 u32 32) u48 48),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2362 109),Z6524,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z282,Z3793,Z7523,Z282⟩,⟨(R u84 (R Z1038 u68 68) 84),(R Z4910 u32 32),(R u84 (R Z1038 u68 68) 84),(R u84 (R Z1038 u68 68) 84)⟩,⟨(R Z1791 u39 39),(R Z5988 u68 68),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2576 49),(R Z6722 u68 68),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R (R Z400 u68 68) u80 80),(R Z4119 u63 63),(R (R Z400 u68 68) u80 80),(R (R Z400 u68 68) u80 80)⟩,⟨Z1184,Z5088,Z1184,Z1184⟩,⟨Z1969,Z6160,Z1969,Z1969⟩,⟨(R u64 (R u56 Z2848 56) 64),(R Z6851 u68 68),(R u64 (R u56 Z2848 56) 64),(R u64 (R u56 Z2848 56) 64)⟩⟩,⟨⟨Z547,(R Z4496 u48 48),Z547,Z547⟩,⟨Z1368,(R Z5259 u32 32),Z1368,Z1368⟩,⟨Z2182,Z6350,Z2182,Z2182⟩,⟨(R (R u124 (R Z3104 u108 108) 124) u128 128),Z7129,(R (R u124 (R Z3104 u108 108) 124) u128 128),(R (R u124 (R Z3104 u108 108) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3550,(R Z7413 u80 80),(R u1 Z90 1)⟩,⟨(R (R Z802 u32 32) u48 48),(R Z4808 u48 48),(R (R Z802 u32 32) u48 48),(R (R Z802 u32 32) u48 48)⟩,⟨(R u29 Z1564 29),(R Z5667 u48 48),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R (R Z2484 u80 80) u108 108) u128 128),Z6564,(R (R (R Z2484 u80 80) u108 108) u128 128),(R (R (R Z2484 u80 80) u108 108) u128 128)⟩⟩,⟨⟨Z308,Z3861,Z7625,Z308⟩,⟨Z1108,Z4953,Z1108,Z1108⟩,⟨Z1830,Z6030,Z1830,Z1830⟩,⟨(R u113 Z2614 113),(R Z6755 u68 68),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z459,Z4167,Z459,Z459⟩,⟨(R (R Z1222 u20 20) u32 32),Z5117,(R (R Z1222 u20 20) u32 32),(R (R Z1222 u20 20) u32 32)⟩,⟨(R u103 Z2016 103),Z6202,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R Z2916 u61 61),Z6912,(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨Z570,(R (R Z4550 u32 32) u63 63),Z570,Z570⟩,⟨Z1407,(R Z5302 u63 63),Z1407,Z1407⟩,⟨(R Z2236 u108 108),Z6404,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3319,Z7186,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z146,Z3613,(R Z7439 u80 80),Z146⟩,⟨(R u84 Z922 84),(R Z4833 u48 48),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R (R Z1655 u80 80) u128 128),(R (R Z5733 u32 32) u48 48),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u113 Z2512 113),Z6614,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u103 Z345 103),Z3991,Z7662,(R u103 Z345 103)⟩,⟨Z1135,(R Z4990 u63 63),Z1135,Z1135⟩,⟨(R (R Z1869 u68 68) u108 108),Z6072,(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨(R u113 Z2720 113),(R (R Z6785 u68 68) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z497,Z4316,Z497,Z497⟩,⟨(R u93 Z1286 93),Z5150,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R Z2052 u39 39) u48 48),Z6248,(R (R Z2052 u39 39) u48 48),(R (R Z2052 u39 39) u48 48)⟩,⟨(R u124 Z2988 124),Z6996,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R (R (R Z613 u68 68) u80 80) u108 108),(R Z4656 u48 48),(R (R (R Z613 u68 68) u80 80) u108 108),(R (R (R Z613 u68 68) u80 80) u108 108)⟩,⟨(R u124 Z1446 124),Z5464,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u45 Z2299 45),Z6442,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3382,Z7225,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3458,Z7312,(R u65 Z25 65)⟩,⟨Z715,Z4753,Z715,Z715⟩,⟨(R u93 Z1487 93),(R (R Z5537 u32 32) u48 48),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2328 109),Z6488,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z257,Z3726,Z7493,Z257⟩,⟨(R u84 Z1016 84),Z4870,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1756,(R Z5958 u68 68),Z1756,Z1756⟩,⟨(R u113 Z2549 113),Z6690,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z370,(R Z4079 u32 32),Z7782,Z370⟩,⟨Z1166,(R Z5041 u63 63),Z1166,Z1166⟩,⟨Z1948,Z6130,Z1948,Z1948⟩,⟨(R u103 Z2829 103),(R Z6829 u68 68),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z525,(R Z4418 u63 63),Z525,Z525⟩,⟨Z1348,Z5228,Z1348,Z1348⟩,⟨Z2136,(R Z6304 u80 80),Z2136,Z2136⟩,⟨Z3043,Z7095,Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3505,Z7383,(R u1 Z43 1)⟩,⟨Z767,Z4777,Z767,Z767⟩,⟨(R u62 (R u29 Z1507 29) 62),(R Z5616 u63 63),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u109 Z2409 109),Z6536,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z288,Z3800,Z7542,Z288⟩,⟨Z1042,Z4915,Z1042,Z1042⟩,⟨(R u103 Z1809 103),(R Z5996 u68 68),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2586 49),(R Z6727 u68 68),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R (R Z405 u68 68) u80 80),Z4136,(R (R Z405 u68 68) u80 80),(R (R Z405 u68 68) u80 80)⟩,⟨Z1193,Z5095,Z1193,Z1193⟩,⟨Z1974,(R Z6176 u80 80),Z1974,Z1974⟩,⟨(R u56 Z2852 56),(R Z6857 u68 68),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z557,(R Z4516 u32 32),Z557,Z557⟩,⟨Z1380,(R (R Z5267 u32 32) u63 63),Z1380,Z1380⟩,⟨Z2189,Z6358,Z2189,Z2189⟩,⟨(R u64 (R u62 Z3169 62) 64),Z7148,(R u64 (R u62 Z3169 62) 64),(R u64 (R u62 Z3169 62) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3574,(R Z7423 u80 80),(R u1 Z100 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4815 u32 32),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1581 93),(R Z5679 u63 63),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2490 49),Z6580,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z322 u39 39),Z3874,Z7643,(R Z322 u39 39)⟩,⟨Z1114,Z4960,Z1114,Z1114⟩,⟨Z1834,(R Z6042 u80 80),Z1834,Z1834⟩,⟨Z2626,(R (R Z6764 u68 68) u80 80),Z2626,Z2626⟩⟩,⟨⟨Z471,(R Z4187 u63 63),Z471,Z471⟩,⟨(R u84 Z1232 84),(R Z5127 u32 32),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R u103 Z2022 103),Z6214,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u113 Z2933 113),(R Z6935 u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u44 Z575 44),Z4564,(R u44 Z575 44),(R u44 Z575 44)⟩,⟨Z1411,(R Z5426 u48 48),Z1411,Z1411⟩,⟨(R Z2240 u108 108),Z6412,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3325,(R Z7191 u80 80),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3639,(R Z7447 u80 80),(R Z162 u20 20)⟩,⟨Z926,Z4842,Z926,Z926⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5746 u32 32) u48 48) u63 63),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2516 113),Z6624,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z354,(R Z4007 u32 32),Z7680,Z354⟩,⟨Z1140,Z4996,Z1140,Z1140⟩,⟨(R u109 Z1905 109),Z6084,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u62 (R u56 Z2748 56) 62),(R Z6794 u68 68),(R u62 (R u56 Z2748 56) 62),(R u62 (R u56 Z2748 56) 62)⟩⟩,⟨⟨Z501,Z4336,Z501,Z501⟩,⟨Z1304,Z5158,Z1304,Z1304⟩,⟨(R u103 Z2061 103),Z6256,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R (R Z3020 u60 60) u63 63),(R Z7053 u80 80),(R (R Z3020 u60 60) u63 63),(R (R Z3020 u60 60) u63 63)⟩⟩,⟨⟨Z618,(R Z4691 u63 63),Z618,Z618⟩,⟨Z1451,Z5474,Z1451,Z1451⟩,⟨(R u45 Z2310 45),Z6454,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3395,Z7249,Z3395,Z3395⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3413,(R Z7294 u80 80),(R u1 Z7 1)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4737,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u84 Z1456 84),(R (R Z5502 u48 48) u63 63),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u109 Z2316 109),Z6464,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨(R Z167 u20 20),Z3647,(R Z7456 u80 80),(R Z167 u20 20)⟩,⟨Z954,(R Z4850 u32 32),Z954,Z954⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5774 u48 48),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2522,Z6662,Z2522,Z2522⟩⟩,⟨⟨Z359,(R Z4032 u48 48),Z7735,Z359⟩,⟨Z1146,(R Z5005 u32 32),Z1146,Z1146⟩,⟨Z1924,Z6096,Z1924,Z1924⟩,⟨Z2779,(R Z6806 u68 68),Z2779,Z2779⟩⟩,⟨⟨Z507,(R Z4351 u48 48),Z507,Z507⟩,⟨Z1317,(R Z5178 u48 48),Z1317,Z1317⟩,⟨Z2071,Z6272,Z2071,Z2071⟩,⟨(R u124 Z3026 124),(R Z7070 u80 80),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3465,Z7332,(R u65 Z30 65)⟩,⟨Z722,Z4759,Z722,Z722⟩,⟨(R u93 Z1492 93),(R Z5558 u63 63),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6502,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩⟩,⟨⟨Z267,Z3738,Z7504,Z267⟩,⟨(R u84 Z1024 84),(R Z4893 u63 63),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1762,(R (R Z5970 u68 68) u80 80),Z1762,Z1762⟩,⟨(R u113 Z2554 113),(R Z6713 u68 68),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z377,Z4095,Z7833,Z377⟩,⟨Z1172,Z5059,Z1172,Z1172⟩,⟨Z1957,Z6146,Z1957,Z1957⟩,⟨(R u56 Z2841 56),(R Z6840 u68 68),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z536,Z4434,Z536,Z536⟩,⟨Z1356,Z5240,Z1356,Z1356⟩,⟨Z2156,(R Z6314 u80 80),Z2156,Z2156⟩,⟨(R u124 Z3087 124),Z7112,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3533,(R Z7399 u80 80),(R u65 Z68 65)⟩,⟨Z776,Z4800,Z776,Z776⟩,⟨(R u93 Z1528 93),(R Z5642 u63 63),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2420 109),Z6550,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z294,Z3847,Z7559,Z294⟩,⟨(R u93 Z1076 93),(R Z4926 u32 32),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1822,(R Z6010 u68 68),Z1822,Z1822⟩,⟨(R u49 Z2591 49),(R Z6739 u68 68),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4148 u32 32),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1199,Z5105,Z1199,Z1199⟩,⟨(R u103 Z2007 103),Z6186,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u64 (R u56 Z2857 56) 64),(R Z6874 u68 68),(R u64 (R u56 Z2857 56) 64),(R u64 (R u56 Z2857 56) 64)⟩⟩,⟨⟨Z563,(R Z4527 u32 32),Z563,Z563⟩,⟨Z1393,(R Z5276 u63 63),Z1393,Z1393⟩,⟨Z2215,Z6372,Z2215,Z2215⟩,⟨(R Z3258 u128 128),Z7174,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3585,(R Z7429 u80 80),(R u65 Z125 65)⟩,⟨Z900,(R Z4825 u63 63),Z900,Z900⟩,⟨(R u93 Z1592 93),(R Z5711 u32 32),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2497 49),Z6590,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u103 Z335 103),Z3879,Z7649,(R u103 Z335 103)⟩,⟨Z1122,(R Z4974 u48 48),Z1122,Z1122⟩,⟨Z1845,Z6056,Z1845,Z1845⟩,⟨(R u124 (R u84 Z2669 84) 124),(R Z6771 u68 68),(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨Z483,(R Z4211 u32 32),Z483,Z483⟩,⟨Z1241,(R Z5138 u32 32),Z1241,Z1241⟩,⟨(R u103 Z2027 103),Z6228,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u62 Z2964 62),Z6954,(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨(R u44 Z581 44),Z4594,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R (R (R Z1438 u20 20) u32 32) u60 60),(R Z5443 u32 32),(R (R (R Z1438 u20 20) u32 32) u60 60),(R (R (R Z1438 u20 20) u32 32) u60 60)⟩,⟨(R u44 Z2257 44),Z6426,(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨Z3352,(R Z7198 u80 80),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3430,(R Z7299 u80 80),(R u1 Z18 1)⟩,⟨Z682,Z4741,Z682,Z682⟩,⟨(R u29 Z1470 29),Z5523,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2320 109),Z6474,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3675,(R Z7463 u80 80),(R u65 Z221 65)⟩,⟨Z962,(R (R Z4858 u32 32) u63 63),Z962,Z962⟩,⟨Z1723,(R Z5806 u63 63),Z1723,Z1723⟩,⟨(R u49 Z2526 49),Z6674,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z363,Z4051,Z7742,Z363⟩,⟨Z1151,Z5014,Z1151,Z1151⟩,⟨Z1937,(R Z6112 u80 80),Z1937,Z1937⟩,⟨(R (R Z2784 u120 120) u126 126),(R Z6820 u68 68),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨Z511,(R Z4378 u32 32),Z511,Z511⟩,⟨Z1323,Z5212,Z1323,Z1323⟩,⟨(R u45 Z2095 45),Z6280,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u124 Z3031 124),(R Z7074 u80 80),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩⟩,⟨⟨⟨Z35,Z3493,Z7338,Z35⟩,⟨Z733,(R Z4767 u63 63),Z733,Z733⟩,⟨(R u93 Z1496 93),(R (R Z5580 u48 48) u63 63),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2357 109),Z6516,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z276,Z3763,Z7509,Z276⟩,⟨(R u84 Z1033 84),Z4907,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R Z1787 u39 39),(R Z5982 u68 68),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2558 113),(R Z6719 u68 68),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z383,(R Z4102 u48 48),Z7846,Z383⟩,⟨Z1180,Z5066,Z1180,Z1180⟩,⟨Z1966,Z6154,Z1966,Z1966⟩,⟨(R u64 (R u56 Z2845 56) 64),(R Z6845 u68 68),(R u64 (R u56 Z2845 56) 64),(R u64 (R u56 Z2845 56) 64)⟩⟩,⟨⟨Z542,(R Z4470 u32 32),Z542,Z542⟩,⟨Z1360,Z5251,Z1360,Z1360⟩,⟨Z2172,(R Z6330 u80 80),Z2172,Z2172⟩,⟨(R (R u124 (R Z3101 u108 108) 124) u128 128),Z7120,(R (R u124 (R Z3101 u108 108) 124) u128 128),(R (R u124 (R Z3101 u108 108) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3540,(R Z7406 u80 80),(R Z87 u68 68)⟩,⟨Z788,Z4804,Z788,Z788⟩,⟨(R u93 Z1534 93),(R (R Z5658 u32 32) u48 48),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2424 109),Z6558,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z298,Z3855,Z7592,Z298⟩,⟨Z1095,Z4931,Z1095,Z1095⟩,⟨(R u44 Z1827 44),(R Z6018 u68 68),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u113 Z2605 113),(R (R Z6749 u68 68) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4156,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u56 Z1205 56),(R Z5110 u48 48),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u103 Z2012 103),Z6194,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u56 Z2863 56),Z6893,(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨Z567,(R (R Z4534 u32 32) u48 48),Z567,Z567⟩,⟨Z1402,(R Z5293 u48 48),Z1402,Z1402⟩,⟨Z2232,Z6390,Z2232,Z2232⟩,⟨Z3263,Z7180,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3594,(R Z7435 u80 80),(R u65 Z129 65)⟩,⟨(R Z907 u20 20),Z4829,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1643,(R Z5719 u32 32),Z1643,Z1643⟩,⟨(R u113 Z2509 113),Z6608,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u103 Z342 103),Z3978,Z7655,(R u103 Z342 103)⟩,⟨Z1132,Z4981,Z1132,Z1132⟩,⟨(R (R Z1866 u68 68) u108 108),Z6064,(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨(R u113 Z2708 113),(R (R Z6782 u68 68) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z491,(R Z4250 u63 63),Z491,Z491⟩,⟨(R u29 Z1255 29),(R (R Z5143 u32 32) u48 48),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u56 Z2042 56),Z6242,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u124 Z2976 124),Z6974,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u44 Z585 44),(R Z4620 u63 63),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u124 Z1443 124),(R Z5455 u32 32),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R (R (R u44 Z2267 44) u48 48) u60 60),Z6434,(R (R (R u44 Z2267 44) u48 48) u60 60),(R (R (R u44 Z2267 44) u48 48) u60 60)⟩,⟨Z3359,Z7207,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3454,(R Z7304 u80 80),(R u65 Z22 65)⟩,⟨Z695,(R Z4746 u48 48),Z695,Z695⟩,⟨(R u93 Z1484 93),(R Z5533 u32 32),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2324 109),Z6482,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z247,Z3710,(R Z7476 u80 80),Z247⟩,⟨(R u84 Z971 84),(R Z4863 u48 48),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1749,(R (R Z5846 u48 48) u63 63),Z1749,Z1749⟩,⟨(R u49 Z2530 49),Z6681,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z367,Z4070,Z7760,Z367⟩,⟨Z1160,Z5023,Z1160,Z1160⟩,⟨Z1945,Z6122,Z1945,Z1945⟩,⟨(R u56 Z2791 56),(R Z6825 u68 68),(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨Z519,Z4388,Z519,Z519⟩,⟨Z1336,(R Z5217 u48 48),Z1336,Z1336⟩,⟨(R u109 Z2121 109),(R Z6298 u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z3035 124),(R Z7080 u80 80),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3500,Z7357,(R u1 Z39 1)⟩,⟨Z747,(R Z4773 u32 32),Z747,Z747⟩,⟨Z1500,Z5608,Z1500,Z1500⟩,⟨(R u109 Z2364 109),Z6526,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z285,Z3794,Z7531,Z285⟩,⟨(R u84 (R Z1039 u68 68) 84),Z4911,(R u84 (R Z1039 u68 68) 84),(R u84 (R Z1039 u68 68) 84)⟩,⟨(R u103 Z1796 103),(R Z5990 u68 68),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2577 49),(R Z6723 u68 68),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R (R Z401 u68 68) u80 80),Z4122,(R (R Z401 u68 68) u80 80),(R (R Z401 u68 68) u80 80)⟩,⟨Z1187,(R Z5091 u32 32),Z1187,Z1187⟩,⟨Z1971,Z6170,Z1971,Z1971⟩,⟨(R u64 (R u56 Z2849 56) 64),(R Z6852 u68 68),(R u64 (R u56 Z2849 56) 64),(R u64 (R u56 Z2849 56) 64)⟩⟩,⟨⟨Z548,(R Z4510 u63 63),Z548,Z548⟩,⟨Z1369,(R Z5261 u32 32),Z1369,Z1369⟩,⟨(R Z2183 u108 108),Z6352,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7132,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3564,(R Z7414 u80 80),(R u1 Z91 1)⟩,⟨(R (R Z803 u32 32) u48 48),(R Z4812 u63 63),(R (R Z803 u32 32) u48 48),(R (R Z803 u32 32) u48 48)⟩,⟨(R u29 Z1565 29),(R Z5671 u63 63),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R Z2485 u80 80) u128 128),Z6570,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨Z314,Z3866,Z7635,Z314⟩,⟨Z1111,(R Z4955 u32 32),Z1111,Z1111⟩,⟨Z1831,Z6034,Z1831,Z1831⟩,⟨(R u113 Z2615 113),(R Z6756 u68 68),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z465,(R Z4169 u48 48),Z465,Z465⟩,⟨(R u84 Z1228 84),Z5118,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u103 Z2019 103),Z6204,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u113 Z2921 113),Z6927,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u44 Z572 44),(R (R Z4551 u32 32) u63 63),(R u44 Z572 44),(R u44 Z572 44)⟩,⟨Z1408,(R (R Z5306 u48 48) u63 63),Z1408,Z1408⟩,⟨(R Z2237 u108 108),Z6406,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3320,(R Z7188 u80 80),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z148,Z3620,(R Z7440 u80 80),Z148⟩,⟨(R u84 Z923 84),(R Z4837 u63 63),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R (R Z1656 u80 80) u128 128),(R (R Z5737 u32 32) u63 63),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u113 Z2513 113),Z6616,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u103 Z346 103),Z3992,Z7665,(R u103 Z346 103)⟩,⟨Z1136,(R Z4991 u32 32),Z1136,Z1136⟩,⟨(R (R Z1870 u68 68) u108 108),Z6078,(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨Z2731,(R (R Z6787 u68 68) u80 80),Z2731,Z2731⟩⟩,⟨⟨Z498,(R Z4326 u32 32),Z498,Z498⟩,⟨(R u93 Z1287 93),Z5151,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 Z2057 103),Z6250,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R Z2997 u126 126),Z7004,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R (R Z615 u68 68) u108 108),(R Z4670 u63 63),(R (R Z615 u68 68) u108 108),(R (R Z615 u68 68) u108 108)⟩,⟨(R u84 Z1447 84),Z5466,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u45 Z2301 45),Z6444,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3385,Z7229,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3460,Z7315,(R u65 Z26 65)⟩,⟨(R Z718 u80 80),Z4754,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1488 93),Z5545,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2329,Z6494,Z2329,Z2329⟩⟩,⟨⟨Z258,Z3729,Z7499,Z258⟩,⟨(R u84 Z1017 84),(R Z4875 u63 63),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1757,(R Z5960 u68 68),Z1757,Z1757⟩,⟨(R u113 Z2550 113),Z6692,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z371,Z4083,Z7783,Z371⟩,⟨Z1167,(R Z5042 u48 48),Z1167,Z1167⟩,⟨Z1950,Z6134,Z1950,Z1950⟩,⟨(R u103 Z2830 103),(R Z6830 u68 68),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z528,Z4422,Z528,Z528⟩,⟨Z1349,Z5229,Z1349,Z1349⟩,⟨(R u44 Z2138 44),(R Z6305 u80 80),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z3044,Z7099,Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3506,Z7384,(R u1 Z44 1)⟩,⟨(R Z771 u80 80),Z4778,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1508 29),Z5618,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6538,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z289,Z3823,Z7543,Z289⟩,⟨(R u29 Z1044 29),(R Z4916 u48 48),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1815,(R Z5998 u68 68),Z1815,Z1815⟩,⟨(R u49 Z2587 49),(R (R Z6733 u68 68) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z406,Z4138,Z406,Z406⟩,⟨Z1195,Z5096,Z1195,Z1195⟩,⟨Z1975,Z6178,Z1975,Z1975⟩,⟨(R u56 Z2853 56),(R Z6858 u68 68),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z559,(R Z4518 u32 32),Z559,Z559⟩,⟨Z1381,Z5268,Z1381,Z1381⟩,⟨(R u44 Z2197 44),Z6362,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u64 (R u62 Z3170 62) 64),Z7150,(R u64 (R u62 Z3170 62) 64),(R u64 (R u62 Z3170 62) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3575,(R Z7424 u80 80),(R u1 Z101 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4817,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1582 93),(R Z5693 u48 48),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2492 49),Z6582,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R Z323 u39 39),Z3875,Z7644,(R Z323 u39 39)⟩,⟨Z1117,(R Z4961 u48 48),Z1117,Z1117⟩,⟨(R u44 Z1835 44),Z6046,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2628,(R Z6766 u68 68),Z2628,Z2628⟩⟩,⟨⟨Z472,Z4194,Z472,Z472⟩,⟨(R u84 Z1233 84),Z5128,(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨(R u103 Z2023 103),Z6216,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u113 Z2934 113),(R Z6938 u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z576,Z4567,Z576,Z576⟩,⟨Z1412,(R Z5430 u63 63),Z1412,Z1412⟩,⟨Z2241,Z6414,Z2241,Z2241⟩,⟨Z3328,(R Z7192 u80 80),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z163,Z3641,(R Z7448 u80 80),Z163⟩,⟨Z927,Z4843,Z927,Z927⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5756 u48 48),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2517 113),Z6654,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z355,(R Z4008 u32 32),Z7688,Z355⟩,⟨Z1142,(R Z4997 u48 48),Z1142,Z1142⟩,⟨(R u109 Z1906 109),Z6086,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u62 (R u56 Z2749 56) 62),(R Z6796 u68 68),(R u62 (R u56 Z2749 56) 62),(R u62 (R u56 Z2749 56) 62)⟩⟩,⟨⟨Z502,Z4342,Z502,Z502⟩,⟨Z1307,Z5159,Z1307,Z1307⟩,⟨(R u103 Z2063 103),Z6258,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨(R (R Z3021 u60 60) u63 63),Z7056,(R (R Z3021 u60 60) u63 63),(R (R Z3021 u60 60) u63 63)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4707 u48 48) u63 63),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u124 Z1452 124),Z5475,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6456,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3397,Z7266,Z3397,Z3397⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33775 ok33775)
