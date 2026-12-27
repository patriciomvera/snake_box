import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1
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
private def s32729 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260709) (lf 57349) (lf 57349)) (node (lf 15637749925) (lf 810743593928343568) (lf 15637749925) (lf 15637749925)) (node (lf 40136939708425) (lf 1130522264866586662) (lf 40136939708425) (lf 40136939708425)) (lf 7986798663)) (node (node (lf 7305658333200028598407) (lf 3514795) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12953428137) (lf 131953610063926) (lf 12953428137) (lf 12953428137)) (node (lf 8707854109071898132676) (lf 140753998102555) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 9298240007368016167084)) (node (node (lf 44531361898505) (lf 12215148598) (lf 44531361898505) (lf 44531361898505)) (node (lf 135802102669479) (lf 8264961094718503436332) (lf 135802102669479) (lf 135802102669479)) (node (lf 990910679371776148) (lf 9076861015148939018260) (lf 990910679371776148) (lf 990910679371776148)) (lf 8389566517)) (node (node (lf 6510092305) (lf 918841537910636588) (lf 6510092305) (lf 6510092305)) (node (lf 16980091037) (lf 1130504670935449612) (lf 16980091037) (lf 16980091037)) (node (lf 1810589) (lf 8560262136579375169606) (lf 1810589) (lf 1810589)) (lf 14093884496544902529118))) (node (node (node (lf 1335435) (lf 3457327) (lf 1335435) (lf 1335435)) (node (lf 11745452171) (lf 112160655638556) (lf 11745452171) (lf 11745452171)) (node (lf 57730333745161) (lf 140754334187576) (lf 57730333745161) (lf 57730333745161)) (lf 7584161893)) (node (node (lf 109962438189190) (lf 3285391) (lf 109962438189190) (lf 109962438189190)) (node (lf 8929043885775664726162) (lf 131955086458956) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 130855843971214) (lf 7969741112153366380552) (lf 130855843971214) (lf 130855843971214)) (lf 17114734831)) (node (node (lf 1220629) (lf 16107462768) (lf 1220629) (lf 1220629)) (node (lf 3825639465) (lf 7379517383576880857140) (lf 3825639465) (lf 3825639465)) (node (lf 119311441748119) (lf 8707800041680603316260) (lf 119311441748119) (lf 119311441748119)) (lf 65428660084791)) (node (node (lf 99517145063557) (lf 963877534721294388) (lf 99517145063557) (lf 99517145063557)) (node (lf 2089151) (lf 1130512367651176462) (lf 2089151) (lf 2089151)) (node (lf 843877) (lf 1153052362329145452) (lf 843877) (lf 843877)) (lf 141304224686273))) (node (node (node (lf 9463472261) (lf 3375425) (lf 9463472261) (lf 9463472261)) (node (lf 15906218125) (lf 105564659515436) (lf 15906218125) (lf 15906218125)) (node (lf 128106595131529) (lf 1130538759688732742) (lf 128106595131529) (lf 128106595131529)) (lf 7449976939)) (node (node (lf 80999653353768227677749252) (lf 3416479) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 103916265447573) (lf 8265006121918684200988) (lf 103916265447573) (lf 103916265447573)) (node (lf 12396716473473078722576) (lf 1153030365385375752) (lf 12396716473473078722576) (lf 12396716473473078722576)) (lf 132507192107241)) (node (node (lf 1252047976952643590) (lf 864776894858919964) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 516139) (lf 9298077857433082495048) (lf 516139) (lf 516139)) (node (lf 6510288969) (lf 1153049059096592422) (lf 6510288969) (lf 6510288969)) (lf 7986815065)) (node (node (lf 88859811120682653817520134) (lf 1135017068199903304) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1630403) (lf 1130533258775068692) (lf 1630403) (lf 1630403)) (lf 1990851) (lf 3350935))) (node (node (node (lf 1543626759) (lf 3342663) (lf 1543626759) (lf 1543626759)) (node (lf 12819226791) (lf 138550143057966) (lf 12819226791) (lf 12819226791)) (node (lf 1679437) (lf 1130534363923857512) (lf 1679437) (lf 1679437)) (lf 110016824881924623630630988)) (node (node (lf 1171471) (lf 92369915805712) (lf 1171471) (lf 1171471)) (node (lf 65424767508503) (lf 9371765736944066543656) (lf 65424767508503) (lf 65424767508503)) (node (lf 14430134419) (lf 9076536751577721241612) (lf 14430134419) (lf 14430134419)) (lf 17248952553)) (node (node (lf 103914386137229) (lf 900827139132686376) (lf 103914386137229) (lf 103914386137229)) (node (lf 8389140541) (lf 1130494775062216712) (lf 8389140541) (lf 8389140541)) (node (lf 2056403) (lf 9076689904751377694788) (lf 2056403) (lf 2056403)) (lf 2089211)) (node (node (lf 57727112241161) (lf 12080021520) (lf 57727112241161) (lf 57727112241161)) (node (lf 8412634141899923931268) (lf 1130494776941264932) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 15638241477) (lf 3162383)))) (node (node (node (node (lf 286739) (lf 3211559) (lf 286739) (lf 286739)) (node (lf 12416524425) (lf 1135007169977434128) (lf 12416524425) (lf 12416524425)) (node (lf 57730333745223) (lf 1130537658029604902) (lf 57730333745223) (lf 57730333745223)) (lf 16577798375)) (node (node (lf 40134926016521) (lf 3309923) (lf 40134926016521) (lf 40134926016521)) (node (lf 105564794618024) (lf 117660629778496) (lf 105564794618024) (lf 105564794618024)) (node (lf 8707854109071898083468) (lf 7674512142180183867400) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 9298240007367613317292)) (node (node (lf 5435957261) (lf 13087801408) (lf 5435957261) (lf 5435957261)) (node (lf 7010591510958326464662) (lf 8855446056262632734764) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1098999269854576788) (lf 8707800033984021921814) (lf 1098999269854576788) (lf 1098999269854576788)) (lf 16980549861)) (node (node (lf 1351843) (lf 1135001675037114412) (lf 1351843) (lf 1351843)) (node (lf 4228309039) (lf 1130522263121756172) (lf 4228309039) (lf 4228309039)) (node (lf 6510338135) (lf 9076861042636729712710) (lf 6510338135) (lf 6510338135)) (lf 141304358953199))) (node (node (node (lf 7158066364012550996100) (lf 3359031) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 59926403915789) (lf 138548935098396) (lf 59926403915789) (lf 59926403915789)) (node (lf 110514274869385) (lf 1130531062973005892) (lf 110514274869385) (lf 110514274869385)) (lf 7047028777)) (node (node (lf 11476770955) (lf 3408241) (lf 11476770955) (lf 11476770955)) (node (lf 31339638464533) (lf 131955757547606) (lf 31339638464533) (lf 31339638464533)) (node (lf 62127843418185) (lf 8560117987306438590472) (lf 62127843418185) (lf 62127843418185)) (lf 17114718439)) (node (node (lf 1243022086335799314) (lf 16912449603) (lf 1243022086335799314) (lf 1243022086335799314)) (node (lf 101717107974313) (lf 7896107283534492270646) (lf 101717107974313) (lf 101717107974313)) (node (lf 135804116164807) (lf 1153035864822644772) (lf 135804116164807) (lf 135804116164807)) (lf 140204310323415)) (node (node (lf 125906229436549) (lf 918839888039215168) (lf 125906229436549) (lf 125906229436549)) (node (lf 12953575609) (lf 1130533258372415502) (lf 12953575609) (lf 12953575609)) (node (lf 1892581) (lf 1153056760509939822) (lf 1892581) (lf 1892581)) (lf 1157564759124345024))) (node (node (node (lf 10000375941) (lf 3547567) (lf 10000375941) (lf 10000375941)) (node (lf 1433647) (lf 123156845821996) (lf 1433647) (lf 1433647)) (node (lf 128107668906121) (lf 1130533262801600592) (lf 128107668906121) (lf 128107668906121)) (lf 15906726059)) (node (node (lf 95118293049483) (lf 3539325) (lf 95118293049483) (lf 95118293049483)) (node (lf 134702591025301) (lf 6715398561528040243240) (lf 134702591025301) (lf 134702591025301)) (node (lf 15101206729) (lf 9002947931467330224136) (lf 15101206729) (lf 15101206729)) (lf 132507192074449)) (node (node (lf 12282159251) (lf 963856087936163868) (lf 12282159251) (lf 12282159251)) (node (lf 1548467) (lf 8855446073854818779212) (lf 1548467) (lf 1548467)) (node (lf 15101272265) (lf 8560226100085774745656) (lf 15101272265) (lf 15101272265)) (lf 7852597305)) (node (node (lf 127004935774343) (lf 1080976073842098252) (lf 127004935774343) (lf 127004935774343)) (node (lf 11953940561512800755778) (lf 140754333892628) (lf 11953940561512800755778) (lf 11953940561512800755778)) (lf 7315726437) (lf 3514795))) (node (node (node (lf 4764917767) (lf 3178833) (lf 4764917767) (lf 4764917767)) (node (lf 16040452239) (lf 109963242962996) (lf 16040452239) (lf 16040452239)) (node (lf 59928551661581) (lf 1130534364192292972) (lf 59928551661581) (lf 59928551661581)) (lf 132507057873069)) (node (node (lf 1215997189231337478) (lf 109955995164688) (lf 1215997189231337478) (lf 1215997189231337478)) (node (lf 93694038668630720082395158) (lf 8855337967672552390696) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 16443400389) (lf 7674674273965792755724) (lf 16443400389) (lf 16443400389)) (lf 1990771)) (node (node (lf 120958896808084) (lf 963877533915988008) (lf 120958896808084) (lf 120958896808084)) (node (lf 4094009373) (lf 1130517864806744072) (lf 4094009373) (lf 4094009373)) (node (lf 6510321741) (lf 8707800059272789360708) (lf 6510321741) (lf 6510321741)) (lf 14020088513050675347548)) (node (node (lf 57728185999369) (lf 13690830864) (lf 57728185999369) (lf 57728185999369)) (node (lf 98531217821732469624815622) (lf 1130517866685792292) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 15906676901) (lf 3195157)))) (node (node (node (node (lf 1138821) (lf 3326247) (lf 1138821) (lf 1138821)) (node (lf 8560118005452542083208) (lf 1008918473160097808) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 57729796874309) (lf 1130512370469748792) (lf 57729796874309) (lf 57729796874309)) (lf 16040911047)) (node (node (lf 9740205152082650513412) (lf 3228009) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 131954281660584) (lf 139650862661696) (lf 131954281660584) (lf 131954281660584)) (node (lf 14027382927) (lf 6125057697579801018376) (lf 14027382927) (lf 14027382927)) (lf 69826438324271)) (node (node (lf 3422740499) (lf 13691543628) (lf 3422740499) (lf 3422740499)) (node (lf 9076653869361651826838) (lf 7896026214343152943150) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 48934106488855) (lf 7969741127546529169444) (lf 48934106488855) (lf 48934106488855)) (lf 2023543)) (node (node (lf 1351717) (lf 864786796906020910) (lf 1351717) (lf 1351717)) (node (lf 12953575599) (lf 1130537656284774412) (lf 12953575599) (lf 12953575599)) (node (lf 6510288977) (lf 9076843033735778336848) (lf 6510288977) (lf 6510288977)) (lf 1148555360443678910))) (node (node (node (lf 2483101701) (lf 3277113) (lf 2483101701) (lf 2483101701)) (node (lf 11611234469) (lf 105564391079976) (lf 11611234469) (lf 11611234469)) (node (lf 128107668906183) (lf 1130538759554515012) (lf 128107668906183) (lf 128107668906183)) (lf 128108474212521)) (node (node (lf 909820592747806859) (lf 3375481) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 93091568025198314593337380) (lf 138553498501216) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 62127843418129) (lf 8560172030501967134728) (lf 62127843418129) (lf 62127843418129)) (lf 1974385)) (node (node (lf 10537312403) (lf 17047249022) (lf 10537312403) (lf 10537312403)) (node (lf 105565532897460) (lf 9298167919530025418806) (lf 105565532897460) (lf 105565532897460)) (node (lf 972895731106496662) (lf 7674674288259443916838) (lf 972895731106496662) (lf 972895731106496662)) (lf 1144050111280365750)) (node (node (lf 8412526037914533249156) (lf 1080969474624847936) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 17248559293) (lf 1130493676355878932) (lf 17248559293) (lf 17248559293)) (lf 1876131) (lf 1157563658807279808))) (node (node (node (lf 13221666949) (lf 3260741) (lf 13221666949) (lf 13221666949)) (node (lf 61026049777679) (lf 98967723868206) (lf 61026049777679) (lf 61026049777679)) (node (lf 8560262138234951729288) (lf 140754334384208) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 68727060930667)) (node (node (lf 112710479093893) (lf 3441023) (lf 112710479093893) (lf 112710479093893)) (node (lf 9002857885867424759956) (lf 7379508369780556333096) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 132505178579145) (lf 1153040260990173192) (lf 132505178579145) (lf 132505178579145)) (lf 16175194321)) (node (node (lf 14429905047) (lf 1134996726765027356) (lf 14429905047) (lf 14429905047)) (node (lf 2056383) (lf 9372081019704308629600) (lf 2056383) (lf 2056383)) (node (lf 778315) (lf 1153035866164822072) (lf 778315) (lf 778315)) (lf 1693418338862825528)) (node (node (lf 8486322021408760414342) (lf 1080987068958376032) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 11953940561512599404548) (lf 1130512368188047382) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 7852630117) (lf 3227913))) (node (node (node (lf 11208302727) (lf 3359063) (lf 11208302727) (lf 11208302727)) (node (lf 131403384938639) (lf 131953475846196) (lf 131403384938639) (lf 131403384938639)) (node (lf 130305886871749) (lf 1130538762238869612) (lf 130305886871749) (lf 130305886871749)) (lf 132507057823917)) (node (node (lf 11745222791) (lf 10940022812) (lf 11745222791) (lf 11745222791)) (node (lf 93696104730989123407757334) (lf 8265060171711282511912) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14832836757) (lf 1153055654421626892) (lf 14832836757) (lf 14832836757)) (lf 16443662547)) (node (node (lf 12751913102) (lf 1144006675268616232) (lf 12751913102) (lf 12751913102)) (node (lf 12953559213) (lf 1130534357481406472) (lf 12953559213) (lf 12953559213)) (node (lf 6241755165) (lf 9076843027138708570180) (lf 6241755165) (lf 6241755165)) (lf 141304224719085)) (node (node (lf 12416524455) (lf 16912449552) (lf 12416524455) (lf 12416524455)) (node (lf 127008023060679) (lf 1130534359360454692) (lf 127008023060679) (lf 127008023060679)) (lf 1892455) (lf 3277079)))) (node (node (node (node (lf 1138823) (lf 3440941) (lf 1138823) (lf 1138823)) (node (lf 7181033515) (lf 98966515908636) (lf 7181033515) (lf 7181033515)) (node (lf 57729259970569) (lf 1130533261190987832) (lf 57729259970569) (lf 57729259970569)) (lf 15503777959)) (node (node (lf 92368171745412) (lf 3244397) (lf 92368171745412) (lf 92368171745412)) (node (lf 7717969971) (lf 138551887888456) (lf 7717969971) (lf 7717969971)) (node (lf 16040648847) (lf 8560027915313891016712) (lf 16040648847) (lf 16040648847)) (lf 13503584176538450182190)) (node (node (lf 14161191059) (lf 14362001475) (lf 14161191059) (lf 14161191059)) (node (lf 3825655861) (lf 9371846805035894243374) (lf 3825655861) (lf 3825655861)) (node (lf 103367511432038939215052822) (lf 7674728330355460833316) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 8523800663)) (node (node (lf 88255274414891845003001860) (lf 864790095440904244) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1564855) (lf 1130493675953225742) (lf 1564855) (lf 1564855)) (node (lf 123709823844560) (lf 1153051260938453072) (lf 123709823844560) (lf 123709823844560)) (lf 141304358904033))) (node (node (node (lf 4630618117) (lf 3440955) (lf 4630618117) (lf 4630618117)) (node (lf 12684992677) (lf 123156577386536) (lf 12684992677) (lf 12684992677)) (node (lf 128107132035269) (lf 1130531063107223622) (lf 128107132035269) (lf 128107132035269)) (lf 1049465172316979368)) (node (node (lf 24740957921293) (lf 3187075) (lf 24740957921293) (lf 24740957921293)) (node (lf 101716973740181) (lf 139654889193596) (lf 101716973740181) (lf 101716973740181)) (node (lf 62128917192721) (lf 7969885227341442498568) (lf 62128917192721) (lf 62128917192721)) (lf 62129722695761)) (node (node (lf 12147990677) (lf 783712101566103580) (lf 12147990677) (lf 12147990677)) (node (lf 516157) (lf 8265060184905422045248) (lf 516157) (lf 516157)) (node (lf 1777753) (lf 7674737338654227218470) (lf 1777753) (lf 1777753)) (lf 9372058511608756486326)) (node (node (lf 56628540203047) (lf 918844280247222307) (lf 56628540203047) (lf 56628540203047)) (node (lf 581699) (lf 1130512368053829652) (lf 581699) (lf 581699)) (lf 1892515) (lf 3219847))) (node (node (node (lf 1006706695) (lf 3211591) (lf 1006706695) (lf 1006706695)) (node (lf 11142328850567594852366) (lf 112161863598126) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 15772262603) (lf 1130537661385048152) (lf 15772262603) (lf 15772262603)) (lf 68727060930637)) (node (node (lf 918820095354028164) (lf 1335312) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1499191) (lf 7527091329569755938856) (lf 1499191) (lf 1499191)) (node (lf 1761491) (lf 9076861008551869251592) (lf 1761491) (lf 1761491)) (lf 141303419347153)) (node (node (lf 1286173) (lf 783718705078321192) (lf 1286173) (lf 1286173)) (node (lf 1548349) (lf 1130481580922486792) (lf 1548349) (lf 1548349)) (node (lf 1810643) (lf 1153052358839484472) (lf 1810643) (lf 1810643)) (lf 2056315)) (node (node (lf 22542605918217) (lf 10469212176) (lf 22542605918217) (lf 22542605918217)) (node (lf 13490495621) (lf 1130534358420930582) (lf 13490495621) (lf 13490495621)) (lf 7852564517) (lf 3195149))) (node (node (node (lf 13355835527) (lf 3440987) (lf 13355835527) (lf 13355835527)) (node (lf 16174669997) (lf 109963377180726) (lf 16174669997) (lf 16174669997)) (node (lf 114912724033677) (lf 140753461166107) (lf 114912724033677) (lf 114912724033677)) (lf 139104127590605)) (node (node (lf 9346855575561) (lf 11678277678) (lf 9346855575561) (lf 9346855575561)) (node (lf 105015777091751) (lf 9371909852132142661672) (lf 105015777091751) (lf 105015777091751)) (node (lf 16443482309) (lf 7674584206371291693076) (lf 16443482309) (lf 16443482309)) (lf 9224480056519836713138)) (node (node (lf 12751913102) (lf 864785697394393132) (lf 12751913102) (lf 12751913102)) (node (lf 12685058205) (lf 140754333794312) (lf 12685058205) (lf 12685058205)) (node (lf 16980386013) (lf 8560226107782356140102) (lf 16980386013) (lf 16980386013)) (lf 9445872513899808129212)) (node (node (lf 128105521160359) (lf 918826688060915728) (lf 128105521160359) (lf 128105521160359)) (node (lf 1646665) (lf 1130504672680280102) (lf 1646665) (lf 1646665)) (lf 7047274535) (lf 3490077))))) (node (node (node (node (node (lf 90117) (lf 3309861) (lf 90117) (lf 90117)) (node (lf 101716168319113) (lf 864790088797028368) (lf 101716168319113) (lf 101716168319113)) (node (lf 48933703852103) (lf 1130531060959739942) (lf 48933703852103) (lf 48933703852103)) (lf 7986798631)) (node (node (lf 1122313) (lf 3162467) (lf 1122313) (lf 1122313)) (node (lf 16174653609) (lf 139650191573046) (lf 16174653609) (lf 16174653609)) (node (lf 8117504253868195217548) (lf 140754334695542) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 8855504637150434525356)) (node (node (lf 5435957263) (lf 12214362166) (lf 5435957263) (lf 5435957263)) (node (lf 135802102669463) (lf 7527172396562072010796) (lf 135802102669463) (lf 135802102669463)) (node (lf 1098999269854691476) (lf 1153055654958497812) (lf 1098999269854691476) (lf 1098999269854691476)) (lf 16980549875)) (node (node (lf 158336117374992) (lf 1008900885470511148) (lf 158336117374992) (lf 158336117374992)) (node (lf 4362592311) (lf 1130511268005314572) (lf 4362592311) (lf 4362592311)) (node (lf 16980353229) (lf 1153040265150922822) (lf 16980353229) (lf 16980353229)) (lf 14093884496544902529086))) (node (node (node (lf 1597579) (lf 3391797) (lf 1597579) (lf 1597579)) (node (lf 8633859947400709554314) (lf 117658213859356) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114912455614661) (lf 1130512371275055172) (lf 114912455614661) (lf 114912455614661)) (lf 7047258185)) (node (node (lf 109962438189188) (lf 3309935) (lf 109962438189188) (lf 109962438189188)) (node (lf 1482805) (lf 138552156323916) (lf 1482805) (lf 1482805)) (node (lf 130855441318030) (lf 8560036922513145774088) (lf 130855441318030) (lf 130855441318030)) (lf 140203907735727)) (node (node (lf 29139004465171) (lf 16107044931) (lf 29139004465171) (lf 29139004465171)) (node (lf 4362543145) (lf 8265060178308352278580) (lf 4362543145) (lf 4362543145)) (node (lf 135804250415303) (lf 8781587017975575740452) (lf 135804250415303) (lf 135804250415303)) (lf 69826975031351)) (node (node (lf 125906229469349) (lf 1144021519816441908) (lf 125906229469349) (lf 125906229469349)) (node (lf 1581121) (lf 1130517865209397262) (lf 1581121) (lf 1581121)) (node (lf 827459) (lf 9076897092324469669996) (lf 827459) (lf 827459)) (lf 141304224555201))) (node (node (node (lf 10000343173) (lf 3408193) (lf 10000343173) (lf 10000343173)) (node (lf 103915460010125) (lf 109962706092076) (lf 103915460010125) (lf 103915460010125)) (node (lf 128107668971721) (lf 140754334302278) (lf 128107668971721) (lf 128107668971721)) (lf 7449960491)) (node (node (lf 81000833945388945089052676) (lf 3441021) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 134702859493557) (lf 8265042150715703230492) (lf 134702859493557) (lf 134702859493557)) (node (lf 14027432137) (lf 7969930263337716285448) (lf 14027432137) (lf 14027432137)) (lf 141303419363565)) (node (node (lf 10256777044238822162438) (lf 900805692213452828) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 417835) (lf 9298239987019668127816) (lf 417835) (lf 417835)) (node (lf 15101272279) (lf 9076861025044543668262) (lf 15101272279) (lf 15101272279)) (lf 7986815033)) (node (node (lf 88859811120685952352403462) (lf 1135017070347386952) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1663171) (lf 1130534358286712852) (lf 1663171) (lf 1663171)) (lf 1990819) (lf 3416479))) (node (node (node (lf 2617368583) (lf 3391821) (lf 2617368583) (lf 2617368583)) (node (lf 11745419407) (lf 139649654702126) (lf 11745419407) (lf 11745419407)) (node (lf 59928820162629) (lf 1130537662458789992) (lf 59928820162629) (lf 59928820162629)) (lf 110016382146554406048989228)) (node (node (lf 9961448974183116652550) (lf 105564055535632) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 65424633258023) (lf 7527172394363048755240) (lf 65424633258023) (lf 65424633258023)) (node (lf 14564352197) (lf 1153011673955860492) (lf 14564352197) (lf 14564352197)) (lf 16175145169)) (node (node (lf 121506572181645) (lf 918826688060915747) (lf 121506572181645) (lf 121506572181645)) (node (lf 4094074925) (lf 1130504670667014152) (lf 4094074925) (lf 4094074925)) (node (lf 2056395) (lf 1153030369411907652) (lf 2056395) (lf 2056395)) (lf 2056435)) (node (node (lf 31338833158153) (lf 12214255632) (lf 31338833158153) (lf 31338833158153)) (node (lf 1630279) (lf 1130504672546062372) (lf 1630279) (lf 1630279)) (lf 15638241445) (lf 3244303)))) (node (node (node (node (lf 548883) (lf 3227943) (lf 548883) (lf 548883)) (node (lf 15637881001) (lf 900825483422728208) (lf 15637881001) (lf 15637881001)) (node (lf 48933166964745) (lf 1130538757541249062) (lf 48933166964745) (lf 48933166964745)) (lf 15638257863)) (node (node (lf 9740061023700435124228) (lf 3342691) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1080969475363537064) (lf 123158187999296) (lf 1080969475363537064) (lf 1080969475363537064)) (node (lf 14027415751) (lf 8559955857719852957704) (lf 14027415751) (lf 14027415751)) (lf 1957999)) (node (node (lf 5435957257) (lf 13423108168) (lf 5435957257) (lf 5435957257)) (node (lf 9076653869361651925158) (lf 9298167914032467279916) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1761367) (lf 9076861016248450646038) (lf 1761367) (lf 1761367)) (lf 139104664461493)) (node (node (lf 1368227) (lf 1135014320024813612) (lf 1368227) (lf 1368227)) (node (lf 8523341879) (lf 1130531059214909452) (lf 8523341879) (lf 8523341879)) (node (lf 8523620447) (lf 8560262142076933308496) (lf 8523620447) (lf 8523620447)) (lf 1153061709118619886))) (node (node (node (lf 1089541) (lf 3424567) (lf 1089541) (lf 1089541)) (node (lf 11068316684945203691532) (lf 139648446742556) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 119311039013063) (lf 1130533261996294212) (lf 119311039013063) (lf 119311039013063)) (lf 108807456308923179341512744)) (node (node (lf 13624254603) (lf 3457393) (lf 13624254603) (lf 13624254603)) (node (lf 64325255864357) (lf 138552827412566) (lf 64325255864357) (lf 64325255864357)) (node (lf 44535388905489) (lf 7305793433487435923464) (lf 44535388905489) (lf 44535388905489)) (lf 16040911023)) (node (node (lf 1243022085866012676) (lf 16913031292) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 106115288719529) (lf 9298059833138968330294) (lf 106115288719529) (lf 106115288719529)) (node (lf 118211661586583) (lf 8560262117887677497380) (lf 118211661586583) (lf 118211661586583)) (lf 140204310323383)) (node (node (lf 6641602578041397330052) (lf 918839882200670272) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 141300197744825) (lf 1130534357884059662) (lf 141300197744825) (lf 141300197744825)) (lf 1925349) (lf 1157564759124213952))) (node (node (node (lf 11074117765) (lf 3178821) (lf 11074117765) (lf 11074117765)) (node (lf 25841409253391) (lf 131952938975276) (lf 25841409253391) (lf 25841409253391)) (node (lf 8560262142083443769540) (lf 1130534362313244752) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 16040943787)) (node (node (lf 112710479093899) (lf 3359103) (lf 112710479093899) (lf 112710479093899)) (node (lf 134702322458773) (lf 7379481348182792060968) (lf 134702322458773) (lf 134702322458773)) (node (lf 16174948553) (lf 9076734907762302648328) (lf 16174948553) (lf 16174948553)) (lf 16175194345)) (node (node (lf 14429642899) (lf 1008895937198424092) (lf 14429642899) (lf 14429642899)) (node (lf 2056381) (lf 9298167931624653324364) (lf 2056381) (lf 2056381)) (node (lf 123159866687688) (lf 8707800052675719594040) (lf 123159866687688) (lf 123159866687688)) (lf 7852466233)) (node (node (lf 6715398561535624495238) (lf 1135019264605519939) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 11953832472922519257092) (lf 1130494776001740822) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 7852597349) (lf 3547567))) (node (node (node (lf 4765048839) (lf 3211601) (lf 4765048839) (lf 4765048839)) (node (lf 96218744414351) (lf 112162266251316) (lf 96218744414351) (lf 96218744414351)) (node (lf 100344827939109294114947140) (lf 1130537662727225452) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 130307900154029)) (node (node (lf 11745222795) (lf 112155286855696) (lf 11745222795) (lf 11745222795)) (node (lf 93696104730989123407855654) (lf 9298059825442386935848) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14161584277) (lf 1153022669072302092) (lf 14161584277) (lf 14161584277)) (lf 7986913395)) (node (node (lf 120958896808076) (lf 1008898686447255592) (lf 120958896808076) (lf 120958896808076)) (node (lf 8389107757) (lf 1130522262853320712) (lf 8389107757) (lf 8389107757)) (node (lf 8389402717) (lf 9076734940747651481668) (lf 8389402717) (lf 8389402717)) (lf 14020088513050675347516)) (node (node (lf 89464347826474012186542088) (lf 14362001424) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 12027736550504384708614) (lf 1130522264732368932) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 16443547845) (lf 3277077)))) (node (node (node (node (lf 1204357) (lf 3457321) (lf 1204357) (lf 1204357)) (node (lf 1400875) (lf 92369446043676) (lf 1400875) (lf 1400875)) (node (lf 44535120437257) (lf 1130517868027969592) (lf 44535120437257) (lf 44535120437257)) (lf 16040911015)) (node (node (lf 9740205152083120300038) (lf 3309929) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 131954281644200) (lf 117661166649416) (lf 131954281644200) (lf 131954281644200)) (node (lf 16040730767) (lf 6789140484234552836104) (lf 16040730767) (lf 16040730767)) (lf 13503584177088541573222)) (node (node (lf 82814444134824463330082835) (lf 13690830915) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 9076653868811560468630) (lf 8264961095818015064110) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 65426780905495) (lf 8560036937906308562980) (lf 65426780905495) (lf 65426780905495)) (lf 8523800691)) (node (node (lf 29140078370853) (lf 864786790463569966) (lf 29140078370853) (lf 29140078370853)) (node (lf 1581247) (lf 1130538755796418572) (lf 1581247) (lf 1581247)) (node (lf 12986944728738600517712) (lf 1153049061915164752) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 141304359002353))) (node (node (node (lf 4630585349) (lf 3309881) (lf 4630585349) (lf 4630585349)) (node (lf 11611234445) (lf 109962437656616) (lf 11611234445) (lf 11611234445)) (node (lf 119310502125705) (lf 140754334285892) (lf 119310502125705) (lf 119310502125705)) (lf 1080992019110461640)) (node (node (lf 1155085) (lf 3424633) (lf 1155085) (lf 1155085)) (node (lf 93091568025198314593337364) (lf 139653010145376) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 62128917192777) (lf 9076680864566774104072) (lf 62128917192777) (lf 62128917192777)) (lf 62129856946281)) (node (node (lf 12147925139) (lf 756694358065217564) (lf 12147925139) (lf 12147925139)) (node (lf 101717040857256) (lf 9371954895824997842998) (lf 101717040857256) (lf 101717040857256)) (node (lf 1108004270019068054) (lf 8560118003799113007142) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 1144050111280234678)) (node (node (lf 8412526040113556504708) (lf 1080969471201927232) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 17248559289) (lf 1130494775867523092) (lf 17248559289) (lf 17248559289)) (lf 1925351) (lf 3162371))) (node (node (node (lf 13221798021) (lf 3293509) (lf 13221798021) (lf 13221798021)) (node (lf 11142112669538808283150) (lf 100067235512366) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 8560262142083443769480) (lf 1130531064315183192) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 62129722712141)) (node (node (lf 112711552835717) (lf 3473791) (lf 112711552835717) (lf 112711552835717)) (node (lf 9002839869819446395028) (lf 7896017203845363302440) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 132506252353741) (lf 9003056017858387312648) (lf 132506252353741) (lf 132506252353741)) (lf 141303419347177)) (node (node (lf 118209782145159) (lf 1134992876326379548) (lf 118209782145159) (lf 118209782145159)) (node (lf 2056371) (lf 137997836312584) (lf 2056371) (lf 2056371)) (node (lf 778267) (lf 9076861034940148318264) (lf 778267) (lf 778267)) (lf 1693418338862694456)) (node (node (lf 8486322024707295297670) (lf 1135030262339436640) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13758963909) (lf 1130517865746268182) (lf 13758963909) (lf 13758963909)) (lf 7315693637) (lf 3260681))) (node (node (node (lf 13355786375) (lf 3408215) (lf 13355786375) (lf 13355786375)) (node (lf 8781505959233624260750) (lf 138550545711156) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 112713566560397) (lf 140754334613612) (lf 112713566560397) (lf 112713566560397)) (lf 139104396091597)) (node (node (lf 1171591) (lf 10469531676) (lf 1171591) (lf 1171591)) (node (lf 101717107957927) (lf 8855355982071061905448) (lf 101717107957927) (lf 101717107957927)) (node (lf 16443449541) (lf 7674584203072756809742) (lf 16443449541) (lf 16443449541)) (lf 16443662515)) (node (node (lf 1228942) (lf 1144006672785104936) (lf 1228942) (lf 1228942)) (node (lf 12953559197) (lf 1130537656016338952) (lf 12953559197) (lf 12953559197)) (node (lf 8389369885) (lf 1153049061109858372) (lf 8389369885) (lf 8389369885)) (lf 139104664527037)) (node (node (lf 11342766217) (lf 17046683664) (lf 11342766217) (lf 11342766217)) (node (lf 15503909063) (lf 1130537657895387172) (lf 15503909063) (lf 15503909063)) (lf 7449944167) (lf 3375389)))) (node (node (node (node (lf 1335431) (lf 3457325) (lf 1335431) (lf 1335431)) (node (lf 11745468587) (lf 100066027552796) (lf 11745468587) (lf 11745468587)) (node (lf 57730333810761) (lf 1130534360702631992) (lf 57730333810761) (lf 57730333810761)) (lf 9076870068535266164902)) (node (node (lf 109960357789828) (lf 3309933) (lf 109960357789828) (lf 109960357789828)) (node (lf 12282405043) (lf 139651399532616) (lf 12282405043) (lf 12282405043)) (node (lf 130855844004038) (lf 6789149491433807593480) (lf 130855844004038) (lf 130855844004038)) (lf 140203907735787)) (node (node (lf 12013723795) (lf 15033720928) (lf 12013723795) (lf 12013723795)) (node (lf 4362543159) (lf 8265060175009817395246) (lf 4362543159) (lf 4362543159)) (node (lf 103367511432038389123694614) (lf 7674737337554715590692) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 8523800631)) (node (node (lf 88255274414894044026257412) (lf 864790088998453300) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 17114325175) (lf 1130494775464869902) (lf 17114325175) (lf 17114325175)) (node (lf 140752589652184) (lf 9076861052532334362712) (lf 140752589652184) (lf 140752589652184)) (lf 141304358904001))) (node (node (node (lf 2483200005) (lf 3473723) (lf 2483200005) (lf 2483200005)) (node (lf 11611185293) (lf 131952670539816) (lf 11611185293) (lf 11611185293)) (node (lf 114912455598217) (lf 1130533262130511942) (lf 114912455598217) (lf 114912455598217)) (lf 1080992019110232232)) (node (node (lf 42333143965709) (lf 3219847) (lf 42333143965709) (lf 42333143965709)) (node (lf 134702591025331) (lf 6641584557038233780252) (lf 134702591025331) (lf 134702591025331)) (node (lf 12396716473473078755400) (lf 8560181037701221892104) (lf 12396716473473078755400) (lf 12396716473473078755400)) (lf 1657386792662171728)) (node (node (lf 12147925125) (lf 810737553593761820) (lf 12147925125) (lf 12147925125)) (node (lf 499763) (lf 8855446067257749012544) (lf 499763) (lf 499763)) (node (lf 53332287348809) (lf 8707800042780114944038) (lf 53332287348809) (lf 53332287348809)) (lf 7986913385)) (node (node (lf 88858040197222780681601030) (lf 918844288233209928) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 614467) (lf 1130517865612050452) (lf 614467) (lf 614467)) (lf 1990891) (lf 3293443))) (node (node (node (lf 1543577607) (lf 3227975) (lf 1543577607) (lf 1543577607)) (node (lf 11142328850567594819598) (lf 117659421818926) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 13758980235) (lf 1130538760896692312) (lf 13758980235) (lf 13758980235)) (lf 68727060930605)) (node (node (lf 918828891447050372) (lf 548880) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 31339772796967) (lf 7896026211044618059816) (lf 31339772796967) (lf 31339772796967)) (node (lf 1990867) (lf 8559955859918876213260) (lf 1990867) (lf 1990867)) (lf 17248952557)) (node (node (lf 1946329101) (lf 819747502097350696) (lf 1946329101) (lf 1946329101)) (node (lf 4362575925) (lf 1130484879457419272) (lf 4362575925) (lf 4362575925)) (node (lf 1810635) (lf 7674737355146901635140) (lf 1810635) (lf 1810635)) (lf 1024123)) (node (node (lf 57727112241189) (lf 11274616848) (lf 57727112241189) (lf 57727112241189)) (node (lf 15369609413) (lf 1130537656955863062) (lf 15369609413) (lf 15369609413)) (lf 6778560549) (lf 3244301))) (node (node (node (lf 11208417415) (lf 3318163) (lf 11208417415) (lf 11208417415)) (node (lf 12953444521) (lf 112162400469046) (lf 12953444521) (lf 12953444521)) (node (lf 130306960629957) (lf 140754334629998) (lf 130306960629957) (lf 130306960629957)) (lf 130307497500845)) (node (node (lf 1140973581) (lf 11677491246) (lf 1140973581) (lf 1140973581)) (node (lf 105015777091735) (lf 9372080988917983051816) (lf 105015777091735) (lf 105015777091735)) (node (lf 14832672917) (lf 7674737328758622568468) (lf 14832672917) (lf 14832672917)) (lf 2007157)) (node (node (lf 4362313745) (lf 864785690951942188) (lf 4362313745) (lf 4362313745)) (node (lf 16980091061) (lf 1130481581190922252) (lf 16980091061) (lf 16980091061)) (node (lf 15101304989) (lf 8707800060372300988486) (lf 15101304989) (lf 15101304989)) (lf 9335178535360133824700)) (node (node (lf 128104447402121) (lf 963862685005709328) (lf 128104447402121) (lf 128104447402121)) (node (lf 44535120453701) (lf 1130511269750145062) (lf 44535120453701) (lf 44535120453701)) (lf 7986864231) (lf 3244321))))) (node (node (node (node (node (lf 155653) (lf 3326245) (lf 155653) (lf 155653)) (node (lf 128105521160357) (lf 900819985864507408) (lf 128105521160357) (lf 128105521160357)) (node (lf 57729796874311) (lf 1130533259983028262) (lf 57729796874311) (lf 57729796874311)) (lf 6912794663)) (node (node (lf 22541129293831) (lf 3195235) (lf 22541129293831) (lf 22541129293831)) (node (lf 16174817453) (lf 109964048269376) (lf 16174817453) (lf 16174817453)) (node (lf 8707854109071898132620) (lf 6789032397843495747592) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 9298240007368015970476)) (node (node (lf 1140957193) (lf 12886237248) (lf 1140957193) (lf 1140957193)) (node (lf 135801968418967) (lf 9371846803936382615596) (lf 135801968418967) (lf 135801968418967)) (node (lf 1098997070428668052) (lf 7674584207470803320854) (lf 1098997070428668052) (lf 1098997070428668052)) (lf 139104664576181)) (node (node (lf 303139) (lf 1008913530458210348) (lf 303139) (lf 303139)) (node (lf 4362592303) (lf 1130512367516958732) (lf 4362592303) (lf 4362592303)) (node (lf 14832738461) (lf 9003056051943247773766) (lf 14832738461) (lf 14832738461)) (lf 14093884496544902398014))) (node (node (node (lf 1335443) (lf 3424565) (lf 1335443) (lf 1335443)) (node (lf 1417261) (lf 123155772080156) (lf 1417261) (lf 1417261)) (node (lf 119310502125765) (lf 1130517868833275972) (lf 119310502125765) (lf 119310502125765)) (lf 7584161865)) (node (node (lf 1006739467) (lf 3342703) (lf 1006739467) (lf 1006739467)) (node (lf 31339638579237) (lf 139651667968076) (lf 31339638579237) (lf 31339638579237)) (node (lf 1712209) (lf 7231952413996934955016) (lf 1712209) (lf 1712209)) (lf 16175194287)) (node (node (lf 10182836931262867980292) (lf 16107724912) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 11511056563710617616424) (lf 7379562420672666271798) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 119311441649815) (lf 9002947946860493013028) (lf 119311441649815) (lf 119311441649815)) (lf 140204310421719)) (node (node (lf 99517413499013) (lf 864791194952532022) (lf 99517413499013) (lf 99517413499013)) (node (lf 4362575929) (lf 1130522263255973902) (lf 4362575929) (lf 4362575929)) (node (lf 827427) (lf 1153055660864077932) (lf 827427) (lf 827427)) (lf 141303419248833))) (node (node (node (lf 11074084997) (lf 3440961) (lf 11074084997) (lf 11074084997)) (node (lf 130303739076749) (lf 112161729380396) (lf 130303739076749) (lf 130303739076749)) (node (lf 119311039013001) (lf 1130522267685158992) (lf 119311039013001) (lf 119311039013001)) (lf 16040960235)) (node (node (lf 81000834017446539126980612) (lf 3473789) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 101716973625493) (lf 6641602578033813061672) (lf 101716973625493) (lf 101716973625493)) (node (lf 15101206733) (lf 8560226073697495678984) (lf 15101206733) (lf 15101206733)) (lf 16175194349)) (node (node (lf 1252047979033059334) (lf 918823944650850332) (lf 1252047979033059334) (lf 1252047979033059334)) (node (lf 94905178124558540946620442) (lf 9372026963314640552008) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 14564384969) (lf 7674728341350577111096) (lf 14564384969) (lf 14564384969)) (lf 7986683961)) (node (node (lf 100617059377319) (lf 1144024264971190339) (lf 100617059377319) (lf 100617059377319)) (node (lf 1728707) (lf 1130537656821645332) (lf 1728707) (lf 1728707)) (lf 8929278100447367282850) (lf 3449251))) (node (node (node (lf 4764852231) (lf 3457357) (lf 4764852231) (lf 4764852231)) (node (lf 16040452263) (lf 100067638165556) (lf 16040452263) (lf 16040452263)) (node (lf 44535388872717) (lf 1130538761970434152) (lf 44535388872717) (lf 44535388872717)) (lf 139104396091627)) (node (node (lf 1215980696489771014) (lf 105557613084688) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 65425170161703) (lf 7896107275837910876200) (lf 65425170161703) (lf 65425170161703)) (node (lf 16443449555) (lf 6789149493632830849036) (lf 16443449555) (lf 16443449555)) (lf 17248952529)) (node (node (lf 103364630315148) (lf 918826693899681832) (lf 103364630315148) (lf 103364630315148)) (node (lf 4094074909) (lf 1130511267736879112) (lf 4094074909) (lf 4094074909)) (node (lf 137453719142602) (lf 7969930296323065118788) (lf 137453719142602) (lf 137453719142602)) (lf 2056427)) (node (node (lf 57728185999397) (lf 12885426192) (lf 57728185999397) (lf 57728185999397)) (node (lf 12027664485213765386246) (lf 1130511269615927332) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 16443613413) (lf 3260687)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260711) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15637749897) (lf 1144019866924613648) (lf 15637749897) (lf 15637749897)) (node (lf 57729259986953) (lf 140754334040102) (lf 57729259986953) (lf 57729259986953)) (lf 15638257831)) (node (node (lf 9740205138888510980100) (lf 3178857) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 131953073684648) (lf 131954281152576) (lf 131953073684648) (lf 131953073684648)) (node (lf 14027415695) (lf 6124994647185017716744) (lf 14027415695) (lf 14027415695)) (lf 62129856929839)) (node (node (lf 1204243) (lf 13422362691) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651925142) (lf 8264952088618760306734) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 48934106587207) (lf 6789149506826970382372) (lf 48934106587207) (lf 48934106587207)) (lf 16980549813)) (node (node (lf 1400995) (lf 810743601377476654) (lf 1400995) (lf 1400995)) (node (lf 8523341871) (lf 1130533258238197772) (lf 8523341871) (lf 8523341871)) (node (lf 8523604055) (lf 8707836094666878156880) (lf 8523604055) (lf 8523604055)) (lf 1153061709118619838))) (node (node (node (lf 872488965) (lf 3473719) (lf 872488965) (lf 872488965)) (node (lf 11068532865973856059428) (lf 98967321215016) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 128107132035271) (lf 1130534361507938372) (lf 128107132035271) (lf 128107132035271)) (lf 132506789404873)) (node (node (lf 11476787339) (lf 3482023) (lf 11476787339) (lf 11476787339)) (node (lf 64325255864341) (lf 139652339056726) (lf 64325255864341) (lf 64325255864341)) (node (lf 62128917192781) (lf 7674728314962298044424) (lf 62128917192781) (lf 62128917192781)) (lf 17114718383)) (node (node (lf 1243022086335799300) (lf 17046986878) (lf 1243022086335799300) (lf 1243022086335799300)) (node (lf 106115288703145) (lf 9371846809433940754486) (lf 106115288703145) (lf 106115288703145)) (node (lf 135804116066455) (lf 9076861023945032040484) (lf 135804116066455) (lf 135804116066455)) (lf 140204310192311)) (node (node (lf 8412526040113757855906) (lf 1008911880586788928) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 17248559295) (lf 1130537656418992142) (lf 17248559295) (lf 17248559295)) (lf 1990885) (lf 9482770506746634698944))) (node (node (node (lf 13221601413) (lf 3195205) (lf 13221601413) (lf 13221601413)) (node (lf 61026049810471) (lf 138550008840236) (lf 61026049810471) (lf 61026049810471)) (node (lf 7969930299079227113608) (lf 1130537660848177232) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 9224444023324234301610)) (node (node (lf 112711552835723) (lf 3383707) (lf 112711552835723) (lf 112711552835723)) (node (lf 6936804533563976614036) (lf 8264925063722461151272) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16175079633) (lf 1153035862943596552) (lf 16175079633) (lf 16175079633)) (lf 141303419363537)) (node (node (lf 12282159239) (lf 1080953531236483100) (lf 12282159239) (lf 12282159239)) (node (lf 1564851) (lf 9371954913417183887446) (lf 1564851) (lf 1564851)) (node (lf 778333) (lf 8781587028970692018232) (lf 778333) (lf 778333)) (lf 7047159865)) (node (node (lf 8486322024707362447522) (lf 1135019269370642508) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 97926681079912863791333380) (lf 1130504671606538262) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7047258181) (lf 3178761))) (node (node (node (lf 9597689991) (lf 3244369) (lf 9597689991) (lf 9597689991)) (node (lf 131403384971431) (lf 117659824472116) (lf 131403384971431) (lf 131403384971431)) (node (lf 100344827939109294114947084) (lf 1108015258624950299) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 139104396091621)) (node (node (lf 1171595) (lf 112163272884240) (lf 1171595) (lf 1171595)) (node (lf 93696104730989123407855638) (lf 9371846801737359360040) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14832836805) (lf 9076861010750892507148) (lf 14832836805) (lf 14832836805)) (lf 7986896947)) (node (node (lf 990895282651824268) (lf 1080971124227833896) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 8389107741) (lf 1130531058946473992) (lf 8389107741) (lf 8389107741)) (node (lf 6510321693) (lf 8560262135479863541828) (lf 6510321693) (lf 6510321693)) (lf 14020088513050675216444)) (node (node (lf 11342766245) (lf 15033171984) (lf 11342766245) (lf 11342766245)) (node (lf 14430052551) (lf 1130531060825522212) (lf 14430052551) (lf 14430052551)) (lf 16443547813) (lf 3162391)))) (node (node (node (node (lf 1335429) (lf 3375405) (lf 1335429) (lf 1335429)) (node (lf 3154485291) (lf 94568469331996) (lf 3154485291) (lf 3154485291)) (node (lf 57730333745221) (lf 1130522266074546232) (lf 57730333745221) (lf 57730333745221)) (lf 16577781959)) (node (node (lf 9740205152083120300036) (lf 3342697) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 3691421747) (lf 123158724870216) (lf 3691421747) (lf 3691421747)) (node (lf 13624729743) (lf 7674584199774221926408) (lf 13624729743) (lf 13624729743)) (lf 110621361578709332567834670)) (node (node (lf 10134659219) (lf 13691805772) (lf 10134659219) (lf 10134659219)) (node (lf 1515577) (lf 9371765740242601426990) (lf 1515577) (lf 1515577)) (node (lf 103367511432038939215151174) (lf 7674674287159932289060) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 7986896983)) (node (node (lf 88253503491431971867082756) (lf 900827139535339566) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 17114341567) (lf 140754333827084) (lf 17114341567) (lf 17114341567)) (node (lf 123709890961617) (lf 9003074071839315427408) (lf 123709890961617) (lf 123709890961617)) (lf 141304359002337))) (node (node (node (lf 1409392645) (lf 3359035) (lf 1409392645) (lf 1409392645)) (node (lf 15906218155) (lf 112161460944936) (lf 15906218155) (lf 15906218155)) (node (lf 128106595147913) (lf 1130517868967493702) (lf 128106595147913) (lf 128106595147913)) (lf 1080992019110461608)) (node (node (lf 24740957888523) (lf 3449251) (lf 24740957888523) (lf 24740957888523)) (node (lf 93091568007182266614972436) (lf 138554572243056) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 53331750363153) (lf 1153029265873731592) (lf 53331750363153) (lf 53331750363153)) (lf 62129856946257)) (node (node (lf 99516339626117) (lf 774708756574732316) (lf 99516339626117) (lf 99516339626117)) (node (lf 105565532897448) (lf 8265042170506912530496) (lf 105565532897448) (lf 105565532897448)) (node (lf 1108004270018969750) (lf 8707691956389057855526) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 1112522164304265398)) (node (node (lf 30239724216359) (lf 1135012667535679552) (lf 30239724216359) (lf 30239724216359)) (node (lf 1153027620231151800) (lf 1130504671472320532) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 1990887) (lf 3187075))) (node (node (node (lf 7231862348606289805445) (lf 3342661) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11142328850567594852390) (lf 105564793733166) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 8560262142083443753096) (lf 1130533263338471512) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 68726792478797)) (node (node (lf 112711552966797) (lf 3506559) (lf 112711552966797) (lf 112711552966797)) (node (lf 9002857884217955877012) (lf 9371756729744811786280) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1080987069898653896) (lf 9076842994153359736840) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 132507057856721)) (node (node (lf 963870385950048390) (lf 1144003926019784732) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 2056363) (lf 138004682096667) (lf 2056363) (lf 2056363)) (node (lf 680011) (lf 1153051259327840312) (lf 680011) (lf 680011)) (lf 1693418338057388088)) (node (node (lf 1384489) (lf 1135030264486920288) (lf 1384489) (lf 1384489)) (node (lf 125907840344261) (lf 1130522263792844822) (lf 125907840344261) (lf 125907840344261)) (lf 7315693605) (lf 3293449))) (node (node (node (lf 10134610055) (lf 3424599) (lf 10134610055) (lf 10134610055)) (node (lf 11745468585) (lf 139650057355316) (lf 11745468585) (lf 11745468585)) (node (lf 121510062301381) (lf 1130537662861443182) (lf 121510062301381) (lf 121510062301381)) (lf 139104396091565)) (node (node (lf 11745222791) (lf 13087506460) (lf 11745222791) (lf 11745222791)) (node (lf 101717107957911) (lf 9298077839840896450600) (lf 101717107957911) (lf 101717107957911)) (node (lf 14564237461) (lf 1153022669206519822) (lf 14564237461) (lf 14564237461)) (lf 16577880275)) (node (node (lf 1556630) (lf 1144021519011135528) (lf 1556630) (lf 1556630)) (node (lf 16980123837) (lf 1130538755527983112) (lf 16980123837) (lf 16980123837)) (node (lf 1843421) (lf 9076861041537218084932) (lf 1843421) (lf 1843421)) (lf 9445872513900345131196)) (node (node (lf 15637749927) (lf 756690501989793808) (lf 15637749927) (lf 15637749927)) (node (lf 14430036103) (lf 1130538757407031332) (lf 14430036103) (lf 14430036103)) (lf 7986815079) (lf 3391773)))) (node (node (node (node (lf 1597575) (lf 3359023) (lf 1597575) (lf 1597575)) (node (lf 11611234443) (lf 105563585773596) (lf 11611234443) (lf 11611234443)) (node (lf 48933703852041) (lf 1130537659237564472) (lf 48933703852041) (lf 48933703852041)) (lf 1908841)) (node (node (lf 900812293645844612) (lf 3162479) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 12148170899) (lf 117661435084876) (lf 12148170899) (lf 12148170899)) (node (lf 114362766901390) (lf 7305658325498614562824) (lf 114362766901390) (lf 114362766901390)) (lf 16175194347)) (node (node (lf 14161207443) (lf 15033172035) (lf 14161207443) (lf 14161207443)) (node (lf 3825655849) (lf 9298167915131978907694) (lf 3825655849) (lf 3825655849)) (node (lf 119311441748167) (lf 7969930278730879074340) (lf 119311441748167) (lf 119311441748167)) (lf 7986667575)) (node (node (lf 99517413531813) (lf 900818886352986164) (lf 99517413531813) (lf 99517413531813)) (node (lf 1564847) (lf 1130504671069667342) (lf 1564847) (lf 1564847)) (node (lf 140752589652176) (lf 9076861061328427384936) (lf 140752589652176) (lf 140752589652176)) (lf 141304358772929))) (node (node (node (lf 4630683653) (lf 3522875) (lf 4630683653) (lf 4630683653)) (node (lf 15906218149) (lf 138549740404776) (lf 15906218149) (lf 15906218149)) (node (lf 128107668906181) (lf 1130534361642156102) (lf 128107668906181) (lf 128107668906181)) (lf 1080992018976014504)) (node (node (lf 42334217707533) (lf 3375485) (lf 42334217707533) (lf 42334217707533)) (node (lf 134702322573461) (lf 7527028272577902870556) (lf 134702322573461) (lf 134702322573461)) (node (lf 12396644407632368042000) (lf 9002902895471056437256) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 1657386792662138960)) (node (node (lf 1237015) (lf 819740898585133084) (lf 1237015) (lf 1237015)) (node (lf 499755) (lf 9371954901322555981888) (lf 499755) (lf 499755)) (node (lf 6510288983) (lf 1153035864956862502) (lf 6510288983) (lf 6510288983)) (lf 7986913369)) (node (node (lf 88859811120685952419553314) (lf 1080973872671359048) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 680003) (lf 1130522263658627092) (lf 680003) (lf 680003)) (lf 1925315) (lf 3318163))) (node (node (node (lf 2617319431) (lf 3260743) (lf 2617319431) (lf 2617319431)) (node (lf 11745452199) (lf 123156980039726) (lf 11745452199) (lf 11745452199)) (node (lf 1925323) (lf 140754334449752) (lf 1925323) (lf 1925323)) (lf 62129722466349)) (node (node (lf 918828892453707914) (lf 1597456) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 31339772698647) (lf 8855256902879259574312) (lf 31339772698647) (lf 31339772698647)) (node (lf 1728659) (lf 7674584201973245181964) (lf 1728659) (lf 1728659)) (lf 16175177937)) (node (node (lf 33537050976269) (lf 864783498371137576) (lf 33537050976269) (lf 33537050976269)) (node (lf 4362575917) (lf 1130485978969063432) (lf 4362575917) (lf 4362575917)) (node (lf 2056413) (lf 7969885260326791331908) (lf 2056413) (lf 2056413)) (lf 1040507)) (node (node (lf 31338833174537) (lf 11543085072) (lf 31338833174537) (lf 31338833174537)) (node (lf 13758931077) (lf 1130538756467507222) (lf 13758931077) (lf 13758931077)) (lf 15906709733) (lf 3260685))) (node (node (node (lf 13355901063) (lf 3375457) (lf 13355901063) (lf 13355901063)) (node (lf 16174669993) (lf 117659958689846) (lf 16174669993) (lf 16174669993)) (node (lf 121509793800333) (lf 1130538762775740532) (lf 121509793800333) (lf 121509793800333)) (lf 139104127393965)) (node (node (lf 44531361898509) (lf 13087653934) (lf 44531361898509) (lf 44531361898509)) (node (lf 135802505339063) (lf 8264925065921484406828) (lf 135802505339063) (lf 135802505339063)) (node (lf 16443285653) (lf 8560181044298291658772) (lf 16443285653) (lf 16443285653)) (lf 8389566579)) (node (node (lf 6509797393) (lf 900827139401121836) (lf 6509797393) (lf 6509797393)) (node (lf 12684992669) (lf 1130484879725854732) (lf 12684992669) (lf 12684992669)) (node (lf 1810637) (lf 9002947965552190685254) (lf 1810637) (lf 1810637)) (lf 2089087)) (node (node (lf 12416524453) (lf 810742494416699408) (lf 12416524453) (lf 12416524453)) (node (lf 48933166964805) (lf 1130512369261789222) (lf 48933166964805) (lf 48933166964805)) (lf 7449927751) (lf 3178789))))) (node (node (node (node (node (lf 548871) (lf 3162407) (lf 548871) (lf 548871)) (node (lf 128104447385737) (lf 1080963973643681808) (lf 128104447385737) (lf 128104447385737)) (node (lf 44535120453641) (lf 1130534359494672422) (lf 44535120453641) (lf 44535120453641)) (lf 16040927463)) (node (node (lf 22541129293829) (lf 3228003) (lf 22541129293829) (lf 22541129293829)) (node (lf 16174817449) (lf 112163071557696) (lf 16174817449) (lf 16174817449)) (node (lf 8707854107422429315212) (lf 7305577260705321746440) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 9298226494919463764140)) (node (node (lf 44531361882121) (lf 12885450816) (lf 44531361882121) (lf 44531361882121)) (node (lf 135801968320663) (lf 8265060173910305767468) (lf 135801968320663) (lf 135801968320663)) (node (lf 1098999269451923604) (lf 7305658333195195957270) (lf 1098999269451923604) (lf 1098999269451923604)) (lf 16443662517)) (node (node (lf 319523) (lf 1080971124496269356) (lf 319523) (lf 319523)) (node (lf 8523358271) (lf 1130517865075179532) (lf 8523358271) (lf 8523358271)) (node (lf 16980353181) (lf 1153049061244076102) (lf 16980353181) (lf 16980353181)) (lf 14093884496544365527102))) (node (node (node (lf 1597587) (lf 3473717) (lf 1597587) (lf 1597587)) (node (lf 59926403964965) (lf 131951865233436) (lf 59926403964965) (lf 59926403964965)) (node (lf 128106595147973) (lf 1130522266879852612) (lf 128106595147973) (lf 128106595147973)) (lf 7584161833)) (node (node (lf 9597722763) (lf 3375473) (lf 9597722763) (lf 9597722763)) (node (lf 31339638579221) (lf 123159664394326) (lf 31339638579221) (lf 31339638579221)) (node (lf 53331750395977) (lf 7674674271766769500168) (lf 53331750395977) (lf 53331750395977)) (lf 17114718443)) (node (node (lf 1243008891726479364) (lf 16912769148) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 106115288719541) (lf 8265006136212335362102) (lf 106115288719541) (lf 106115288719541)) (node (lf 135804250415255) (lf 9076734923155465437220) (lf 135804250415255) (lf 135804250415255)) (lf 140204310421687)) (node (node (lf 125906229502117) (lf 900819991971561526) (lf 125906229502117) (lf 125906229502117)) (node (lf 1441187619047702584) (lf 1130531059349127182) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 106994141370981130044981282) (lf 1153056760375722092) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 1157564759124345056))) (node (node (node (lf 13221568645) (lf 3522881) (lf 13221568645) (lf 13221568645)) (node (lf 8707709974640019669132) (lf 117659287601196) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128107132035209) (lf 1130531063778312272) (lf 128107132035209) (lf 128107132035209)) (lf 15906726091)) (node (node (lf 81000834017453136398098436) (lf 3506557) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 134702591025317) (lf 7379472340983537303592) (lf 134702591025317) (lf 134702591025317)) (node (lf 16174948557) (lf 8707800026287440527368) (lf 16174948557) (lf 16174948557)) (lf 141303419363561)) (node (node (lf 10256777044238822162438) (lf 918820090991370268) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1564861) (lf 9372081006510169096264) (lf 1564861) (lf 1564861)) (node (lf 123709622509769) (lf 8560172056890246201400) (lf 123709622509769) (lf 123709622509769)) (lf 7852597337)) (node (node (lf 100616656707719) (lf 1144024269602144328) (lf 100616656707719) (lf 100616656707719)) (node (lf 1613893) (lf 1130538756333289492) (lf 1613893) (lf 1613893)) (lf 1876069) (lf 3482023))) (node (node (node (lf 2617434119) (lf 3490125) (lf 2617434119) (lf 2617434119)) (node (lf 12819226767) (lf 105565196386356) (lf 12819226767) (lf 12819226767)) (node (lf 59928820162573) (lf 140754334580840) (lf 59928820162573) (lf 59928820162573)) (lf 132507057873101)) (node (node (lf 9961448974183116652550) (lf 109962102112272) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 65424633159703) (lf 8265042157312772997160) (lf 65424633159703) (lf 65424633159703)) (node (lf 14564352149) (lf 1153012773467504652) (lf 14564352149) (lf 14564352149)) (lf 9445818464107210014928)) (node (node (lf 120956816359564) (lf 918841537642201128) (lf 120956816359564) (lf 120956816359564)) (node (lf 8389107765) (lf 1130512367248523272) (lf 8389107765) (lf 8389107765)) (node (lf 1810525) (lf 8560226106682844512324) (lf 1810525) (lf 1810525)) (lf 2072701)) (node (node (lf 57727112224777) (lf 13422362640) (lf 57727112224777) (lf 57727112224777)) (node (lf 12027736542807803314182) (lf 1130512369127571492) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 15906676933) (lf 3424531)))) (node (node (node (node (lf 1106053) (lf 3309863) (lf 1106053) (lf 1106053)) (node (lf 128105521160329) (lf 918844280247222288) (lf 128105521160329) (lf 128105521160329)) (node (lf 48933703852101) (lf 1130511270958104632) (lf 48933703852101) (lf 48933703852101)) (lf 16577847527)) (node (node (lf 79791760605864921497911300) (lf 3211625) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 131954281660588) (lf 138551351017536) (lf 131954281660588) (lf 131954281660588)) (node (lf 16040730823) (lf 7305586267904576503816) (lf 16040730823) (lf 16040730823)) (lf 69826572574767)) (node (node (lf 1543675923) (lf 13423370312) (lf 1543675923) (lf 1543675923)) (node (lf 9076626847213796245654) (lf 7527091332868290822190) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 65426915254343) (lf 7674593222366639472676) (lf 65426915254343) (lf 65426915254343)) (lf 1135041812513980596)) (node (node (lf 1466531) (lf 819750800632234030) (lf 1466531) (lf 1466531)) (node (lf 12953575607) (lf 1130534357749841932) (lf 12953575607) (lf 12953575607)) (node (lf 1843297) (lf 9003056057440805912656) (lf 1843297) (lf 1843297)) (lf 1153061709118554302))) (node (node (node (lf 1409359877) (lf 3522871) (lf 1409359877) (lf 1409359877)) (node (lf 11068532865973856059404) (lf 100066832859176) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 114912455614601) (lf 1130537660042870852) (lf 114912455614601) (lf 114912455614601)) (lf 132506789388457)) (node (node (lf 13624270987) (lf 3252619) (lf 13624270987) (lf 13624270987)) (node (lf 64324987297813) (lf 131956428636256) (lf 64324987297813) (lf 64324987297813)) (node (lf 53331750395921) (lf 7969876220142187741192) (lf 53331750395921) (lf 53331750395921)) (lf 9372026984762366017710)) (node (node (lf 99516339626131) (lf 17046683715) (lf 99516339626131) (lf 99516339626131)) (node (lf 864792845495992488) (lf 8265060179407863906358) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1108004270019068102) (lf 7231952430489609371686) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 1144050111280365782)) (node (node (lf 8412490009117514285188) (lf 1008913531800387648) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12953559225) (lf 140754333843470) (lf 12953559225) (lf 12953559225)) (lf 1876163) (lf 1157564758318907584))) (node (node (node (lf 11074183301) (lf 3227973) (lf 11074183301) (lf 11074183301)) (node (lf 34637770711055) (lf 139649520484396) (lf 34637770711055) (lf 34637770711055)) (node (lf 8560226109437932765320) (lf 1130538760359821392) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 1941613)) (node (node (lf 95118293049477) (lf 3408255) (lf 95118293049477) (lf 95118293049477)) (node (lf 9002857885867424759972) (lf 6715425583125804515368) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123709085556937) (lf 8560262102494514708488) (lf 123709085556937) (lf 123709085556937)) (lf 17248952559)) (node (node (lf 14429642887) (lf 1080949679992627228) (lf 14429642887) (lf 14429642887)) (node (lf 1564843) (lf 9298240000213807661152) (lf 1564843) (lf 1564843)) (node (lf 761883) (lf 9076734934150581715000) (lf 761883) (lf 761883)) (lf 1693418338862825560)) (node (node (lf 8486285992611741450374) (lf 1144026466477916236) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 11953940559313576148996) (lf 1130511268676403222) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 7047258149) (lf 3211529))) (node (node (node (lf 10134560903) (lf 3342673) (lf 10134560903) (lf 10134560903)) (node (lf 131403384971407) (lf 123157382692916) (lf 131403384971407) (lf 131403384971407)) (node (lf 114912724082885) (lf 1108015258960576620) (lf 114912724082885) (lf 114912724082885)) (lf 132507057823949)) (node (node (lf 11745222795) (lf 138551552344080) (lf 11745222795) (lf 11745222795)) (node (lf 93696104703966975552176150) (lf 7896125290236420390952) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 16443482329) (lf 1153051256375050252) (lf 16443482329) (lf 16443482329)) (lf 16577896691)) (node (node (lf 12819030159) (lf 1135014319756378152) (lf 12819030159) (lf 12819030159)) (node (lf 12953559221) (lf 1130533257969762312) (lf 12953559221) (lf 12953559221)) (node (lf 8389369933) (lf 1153040265016705092) (lf 8389369933) (lf 8389369933)) (lf 14020088513050138345532)) (node (node (lf 92919941079177) (lf 16107044880) (lf 92919941079177) (lf 92919941079177)) (node (lf 15503794375) (lf 1130533259848810532) (lf 15503794375) (lf 15503794375)) (lf 15369543845) (lf 3211543)))) (node (node (node (node (lf 1597573) (lf 3391789) (lf 1597573) (lf 1597573)) (node (lf 7181017131) (lf 95667980976156) (lf 7181017131) (lf 7181017131)) (node (lf 48933166948361) (lf 1130531062167699512) (lf 48933166948361) (lf 48933166948361)) (lf 16577781927)) (node (node (lf 110512261111943) (lf 3178861) (lf 110512261111943) (lf 110512261111943)) (node (lf 3691405331) (lf 131954818023496) (lf 3691405331) (lf 3691405331)) (node (lf 16040681615) (lf 7969732104954111623176) (lf 16040681615) (lf 16040681615)) (lf 13503521126143666995246)) (node (node (lf 12013707411) (lf 14362632278) (lf 12013707411) (lf 12013707411)) (node (lf 35737953558581) (lf 8265006131814288850990) (lf 35737953558581) (lf 35737953558581)) (node (lf 103367511432038939215151126) (lf 8560118002699601379364) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 7986896951)) (node (node (lf 88255274378863047984037892) (lf 918829992434565166) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12819292335) (lf 1130484879860072462) (lf 12819292335) (lf 12819292335)) (node (lf 141302345441489) (lf 9076861048134287851600) (lf 141302345441489) (lf 141302345441489)) (lf 141304359002305))) (node (node (node (lf 2483134469) (lf 3391803) (lf 2483134469) (lf 2483134469)) (node (lf 130303739125901) (lf 117659019165736) (lf 130303739125901) (lf 130303739125901)) (node (lf 119311039013061) (lf 1130522267014070342) (lf 119311039013061) (lf 119311039013061)) (lf 8855486620552901755048)) (node (node (lf 42333143932939) (lf 3539321) (lf 42333143932939) (lf 42333143932939)) (node (lf 101716973740197) (lf 139654083887216) (lf 101716973740197) (lf 101716973740197)) (node (lf 62127843385361) (lf 7674737322161552801800) (lf 62127843385361) (lf 62127843385361)) (lf 62129856913489)) (node (node (lf 10537312389) (lf 783715955829489692) (lf 10537312389) (lf 10537312389)) (node (lf 105565532881064) (lf 9371846814931498893376) (lf 105565532881064) (lf 105565532881064)) (node (lf 1108003719927611542) (lf 9002839861568947552294) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 1144050110474928310)) (node (node (lf 30239724199943) (lf 1144019869408149568) (lf 30239724199943) (lf 30239724199943)) (node (lf 565315) (lf 1130511268542185492) (lf 565315) (lf 565315)) (lf 1892547) (lf 3195139))) (node (node (node (lf 1105927) (lf 3162439) (lf 1105927) (lf 1105927)) (node (lf 11142328842320922066958) (lf 109962840309806) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 1679563) (lf 1130534362850115672) (lf 1679563) (lf 1679563)) (lf 68726792478765)) (node (node (lf 774704907278172292) (lf 3539327) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 9002857885867424645268) (lf 7379517376979811090472) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1728595) (lf 1153049057083326472) (lf 1728595) (lf 1728595)) (lf 16175177961)) (node (node (lf 237595) (lf 1144000075715338268) (lf 237595) (lf 237595)) (node (lf 1126004373065187498) (lf 1130480481410842632) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 104576584825608356753915930) (lf 9076870042139403075640) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 1693417238545760312)) (node (node (lf 31338833174565) (lf 1135039060579942512) (lf 31338833174565) (lf 31338833174565)) (node (lf 112713432342661) (lf 1130531059885998102) (lf 112713432342661) (lf 112713432342661)) (lf 7852564549) (lf 3326217))) (node (node (node (lf 11208351879) (lf 3490135) (lf 11208351879) (lf 11208351879)) (node (lf 12953444525) (lf 105565330604086) (lf 12953444525) (lf 12953444525)) (node (lf 130306155323589) (lf 1130538762373087342) (lf 130306155323589) (lf 130306155323589)) (lf 132507057627309)) (node (node (lf 1433743) (lf 11275624488) (lf 1433743) (lf 1433743)) (node (lf 135802102669491) (lf 9371864816135868874792) (lf 135802102669491) (lf 135802102669491)) (node (lf 16443449493) (lf 9076861011850404134926) (lf 16443449493) (lf 16443449493)) (lf 16577880243)) (node (node (lf 1556622) (lf 810742501865848876) (lf 1556622) (lf 1556622)) (node (lf 12685058221) (lf 140746615382024) (lf 12685058221) (lf 12685058221)) (node (lf 15101305037) (lf 7969930297422576746566) (lf 15101305037) (lf 15101305037)) (lf 9445872513900345000124)) (node (node (lf 101716168335497) (lf 900812289282998288) (lf 101716168335497) (lf 101716168335497)) (node (lf 8486466154191170060422) (lf 140754334023716) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 7047274567) (lf 3473693)))) (node (node (node (node (lf 1204363) (lf 3408175) (lf 1204363) (lf 1204363)) (node (lf 15772000427) (lf 109961632350236) (lf 15772000427) (lf 15772000427)) (node (lf 57729796874249) (lf 1130538758749208632) (lf 57729796874249) (lf 57729796874249)) (lf 7047274569)) (node (node (lf 900812293645844612) (lf 3211631) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 16308936883) (lf 123158993305676) (lf 16308936883) (lf 16308936883)) (node (lf 130855844003982) (lf 7674593206973476683784) (lf 130855844003982) (lf 130855844003982)) (lf 16175194343)) (node (node (lf 945853788350218387) (lf 15033983072) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 4362543157) (lf 9371954891426951331886) (lf 4362543157) (lf 4362543157)) (node (lf 135804250415315) (lf 8560226089090658467876) (lf 135804250415315) (lf 135804250415315)) (lf 69826975260727)) (node (node (lf 125905692598437) (lf 900827139937992756) (lf 125905692598437) (lf 125905692598437)) (node (lf 17114325167) (lf 1130511268139532302) (lf 17114325167) (lf 17114325167)) (node (lf 140752589619408) (lf 9076870070726705397868) (lf 140752589619408) (lf 140752589619408)) (lf 141304224686305))) (node (node (node (lf 4630814725) (lf 3350935) (lf 4630814725) (lf 4630814725)) (node (lf 12684992653) (lf 98967589650476) (lf 12684992653) (lf 12684992653)) (node (lf 119310502109321) (lf 1130537660177088582) (lf 119310502109321) (lf 119310502109321)) (lf 1925227)) (node (node (lf 42334217805837) (lf 3391869) (lf 42334217805837) (lf 42334217805837)) (node (lf 103916265447589) (lf 7895990175650529263644) (lf 103916265447589) (lf 103916265447589)) (node (lf 12396716465226405969936) (lf 9076689871766028861448) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 1657386792527921232)) (node (node (lf 1252030384766599174) (lf 864780749122306076) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 516147) (lf 8855355999663247949896) (lf 516147) (lf 516147)) (node (lf 5973401673) (lf 8560262118987189125158) (lf 5973401673) (lf 5973401673)) (lf 7986913337)) (node (node (lf 88859811084653856798556166) (lf 1080973874818842696) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1614019) (lf 1130531059751780372) (lf 1614019) (lf 1614019)) (lf 1925283) (lf 3326211))) (node (node (node (lf 4764803079) (lf 3293511) (lf 4764803079) (lf 4764803079)) (node (lf 11745452175) (lf 131953073193006) (lf 11745452175) (lf 11745452175)) (node (lf 1663115) (lf 1130533264412213352) (lf 1663115) (lf 1663115)) (lf 68726792233005)) (node (node (lf 918828892453707908) (lf 85766403489808) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 65424767508519) (lf 9297978760649094119464) (lf 65424767508519) (lf 65424767508519)) (node (lf 16309215443) (lf 9002749775282748817420) (lf 16309215443) (lf 16309215443)) (lf 141303419314385)) (node (node (lf 85837127663780156267462668) (lf 900812295390167080) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4362575901) (lf 1130493675550572552) (lf 4362575901) (lf 4362575901)) (node (lf 1728715) (lf 8560181070686570725444) (lf 1728715) (lf 1728715)) (lf 2072827)) (node (node (lf 57728185999399) (lf 11677319184) (lf 57728185999399) (lf 57728185999399)) (node (lf 15369543813) (lf 140754333909014) (lf 15369543813) (lf 15369543813)) (lf 16443580645) (lf 3326221))) (node (node (node (lf 13356032135) (lf 3490145) (lf 13356032135) (lf 13356032135)) (node (lf 16174817455) (lf 123157516910646) (lf 16174817455) (lf 16174817455)) (node (lf 130305886822541) (lf 140754334679156) (lf 130305886822541) (lf 130305886822541)) (lf 9298240007368016167116)) (node (node (lf 1140973577) (lf 12080930868) (lf 1140973577) (lf 1140973577)) (node (lf 101717107859607) (lf 7527082324569524437036) (lf 101717107859607) (lf 101717107859607)) (node (lf 1098999269854691524) (lf 8560226080294565445652) (lf 1098999269854691524) (lf 1098999269854691524)) (lf 8389566565)) (node (node (lf 6510092317) (lf 918828892922937388) (lf 6510092317) (lf 6510092317)) (node (lf 16980091053) (lf 1130494775330652172) (lf 16980091053) (lf 16980091053)) (node (lf 2072797) (lf 9076734941847163109446) (lf 2072797) (lf 2072797)) (lf 69826975227967)) (node (node (lf 11342749833) (lf 819749693805658128) (lf 11342749833) (lf 11342749833)) (node (lf 57729259987013) (lf 1130517866820010022) (lf 57729259987013) (lf 57729259987013)) (lf 7449927719) (lf 3195173))))))
set_option maxRecDepth 524288 in
private def p32729 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8fc0b08ee49e7b061c2fc85a69e770edc2eb83ce9e7320fc4308ea89e6f0ab40954f358e963492799c6ef0bd61712798cf231e4a050a797c05b028600140484f2d85ce3c22795c74d0e8e34541648d249e5300c40168cdc9e4f0ee41f481411e4b3c0442e4f238c02144c1f44f2191263c7e0488f1d90f61f5278dc06f013d0c4630a807307ed0c3e187834d06213c660208ed29e2f01840a04f158bbe18e2731c1851cc53c260c38f089e270554009809a81c7038c405c80b1e2322bc3f14f0f8a4a0fda786c18703ba06fc785ce9d01213c262fc806703813c1e0c3810f05ba0704782c1431e072034780c8a10fe10d26107844901450b5e0d0813b05a70b5c1a482d29bff01fc6ff4eff899a1672267c4cf1de5382e1cf8e0a9dfb10e42f086329df7010404c801901b53be60c4804b03553bde1918a669deb115c24e4ef38aea1a262a485988d0b1a242d586849de31d6c2b780bd1cbe197c1178eef918a206e456881a917f1c043b588bf118a230445688a910361aec084822e9ddb223445c88571d553bae2f781b29dd316040b34ee789d61592772c0a701ad3b8e377870e9dc31bbc2f5870e9dbf0d1c0bb4edd81da00a20e9c399073a074a76dc5ef027206ca6f2cde506ad3b661c981769b7f09643ae8dbe9daf20fc44a47b58f6a223269cc5f70bf234e20cbc185006e08a40cb4ed58b0205aa769c0a701b53b063b0875f0f551cde05381768e671ccc2da87369bb337642b2413182623b02768c61703a53b3e2ad849a9d9b15d42cc4ecb822a05d2764c57b0b3120f61a2884910793b1e17688d1105722d44154ec58e3a1c645414ec38c1e1e243984ec18b0205a2706c39d1c193afe398872f060e14c275ec3030a61395e72b818102fa287206cc0a701b13aee0c6821d00513ae67548eb79d1e024a75ac05f1d213ace16f81c09d631f343dac7b51d5f215c7544ead80361712755c6051d530ee41f34ea7820a023a752c3b900d60fa2751c18b0c2617123dec80f0f7a217c1f54ea1830e0b9c0458e9f83823a766e087cc9d37101c7434e998f9a1ed442b83e68fff1ffc74bc8bb0f9d3a565c9815b178d3a4e6e0888c9d1b138c2b24e879d0e3a340474e9187720f9c0478e8f90ae3a3645c87cc9d17313439d8c4e9d13107c2028b66978b30741548bc49b6b1d6c6da46f58b8a1d8c37a85649d0f0ee40c3880710ae070438e83e89d0b10f43194e838c0e18d20cdc1851bea066a740c5490f6122ce1c283a68ea7230c3a987c58f8a22ca73fc3b7079939f63fe8e7b9172215a73cc2df15ad39de0c281969ceb05ec546476b8eb61daa739c06f013527d60ad89f49ce313942b247698eb61da2737c75b06ce1daa736cdc715091bc63b186f09cd70edc2e68411079939a622b84829ccf08d41ab4e6589d21592378c6f10ac9398e15485cf0076066206fc70d0eed03761d0878e8023037400880de9cc315f41e984829cbf0dac32f876e9cbb15bc32c8db49cb71d843ce8e59872a1e3a72bca2502f62a2a3bcc5830ef1395622e87650d4e1e3c1a7864c9ca71d7c3bb87790dde17942e24203831201142f682c7040606c2051c0a3001e0282728c06f01411ee600687b90f6d21f66d7887c9c9f0e7c3c84e4d83160bfc0fc81d09c97173c0cb47c187821f02724c4d90a65391e371842d0c75391629183f69c8713a4720c4f90ac938fe0c5860d03ea073a71ec3071c3938ee37085df0c6938e630a86ef06061cd271bc57d090938d614d830a9c670ab46924e31844a0a3a717c84d079d38b608a81548f231d843c84831914220c2715c4d90ac938a62be85649c4f22ec3f4489d91722272712ce1f111d388e2f7805307c1388643d88529b871b8c6e14e1f91761ffa70ec6ef0e69201615183308f83149421583f684c31f04402425d84c209741ab4e1b8aee115c26284829c33185c0e84e178316074a70ac4cf0b311fe62bd87f89c2704dc09880289c2316ec3874e0f8afa1402706c0f702ed382e3b086ad0f1d38260c5861903a51f6e45787da8fd71fac0954e0790a2381645087ea913322bc44c4e038ebe1de2700c8bb109937fe30c81d09bfb2264457884e90e3233443848179182205a43bc88110ed37ee3e288749bf316146fbc37302d537d6429887b100503562c280d49b5b36b44254df18b0e37c26f9c84d1176223a6f8c38102d537be38083670ed937b632286809197232c35d463d904a22d4461463b8c7616a431e4deb8c1e1cc23e1c8bf0cb61f0c45486be9197232c46688a69157374432d88c50d761f1e3e388aa9ba30da46e84ddf9b5e22f21b2c3651bbd37a6068816a9bcf06340c783569bcb046c0144de38ebe0dfc33e877a9bc3189c35e4dc58eb637126efc75b0ae61c043b647f591821fd26eecdcb074d376e07881769bb304740ba4dd79086208e46088229bab0f0c1e285649b6736cc35f4dd38cb608ba6e8c5730cb61dba6e7c21b06ee0d5a6e6c75b063e1c041d3876b1b9736c44214dc9863e29a26e3c9e702f6287a6e2c5730ed9370e10582909b8322e4403484791ae0e9c3e5c7cb108d220e3da88830b4d36fe6dd87869b7b09646ddc8d3104322b44104db984b2229c40ec8cd103936de08a80289b6b1aec3b78db3915236c646088be9b5f23344654dad9172220a06ac0d50ff30df40b547c98f921fe26d5c45d0935) (ReplayFast.packedGroup 6 0x3eac2f08d191f5a3ea27d5cfa11a1e017c7d58fad909a22ec7d34fab8c7210f468c8f6d1f530ee41e74fa790b23aaa7d2cf5f01193d8e2d686e90c6a169c3658f629f47349c3658d230c821c542d34fa180be0ee40c5860d1c9a074468282d90602349c79185131f23215c42e88b911421f343f8808d000a050a790cd1b00be0ee40ea81dd1a1e062c30681cf1a72098c1248d2319e617f41f3885710b622e445787cd0fc6039c001808c8013347c0048f211f223e7e68a8f978dae182c2ee8f969f27061c02e8eb38c063aca7c8cf931a3a3e447ccc7451a4d0256049800101293e4630585dd1f32343c02e80930f9e22ec4268f909f3b109c3194f9b860207427cccf990002016c04a8d050f9e14b418388bb109a3dc27ccc0930f9e22ec426860b0bba3e4669486d31f2218ca7c9c60b086217747c94f958a1614447168d049e43347c79080089f2707143194f219a3617747908d151f26343c7ca8f6d1ece182469486d31f2f082c31a4f958c0a3ad27c9c5dd0c1a07e47b9c1c50c693c8602f8f211a3a3db404787d7107e21847bd805f1e4234747b6808f0f9e22ec426860d1eda0ee42ee81c51d0a3dca0e2c6d31a51002e39a83071a09002668f8d21038a002c687805d001234540498f8f8f9e22ec4268f8f1f23109c7c58d189f1f182c7c58d190bc23e3610586389f170edc75b4f8988e61592004c0091a3a01740498f858f9e22ec42687d510f6203c02e87450e9634a46938d250dde177c35282d905ba3dc42968d048d4b061c30581c10bfe348c36387890c660fb4397400b9a42002468e860b03161a9468a81f903a20c04693873d00151a963528d209ee3182c1e083f70e6a109c3778d191ede349274bce9710993dbe0198f3a9d6f00cc1e746a5801234742fdc74b001734a469285df1f01002630583c108620fdc29285231a0a349c02d80930f9e1f5c3ea87cd117620fc43d88b9110a229440787ed0012343c0c3860305ce0702004c60b078210c41fb85231a4e1494682818b00120b641708dff03f23452004c60b078210c41fb85231a4e1494682850b0316002468a81f9039e18ec12486b10d4a348c32085fb0d2d002602d873f02863494694800b0012177c31986b10d8e348c32085fb0d261c4c2d341c59a3e346c75b8d1f00be3db404787d510f6203c7b782d91efe343c30687d7107e21841dc8f711a0a3c8c6938f850bfa348c69487890d8e3e2c0e286350b5a3e227c5c3b90d5e16ec7c4c3e51f0f142c3974f859eda3ad27c1c4f31ee53dc602f8f6d011e1f5443d880f1ede0b647bf8d0f1ee2349c3008eb49f0318340fa86e10c693dfe0c3860503813dbe02f8f6d011e1f5c41f88611ede3dea7bec60d1c993dee7558d0e9ef3348c7bbc7891a513dd627a8f73879e34627b7c60d03163dba7b8c60d03160c1c7b7c1f503a13db6019802f19f23d8627a8d189d3f061c16e8e9f01253ade68d805f1a3a3c8468a8f611a1e062c30681f903a20c0475b4f619ec2346a790c05f07721d143a580931a52349c69287d70faa1824377883f10f621844078f6b1a1e3db41838f211a093db61dc87351d86142c69185fd07d13dae1dc81870c0a07041f482d91ed3142c39a4f6180be3d827b3cd1b1a3a017c75bcd271d6e3aba7b2c85f1ea206fa7b1c6411a453d860498f5f8fae3d7641f88611d553c8628883e49d5f0ee4300850f07d134e61328e3e828f051c69c83f91d5e32540398d1b081234742798f5c9d5f03fc2068cf300f2346a69cc14700ae3abc64a807300de01c40368d1b1a0a343c69c8cf307723c840ea81df1a2a028c21f8d1d0a220fa4793885d021e228467c87f1028a0b6479583329e433c8468e84f3087e3d7669287491a2a3d2610480a29d5f348402b80ff19e601dc03c80751a1e34e468d8d0503c23abc45c888d0c561ac43598d231a523ce47a44f4b874205d2790c187077214441f4885f10f6203c44981bf0c5609443588d231e9234a20a3cd2100ae34640a38c950066106407f8cf300ee01e403a8d0f1a72346c68281e11e423d2a7adc1e10bf2024469487d70faa20fc43d8895101e18ac35886b31e92348a7acc23f04660d5a7abce1d1a493d4e70088589ddb094469141479a32187402b8be900e601bc0388d1b1a72341468783ff030e051c002803d007233e466e8eed1a2a0824051844b09ee349439d8d271a520ecc19b833505820ae416c82fd06ae08cc144824903863ce679c88109e0720fc4304eed830e0b740ef813f1e0607020a3cd1900e6346c1ff80711a1e01bc6828d39076e348402b8eed03aa077c68a8f531a4e0b9c39d8f230a263494694885d0766228419b87f10592051c0878cf89ea701bc0368f531eab0ecc6944f53866a0bf40b84f5190f6203a7a7c5111e9b043c7934eed87fe3bb47a5c18707fe0edc31586b10d66348c6948f491012204445d883f110a213443083cd07d23c8c329850b1a4e169c30787890dd21cba7a4c18703823cb40df82d91a4e092430787891d863d1e2dd86ae9e8b090406d846108fe346401983cc9e87003c00c85c91a4217341208d1908fe036a75cc07b1a1e01f468d860500de3254205807519e6015c07f8eb88a4314842b24f419cf6223279fc3031a4d05be0178cf9022a00cc68c83bf1e5200ac5f480ff19e6029c014818f031a05840b7835682c3)) (q (ReplayFast.packedGroup 6 0x70c16c83348d2705bc7c48d0f03ba345404281d501fe33cc3498fa2846708fc1198267009a37927e9cfad05213e8e7d58d1b1a4e3e1c68286050772061c5f482d905ea0bec7ac8fcf0492097c0e18357101220441d788bb107e0a4c44288610dae0fa47d18d209f9f0bec17a8f59014e0a2414683af0d96379c1ab8dab04453e1e1dc82e70a263c8c42e88a10fe20512349c0a71a36077468a81d501062fa43048fa91a423f4c68e86930606228c37086cb1f0e0ebc1d4827f050a379c06e8dab0e62088c37b8356914718d431d85e108991a4e30486050772061c6828fcf0a220fa442c885f117621ec442884d11463d8c7c587311a321a4c2f086349fa718240ee8d1503aa3f4c18185270e6a387419a815506661bdc1d7811505a93f4e0ee8d151f0e0ea40ba4fd18a161cca7e7c2fd02e93e1e0ea81dd1a2a0cd416c8337053618141dc818717d218247d482fd1a423d6414482930492070c4048811117620fc4428861114a3d8c1f486931f0d3f3615182c119f2043c0954f8982de07540c5860d1f12073a0b7c16f1f8b017402c8fc51a1d05be0b78f8f820a3372726c20b1f4105be0b78d1b1f9239346938fb71a1e180c0c380910faa21ec40781c105be3e3c68a4f0b9e1607027e5c7cd01213f1e30583c11f8d3f261e08be9005600cc0178d1919f2178421383e108fb11f42398ee69f8f10c47874fc599e63f0e1318e3e82df017c7268d271f6e343c7df8d0502de017c7db8f9f1a1d3f0617a83569f7f0ee41738f231efe3d467a8885e9f6f38fc7c4c2631f0b03fc679447f88fe0f82726ce4d1a1e01747db8d1b1f123e1468a8f8f01213e261e0860917d200ac0198f291a32178421383f707c214a423e8f889f0b391468e805d1f0a02427cec5e11f393ede7268d0f00ba18147db8d1d1ebe02440028fbd82de34142888f269f6f3934687805d1eda3e7e7af80909f2b18141dc82d906063dfc68288110a2220fc43083e89c9b18240c58e4d1a3607d40e88fbb060e346468283b70066016c790c0910f9e22ec4268eb69c8b0f0430484311c8939360c5860900be07d40e882d9060e34147908091000a3db468e851102861fc4450885d1c993c8602f87d71ccf20fc4308e4d9a720716691800b8bfa3aa2004cd1f0012002c0ea85c71c9a182c7dd81c50c6939367908d270016393468781dd1a2a01740ea85a11a363e5436b8e6703aa077468a8f950dae18ec21e8d190bae34947cf8d289f67097c11a80ad04453e7e1d98e809f2b349c02e85a50b4234842e885d31a4a34642798d1d1d5e217c43d880f1f023dc67d68f709f030b647d54f718386092469483b305213c860058e4d1a1e077468a81d50b8e16845f486091f5218d431c8d210dc21b2c2e885d31a4a3464377843d084e347468d8fb30e62396419a4e4d801607542e3818b0c1a074431a863905b23dc46938f211a2a39346828f81038b34642e981c51a413e0621e84271a3a180468d4f219f3234742188f209ee318340c5800b03aa07447d483011a4234542e98f211f763462743c5d71a49024e02f8eae801716942d0800b1d0e3dc46938f811a1e017404987d510f6203c0e082df1f3d3dc62d0800b1d0e16947c08d0f00ba024c3e787d5117621ec426880f03820b647cb8f711a2a14b474f8d049f033a1c305800b0b8e3dae0fa8f809ed31dc43878e811ecf0a8c1d183249d0f346c02f80950b423ac2005c5a50b4234842e885d31a4a34640058fbb09e634747b38d271d0e01747b48d0e9d0f024c3ea887b101e3da468781c105be3a1a7b4c1f90e8a34527b3c60b077e109c1fb8fbb17d214b42948d0500b639046878e9f1d0f082c68a4e41877e062c799845d1c81002e2d08d1b00be002c30686091a1e349c7b38f6d1d0d002e02f8d210ba634642e88d2509e6347404a87d7107e21847578d270dde168c2d087d70faa20fc43d8861101e0fa47b5850b0a22002c68740099a3e3da40044f91884e18da7b9c05b1f6d18063008f909ed33da42ee81d51f2a182c7b94f959ed23ea469381d51a36017c3008fbd0c1a343c0ee8d150dae3e54733cd1d1d5e217c42b887b1172203c3e68fab030e0b640e182491eaa0a2c1208f2901191dce45d88850b4d1a0e33f86830ee6399a740c7711d013ef62ee81d51ee53ea62ee81d50c123e0636b86349ed33da430581d51f5234747c08d271f5a18d42ef873d1a493e060ea8fbb1a3200cc7c08d0f00ba3ed67da8f8a9f03182c0ea818b1f0207427ddc60b084e3ee62f086389f030c1c682805b1f0217842ef8d191a4a3ede0198f3b1f6b3a5c0464f819f0234a27d4cf6903aa10c47d0cfad0c753da668d8d2103aa3c8468a8fa11a1e3da430386091a4619047d44fb189e634927d4cd270c0a061c02f83b91f2a3474757885910ae22ec45c88850f9a169c04686eb006600bc6928d1909fa33e27cac05f1eda3e927b4c1d51a423ea468e81d500be3ec47d08d0f0c0a3ecc0c3805f07723da4046802f19f23e541f4885910be22ec43d888511463d8c3988693006618d42f08d188d271df435886cb1a4619043494f6987721f3c3eb88bb107e22144308f631ed20fa27d9c2d900be3e4468283031f63349c757885711721f3404680331a3217847d7c6351f5b1b846944f9180be0ee42888f9107d13eae7aa83349f533db47d08d0f00be) (ReplayFast.packedGroup 6 0x2402b8d1f1a360ee4088808100de01c41078d051a1e18141a48d1d0a220fa442e88a10fe23e040a240819a3e0024040807519e609b46878c950222015c12f80ff04160a2442b88b90f9a347464a8d1b011a00cc68c85e11a520ecc37083351d063bb478142899a3a346c757800b1a4e348c30486cb1145097e68d8f6d1ebe058607f808c810309b46828d1b1a1e18140c381110772015c300826d1a0a346c6878605030e04441dc80571c0e02046938f2305ce217c43d880f1ee1020664a8f5d020a33747038f6d04da02046828d1b1a1e18141dc805702c2142c1f48859117621347a687ed19f105863048c951eda346c1368d0f0c0a061c08883b90036003c00c8be90bf6058412f82fd05ee3d541ab80f505120a3411183b30dae16ec72a872e84bf006c00c8333066a1cd415c83a90b763d641ab825f044517ee5f485fb1eaa3b94769858502d20ebc1bc83369ebb32547b6826d1a36343c02b8fa49c0f32547b6805703aa02443eb883f10c2381a798c6ef0e5d381e02b8d1b04da3dea6d6cd231eee1cca300cd1d0a220fa442f887b101e082c3008d2705ce3dc2300c6091f5a228a2fdc6091c3a1cd469285ad0c7218d421e86d71a3234842eb8f631b5a0f3a136cc9500f634147038d1d00ee33cc08881f90c1a346c02b801b01fe14445f485fb038e000c67c860106660cd40e682b905820e44124835704da348c75ccf870015180616c83010c02349a703c1111eda01dc679807b1a0a07e43068d1b00ae006c07f85fb87722fa404687d7107e2184791800b1a4e348c1808333066a07341b7839104da0d5c15c829f19f21cd428581c7805e071c0464111822234542fd8d1d1e16025c71d45fb88923c2a0a0c20d0145044668a8d1b00ae32540a08d1d0bf6343c0ee81111a0a3ae468e41118a2204422fdcd1b192a050468e85fb1a29050668a8057028201ec6878f6d03ba3e7a0a0cf6d1a2a015c6828e071a1e34147b683b900ae01dc67980ff011a1f3c0a088bb109a1fb61cb8f7482830ee402b87cf0fae1f3445d883f1172213443087ed1e46349c0a0843d1a320f3c1f2c5a11d51071e3eb883f10c20ee41f2414199f2043c30680570f6e3c5437781c70e6a142c0a0411187720442743c51305c23cc2733c39302e104460ee81109c0f07740488e9d014128de2f085df1a323dcc69241118c0a3e9c050c2dd1efd002668f8009192a028421a8127022107ae70381ea8223182c1e0843507ee3454733860b086a34140888d1d041a18e42ef8f5c8223345430583c1086a0fdc2858e451a4e02dc67c81110a133c5451b411183aa07ec68780670c063c1a05bc043013502860048c951a3e346c1dc8e87041e0d2405080991a3a1104009802b0082346466e80b71efa0444687806b0c0a0fa442c88bb109a14241e583cf1a4a118423485c71a421b5c31a85b30cfe1dc469440b78012325468f8e87041e02842208d19069202da743cd15041a3a1c0504f5d9e6a3452409c06b10263dfa79fc18b1bfd399e2968d271f8e399a785c20d1f4137de3a58d1c946f349468a8e451e15142601580471e763462282c5050ab21422413c06b1f45204e7ae88108f6f33e468a8d2505a60ab453442b58b0237da093c20f01450446285850f1e7e055205bcd1d1a3e002464a820f1a360ee468280690a2204440c3860507d2216445d884d0f6e1fa404c802b0086010467c8cdd021e003409380b7079507ae01c810f02b6049a088cd1b1a3a341428880691a3e002464a820f062a0ee4687818b0c1a074416c83011a4e14d47918a3710ba07ac39e88a1102634943f888ad0286209c088810f056a33e41648a6c9e0718140c382d90606070c69388111e063aba7d4c041013d3e9e7a883e89f2f05541cc81769f0f039c788885a9ed71cfc6924f4f909a22ec0358fa69e171cfc6934e878892347471dc7450e96349c6948d250c1238ea733c7451a3916962208fb8810b22e43f640099a3e02140044233892a1592042c5a5046602147cb8d210ba6214e68c820b1f75169668a808504663a1c42980ff19e63f147e180911a1e1f5443d880f1cce3acc68285a51a4d3a1e0ee8e871a1d1696429860b078216942d0852d07ee109c68c85d71a4a1bbc39a82d9060e343c02e8f0a9d0f182c2e381f51ed63eec7de4e678b4a168423fc2dd038111361df804d08fd0e5e27a84f71d0e3462119cd1b00be02140418be91cce07547db8d0f03ba345407f810519e6337405383971e9e349c7c38fd51a0a16dc2dc8d290dc20ecc31d8291052608cc2264f4f9a3a075468d805f0b8e16840418be90c123ea431c86351a42113437086cb0ba2349437784fd19f23d3c682830301ba1cc21cbc1dd1a2a075468d805f17d23f246938f871a0a3f547d58fcf072e0bd412f8f5906ae0ebc19b829306f218b47364fd583aa171c7d74fbd9f7a34827e4c1d50b8e3f227e9c2490d2d3f263048fa90c72348421e8fbd8ba63462733cd1b00be02142d08e67000a3db47de8d1c9ccf017c0488f890fae399c6874fa39d5e3d447594f8980be3e7a794c457093d3ace0c38eb29bcb33cc07c8cdc90a73f247944085810a3e3a349c6410cc505be70383ce810b05bc0ea86931f7634647c48d0f03ba34540428f8b10a621ec4078de51f093d5617b82fd1eb137967aa81871fa609241348d230bfe))) (q (q (ReplayFast.packedGroup 6 0xfda7b9c7cf117621341cb83c1192a002403f861907ee109468c8f6b876e3ade2e68eb69067002468a8eed192a20cc02e805b00b2343c6828cf304c63b42419c8331ec73d8c64a4833992a0024419805d00b601646878d0519e6098c7688eec90670e5c00487d510f6203c4198eed0c2a00247ab8f6b05b20c1c6918d0f0be63da60c381c090670e5c4198d0488ff061c2fc847e90671f5443d8833101e1f5c41f8895078200243a487431a4a349c69486150dde3d5c7b582d91a463c242f98d0f00fe0fdc2128d190b9a18ac35886b31a4217947b44f718c923eca7a2c3b905b23d147bf4f6d8396184c13184a09ecb061c00582511ec90e5e1cb8d1a9e8b204441f8f449ed700243a48d251a521bbc3c4c7890e5d3d8e7b680909ebf03e40474f4590c20f9a768c07b03160c1c7684397992a017c7af8091005e0e5c67c41c584ca07127a1cc95001200647a18f45028d3d5e00487491ead3d7e64a805f0fae20fc4308f5d80123d562fb8ea89e6b3cd40044f079e0e00227a6c05b1c820a240404f0583163c1279bc009031637fc1808f358e82349a077c0ef00513c8628883e89e0f1d3468a4e559a3a395468a487980ba3c1c0c58d0e90eb0edc2e683ce8aaf155c43a88b510f10ae615c8d269e17109468c4f0780ba016c6878d051e0b0bfc6ff4f0381561592776c7431a4d3b9e27a844e9daf01d40bb4e558012393e3a48fb09c9b185c7cd46478c8e1592720c02f012138ee3b8867e9c671f5c76b862a9a3f13cc39d8d2490a71ab47274397801210341dc84f5072e34640198f2089133a5c04842b98e7609b627b8d248103043c0a140099a3e00241fc82b9010232541078fa08103347c00483f9010207547d040818572347c040800904da341403e8fc710a509b613684890572347c040800905ce349c71988539a3a105c4294e3384da0b6415c8d1f0102182c00483f90a461cd42d68f8c84db122402e8d1f0102182c00483f91c663c547dd863b0c72349468c85c70b5a17741db84171a42347424481870572347c040860b17d21b2c3708d2304da17fc3208d2703821bac40885a7107e222a719c2b90416347a6fbc07d1f8d139e2738564914713ec77347bd878201f429683f689131224687469980ce3c1a300c57d0a0517ee10687bc85730ae468e8d150bf63cd215ccd1f01020ae40398e451a4e34547b585fb9a3e020415c860b00120fe41068f148a1301441f084fb1c0d0ae615c8d0f1a2a32540ee805d0102347c284807d00f2341467986010bc2346401985fb1a4e180c07f8ea08bf7002468f85e11a32105c68e85dd1a4216b468a8d050572343c16e8cf303ba0174040860b0a461cbc3be8f79030e17fc1288641038217ec34c46019a2a3254040850900fa341415c8d0f05ba01e467981dd00ba061c68f860b00120fe431986b10d961b5c6918d210bfe094432086010381142668a8c951a3e020400485091a4a1cfc6938e451a3a105c68c8fad04bd1426040800907f2347c30585df1f5a18ca15cc08100120fe468f860b00fe345415c81fb0c72177c6928df71a3e00241fc80810c16142215ccd150572325468e8f991a3a02041e08d1f0012105c68c83f917d2182c03f83f70a52390479a42b99a3e020403f8d150c1600241fc8e451a4e07d415c47bd8d9618da040c08100ae346c1dc8d1f11463254037807100da34146878cf3030e181471986070c12348c69382510a260b9c3de4e338012347c4518c951c66083c68d85a51a320ff41a48d1c9c6702044518c9500e2343c0378d051a2a0b7468d8081114632540388d0f0c0a061c0368cf300ae00241fc8d1f041a18ec35886cb0dae348c69082510c8218040e148a39a36002468f840b0802347468c84f31a4a38cc3048d270e7e228c68a4e338012346c2008d191a3e0fe42f086331f5a347a3dec7bd0385381e22b85648103228c0404a3781ce1f8645c87e09147347c00483f91c9920d602f810f05ce144c7828f7e8103346c0048d1f1a2a020468e840b192a083471d408180120fe468f80811e163252352c043013d020668d84891a1e01ac68a800907f2347c2008f6d03ba34642f084f5010233cc35286330c12349c759880711721f343f6c0ff01151a96302806b030e1ac436586d71a4634841288641037e180634b85fb902220fc45240819a3612246878d1f0012100468c8d1503ba3db40358cf9010216e43048d271d66202440388bb11721fa43e6808b1f1e0efc02680a7005213cc0868e330255020668d84891a1e02046828d1f0012100468c85e11a2a07747b6806b07f218cc36586d71a46348432085fb01163e3c1df804d07c211cc24d45fb8c0a01ac0c383b90f9e1f5445d887b110a203c7598f7f1a4e0b6429387350dd21bbc2d385d11a49020600484011a3234540ee8f6d00d6028404088088b771e642ce44899a3e00241fc81f51f410bf6466883506890ae678a8f6a85131fc445087d2822315f4244408191761fa427a84f319f234940878f368013347c0048081022201e46798073192a01f4682860b04163ebc07f8a3684db148c39a872f05fa1e3a088c07d00e601fc64a805700f233cc6878d1503ba341416e81110c0617fc6938d230d96097c68c803301221f3c3ea88bb10f621344078f3b1a4a34a42ef86ef0d49097e3058f9c8223077407f8e9e8103) (ReplayFast.packedGroup 6 0x3862160c1f3010d071e04384f3087e1eda0e2cd1519f2346c043810f072e349c0e38d0f00e20b040e241c78012077c0e341c59a36185c0e2439787723a1a0e2c18b03a2073c16c81c5028f051c42e42c19a36021c67c8d1503aa071c0f98d0e85133d0431541c780120ee423f87491012349445d84f3109a34642e6803d079d051e45087f1027d050e2898f26810f002464a814703aa07a468a808700be21e468d4087828e075464a800903d234540f08d0f010e01fc1618d27100e002464a814703c2343c0ea808700fe18640f48d1517d21f541d7814305820cda0a1c009192a051c0f08d0f03aa062c043807f0c32073c1318cf304ca09240f48d151bfe0bcc16c8f051a0a0f0467c810f038e0fe420c808907ee3464285851d0286127c08f87f108be228401487e5009a039c0528cdc838f3254004814703d234540ea81e11a1e021c7828d05031601fc30c81cf04c633cc6ff82d9021e00bc07f813f051202320a2c24901cd021e0048d1b0bee0ee464a840d038e142c1f4885b115e1f8c0a381e11a1e062c0f48d1503aa051468282ff00f6072c124826319e603a4043861e828b002468d85f70772325420681c70a160fa442e88a10fe2215c45c87cd10b222ec426814703c2343c0a28077072e33cc04680051e2d05160048d1b0bee0ee464a840d038e142c1f4885d11421fc442d88af0fc6051c0f08d0f031607540a28003000a021c0a182d90396092413180e719e5051664a8009028e346c2fb83b9081a071c28583e910ba22843f8885711721f340f08d0f03aa02347c2850b0316098c0e582d902890e5e0048c95028e07841cb8d0e8c3f346c00485f70772325420681c70a16187c1f44397801e01dc7a18de4838f002464a8d1b081a051c0f08d0f031607a468a81d5038e0bfc03d81cb038a216c45787e3001232540a381e11a1e075403d818b03d2345417f81cb04c633cc12480ff01d1071e0048c951a3610342fb83b9028e07846878d05072e01dc67981c71a3a14441f48857117203fc3e68f27000a02320e3cd05038e33e427a8c950012051c68281e11a1e0e5c03b8cf31a36103430e8d19089e00cc54986e90a26349a1cbcd05001232540a381e11a1e07a468a81d50586349c1cb88078e8234723f4c45709351f560c581d1039e0bcc12e4397992a00240a381e91a2a071c67c8d1b081a07540f08d0f0586349c289861d1dce2a4a0e3c009192a346c0a381e11a1e00bc1cb807719e6071c3748d26838f002464a814703c2343c03b8cf3001e10341dc8f230a2621640e388bb01f221347a18cdc8dd3002464a840d028e0784687818b03d234540ea83010c2e07340e2861f90ae22e43e68160872f325408780091a3610341dc814703c2343c0c581e91a2a07541618d271e46144c42e88a10fe2050c16c8f6d03a10b0e0c58e4c828f325400482c307f2106420684211a32346c68e83bf028e015c02e805b1a1e341430c8f0e828f325400482c3083234642108d1d09ea325400482c3083234641df84211a3a103468d83f9028e149403e83f70c2a1f520a3cc9519f200bc37480090586106468c83bf084234742068d1b1a0a043c0a3850b0a461474693839702861fc4450880d0fa63c240458d0f031607c403f86191bfe073c179826304ca047c679849f01f2117c66e804d0051051e64a82c30012106468c84211a3a103468d83f90c46187c0a387d59a3e349a0a3c3bf001218541fb807900fe33cc68787d5100e22e43e6808b028e03e42f3844d19b91f560c381c1037e0b641288dac8dd30b0c64a8009083234642108e54858732543748d0f00ba1ba46878e990faa0b0c68e8c950a1600243a087471a4e3494694852d0dde34143f48cf91e5613f468c85cd00663d6c69085e50ee21c3a374ce990dd20b0c68e81f11e6d1fa63778009005e39047a6810f0f9e1f5c16c88bb107e3b0c42687e9112a348c2f988751a323adc69085c90d6618aa75bc7711dc20a8c0954e998faa142c1618d1d192a002468d83b90bee017c1f4885910ae22ec45c884d0f9a1d1c6928e4119f2002427e8eb71a3120ce0f88f048fab1ba41618d1d192a00243a087471a4e349469486ef1066343c2fc805d0faa34141818e1d1d8618546918d1b1eca0ee467980751c5a33e474c8e408fab00243a08d270e8e34944198d0f00ba1f54720809119f200cc27e8d188fab00244198d0f0bf21f5c3ea883f10f621844078f0905b2387430a8d1b1c770ee479048338c2e0c0470e46e98586194e7838d1c872f0b641738d0f03e23cfa161c009192a194c28583970a46349c2928d050e8634545f4873b1a5234941618d0f1e5a0b9c403880d117222843e687f11e5d0b0e1d9818b00fe18640f88dff039e0bcc12e82c3066d194e1cb8c951066194c02e887903e2343a329cf63072e1ba4682807d192a00243e787d70faa3dcc45d883f10f6343c442884d112a203c0c385f903820b647168cf9005e3dd469380090e2e1cec6948d250ca613cc68c465380120edc2e683cd0b4e18ac230863f0d62194c69085e51c753dd600486150f7a38742128d251a32172c785c3b7079d1ba67b18397078200243e787d70faa22ec41f887b110a22544078f731a1e061c2fc8f2d037e3c2469382d90c2a387439987351a4a1ba42e5862b1eee348c128868d19e63cf403c83b71e16)) (q (ReplayFast.packedGroup 6 0x222e0ee8e9e9113062476d48878eb63972442c75b115522062fe8f6490ff0dac778487b86d6374a040c3bf01011a0e020868290f301b434145fb8c0e17ea436c3bf1e65219e0358fbe90cb0ee479140a180d60282431c1851c95217e3ad8e5e81bf1d7c06f485d8bc23a1242bc5851bd106560c28194833306140cc415f82ae057a1e4c3b707910f2e1db83ca87a30edc1e841c3830e070a0ddc18703750fa61dc83e8837f061c0df41bd830e06f2428c39d1bb51e0e3ae87828f0b1d743c247818eba1e02426c75b1ba121263ad8dee8edb1d6c3b643eb87720faa3b7c75b0edd1e1e3ae8786889b1054226482f909220ba41fc88110fd20ee44088668f7f20fc3df47df907e1f7a3ebc83f0fad1eee43d87ba907321ec42f4837915a2192089c8b50225209645a88248f6723043d948299182218a408c8cd1051201e457886c8ff722bc3fd47d991761f62006c8b90019169e44585a68fe322242d347eb910e169a1a2c83906891f9e41d83448f6720dc1a241138fce044a006c7b300191eee3dd800c8f7f1efc006400b80ca002a3f2c5431d991f8e0358f7e8127102c04941d38316074a2eac1891dd5065e2ea81968f8301ac75547798ebe1de23dec1e51cc51ede3b08e588f6b01f43e046f98ec61be2111c18d04451e2e3b0878a8f1b1d843c6478f8ec21e3a0e7c18b039d07360c581cc836706240d941b1831206c20d6c189035906be0c481ae8397062c0e5464d8eca19323bbc75f0eed1dd63af877487ef0f041fb42a1831e0a820d5c18903551dee3af877a8f130db46e243e1877e0f82272c6150f790e4603d8f7c858306347b841f780ee3f0a06ec76101b907ae03f8e08838b0efc71140878b06378a040c47907c1002604381c500de0b0404c800903ee07ac04080870c3a011c2a2844a81030b040f58d1b010201ac6878087038a01bc04c801302aa0bfc27242c183d6346c040806b0582343a0fbc1eb1a3602040358d0f010e07141c88d1503ee394230fc1f31ca113961c88d1485f707cc04e41eb810e07140048be90c3e07ac68e83110a4a152c69385750e861cec68a8d2509ca159424a806f0412027c009815505f605da374c2091ca1187e043843303d634721e6c1f71e0907ae0e280090e9a1d043a38d151a4e34942968e38838b071468a80871a0a00241e6806903d6346a23fc071031607cc13181ce879b020404381c51a2a00240f5c1eb08fe34720f5cf07038b187c04381eb1a3a07140fb8d0500d20f3468d461f810e07ac68e81c503ee02041e6c433014507ae04381c505723cd20e2cd051a1e07140f58cf90c3e0f3468e4683841202620f5c0670102021c30f8d1d00e6021c10481eb0131194e104809c83d7021c02380410ca634640f58cdc8ca7021c004802b008e346431fc41510e9187e0338087010210cc7a441c5801234540e28d051a1e345400480670102021c23fc3111dd9113601e8874862310cc1e0852306210e46004874d072234721e6c08700121d347958d15079a34a21f3c07103e6026215dc5e7089909b61488dcf0525020668d808700121874040826d1a3a10243a687410e8e34546938d251a520ae427e8d0f08960aec7ca82c383aa028a136c0811a36002413683ff1ec10ae603881f7058509b604080870086002468d85f70572343c0c3826d1a2a34a410483b3066a0b6404c806d19e63d7442f887b101e070c124825105221b3c69143cf907e20421e6c20907660cda15cc0870102002403883cd1a2a07dc16182b8879b0204136c0090e9209b21c8c7431a4e185c29383071ead07060ef847e81cb0294072414388b61212040c0091a3633e40e081430e82349c69482bb001210242fb83b905b20c0c682851101023c941f442bb810e08241d9833482870704043814307f23d220b7c4570909050e0e08d1d0286343c67c80091a360ee41c88d0505760f34692873b1a4e34a4692808719f20ecc19a833705ee0b540b78d19087e028a0b7c0090b9600f40b78fcc828f051c75443cd801213cc68c803d0b9a17dc1dc8ea910b222ec4268f82872f183c3c44391810e347467c83b9001201bc15d81d11a32173401e83911a4a1cec69383cf0606149c428833302aa2284151810d0fd50e4667c80871a3a0aec0e88d19007a00242fb83b907220fa442c88bb010e074468c80090b9a0ee471743918a16021c68e82bb03a2346401e80090bee0ee41c8830305f60bd469387151a520e5c45d885907cd0e5e00485cd010e2fa4442884d1e7a0f3431f84610c3e33742348d210bca1b6c3414391810e01bc1cb42bb8412021a135ce930c550746023843f1e35050e04381c103ee01c468d800902860fe41ff809f008e34620a1c087038207dc03882c31a4e33e40048d1b0bee0744682810f02850746004808703ee01c41618d270e7634940c58be905fe072c0e88333066a184c1b782bb07220d5c13584a0872f05540098098838f17dc3da41c18382194a0e2c74d1a39070668a80091a3607041ff8e4f1a31070668a80091a3617dc0e28d05038e34642e683971a1e061c0ef87431a4e1ed43158f3903820b6400487491a4a1bbc69486b10a4e021c0378be91eae05543998ec30b72004c08d83a11a4605dc3598d2101363dc474083b106ad0e5e04381c51a0a00240378d1505820e5c776461f9eb23bea1cbc18b060e) (ReplayFast.packedGroup 6 0x17ec794430f87f20c3c1f38d9d0d07376c6d343e787f210142088d891aea01cc023809e861f08341048d9d1aa610447998d74812f27ec6cd80971b1201cc21980b6812f27ec6cd804307ce350c04b80b701463d24037820d1aa60c3c6858d9d0d060ffc74dc4f51ae91a0e16e8a78812f27ec6cd843f1aea11246ce84451b2e0b0c67b80650bee0fe475488591c02347c6768861079e010c341809700de342c0e08d531d36076c696823b058a06aa74dc0650bee3aa443083cf037e22041248d9f1d36369a341c9fb1b3610fc6ba84491b3a11146cb82c319ee01942fb83f91d5221647008d1f19da21841e78e1f0b9a010c04c868303aa07fc6a987e31a5a0c6401f819893f7010c4fd8d0b00de0264789c20d04123c1c6ce4f0f80e610d404e49fb85860f5609e8172858701b41ea81d5058635d4023809885870f540ea806d013227ec6a182c307f20f5401580451a5a176c0ed8f191b393c367a78f0a93f727ec6a983d503aa01b413181cb05fe0be40ba49fb87aa27ec696806d07aa0754742c04501310b0e16183d493f707940eb8d9d03ee350a1eac3d5041a36747868d751d0a10441ff89fa9e131a646854e859e1a35d41ea81ff1a5a08346ce8f0f0412354c0f98d431d0a3c240218d971a021ef43fe8e631e553c361ea82091aa608346ce8f331e1927ee7958d9687ab01b41ea89fb1aea011c21f809c93f70f544fd80a307f210cc22484451b1236746cb85f71e110f560368f131a020f546ce81f71a8614d46ba803d13f6011469685db01460fe478cc4351e163d3c6c449fb80da02741fc8e848a6b011c220809c87ab366c03683d519da397c6a98f271a163c646ba8047013a10ec2148d971b1214d4084851113f53c667898d0107aa33b401a8f0f082a17342268e851b5a215402286b104c2369c78c8d2c9e4f3c4c68083d519da00d4787806d0dd20fe404c8047008a35d469685cd089a36b442a86b104c2369c78cce77076608941494f1380da010c04c4f0f8be217e423f8d429d0b01b404c809b041a07cc6ce8d4307aa33b47428f0d9e26366a742c4450866365c7428d889cbf1d346cd43d59cbe365c7878f1907aa07cc10481ff1a8634b42fc8f0d1aea10447934f0d9aa63c3420d8d9b1e6713cc798c7491b453c362e785f91aa601b4315888f111a387c73187bd1b12340421480b687ab3c6472f8d971e1e029c020806d013a0fe41ea8d2d0b9e3c346ba83bf087e10a46cd8d890bee18ac4468e7b1cc638ec6a18d0b0316098c6e281ca9e1b0f54696806d008202741fc8f191cbe365c7878f0d1e4e350c2f8847e87ab01b4020809d07f23c6472f8d97014e08ec06d81af0b520f5423f8d751e1a350a78bc58502d1397e020806d1e2e397a78cc06d00823c5e0ea80989cbf029c03684931b3e17cc0208f17013a07fc72f8d2d1e6235d41df808108f216c478c80d9005208fc0984f319e4e0ffc795c4911b113c9e01f85cf0c56223c7008e1f1cfe39dc23082251e313c5e02084451b3601b478b4e5f83e6350c79283f90876397c6ba4f2580823c8e036809a9e1f010403686b71b3e369c1348de51a863c8c787809a9e4707540ef8f219d36354a787c06d00823c3c6ba843f1b363c5e04c8f1384123c1a787c06d0d6e367c6f28d43093236242028f0d1cbf029c02085cd1e1e365c21784451b12366c73187470e9a1ff44258da31aa6080c696803f1cee39fc1128e5e9e1f173435b8d9f041207fc6a98d2d093200fc6c488131cc60c643fe81989e1b17e404c8f09808a010c0208d2d1a0233b468f84f110aa1adc1308d9f1b4e1ef41348d5304123a6a783c74d1aa53c1601f8f0a9de3076c0ef8d2d1aa63bb61018eeb8e8e368a773c3f9084a10ac6ba8d970d6e349276dc5f903c206fa70bc05d03c239021d5c7b10f4e0eac3c8427184e2184c70b4cdd84e2337271ec39902e937160a4802889e3371468f44e789e2139a09fc10f027d38ee0348e3a90d7185c71e46499bca1282074c64901d10f9601c846507c921a640d87e687cb12fc43588691c0239ec1f24ec385360b3275fc4fd059d03a6054822280c301840744eb78b221302755ce0d14b93a862318e6a9d3f1b2c7414e9b87661b3c1484e9982b6284a749c2f502a921be03381c08fbf12f406187df10dd3a1e29e89ea85133aa435b82889d0b3d3c68f4e81911a398e73d87c09cbf118406d4e5d8b921ae4315411f8266047a68fc0391a3d1bbe37783969cb3011c2f083e09cab0a6c1674e518c1218e2727c37302d1393601e8f3a9c970e640b84e3985ba204a717c29d023d388e363863283f707ec038809c9c3318247984e098b0a059a6ffcf150a0d37be7a983e89bd3157c2414de583e601c46794de38bce05ba6edc6e10c75374e22d80b09ba32f9c2b24dcf88ca39fa1f2c3e51cfd37166f98d249b5b34942e6803d111e34a67008f0a9a4f201c2604d258b9a18aa691c61107ed34867a887e29a3f11947354d059a0a1f0268ec5e707c1346e2af849c9a3304547cb4d158af6059a687c25101ce202c0df4d0590c20f3c0df4cf98d8e18ea679c26519bb184c0e74c958bbe14125f4c03d1e1523362ba859c91830e840bb48bb8c320fda45cc60b07ed22d63018e9a8a130efc28448af8c2e3afa456c05b1d411f560f887d4915701a479348a180ea3c4a44ac05d1e19)))) (q (q (q (ReplayFast.packedGroup 6 0x10c431c4e3f9bee366a51bc60b0f9a1f443f08807146e33dc2488d9708ca12fc3588634946f018466c805d014a094407347bf80c233640fb8e3f19ee092402c80a501f2023451b87cc828f00ac00781d500c233640f085f303d2079c6a18d531a5a014c027804b1aea340467684190f7e362402f81471a160bfc0e5824904c633dc05280f91d71051e0308cd900be043c78c8cf704c6072c16c81468f7f17340308cd908323ce467b805901f23ed2133cd290f9d09760ea8d9f00c23364638825d19da099c3df8d2d1e6a36740f081e9081a350c6a98f431b113cd60ea8e4787f2018466c863b1c8e1b8c6c484071b2d1efe0308cd903aa079c0ec8d9d1a8618343df8d891c8f018466c8fbb1c8e35d42098d968f7f018466c84070802365c6ba86e31df9099e0308cd9005a07546388f351b12099c67b805901f202343e787cd0fb21f843df8d9d03c207a40f38d431aa634b47a1c07f0c321f547a0c239057e06aa3dfc06119b203e405280590f7e34b40ec8d4300fe051471f47bf8c16018466c802d03aa178c0d78225018a118479e8d7508ca365c21687be9e7b109c1f0426780c2336401681d51e7236741338d9703ee041c6a181d900ba0774696808d1aa6178c3e781b11c020b1c6d18fbb1e7635d279cc07903aa018466c81e11a86098c79bc619039d3cd60ea806119b231c47998d971e3233dc1338d9d03c207a40f38d431aa634b403b82630396073c17982f90b52370e0d881af057e0ea6118835684cf07540308cd918e207dc6a181d903ba34b46a985e3036206bc11c8231056e0d5c13383a91b853c6601680f91e313cce2fe805f005a041c795cf131d512b0e0308cd907f2101c2008ac29e33016478c425d80c2336412e8d2d03b2350c0f38d9d03c6354c1c881f702e509760ea806119b23ccc6a9825d1a8607847954f3383aa018466c81e91e573674793c23b1dd509760ea8c710487090c11d81af1df216a42d582b70faa097400c81cd04460be41ab4f1980163c4e747808c84870afc1214df39cfe37cc3154f11807a0aa40cc4f0d80ce0b747b44f078b9635d4778c4f31b453bb62f681b09dd7178c0d74eb79dd6366a740c5d7007a3c32724c20f013d388e740862a8487090c0d54ac39b2e35d42f08080915712446cb485b8c0e388a29ac8011c0a04aa21ac5db1cee37d478542c38bde06c20a0ce471b11018603083f90282350c04bc1f3014501860a08d431bca367c0f98071058633dc0308d8900ca002c42c885b1c023c44403843519da029404b8d9701fa039c1248e3f039e36742d486b71a3e12fc6ba8461008e0f8421f85351b35025e0a08d4303e6025c6cd87df888a028a04bc1411a8601c40f986491aea025c680843519da00d41618cf71bca367c0308d8900162164700863f1e1636742e3860d088e1efe37186368c93011c21d809c886b0b0c67b81411a8637946cf80611b12002c42c8e0103e601c404b8d010082027421a8447088a10ec6ce8d9b089a35d22fdc5ef035d14d60818eb6886b018416181410c92350a030c1411a8607cc03880971a020b0c67b86191e7e073c124853519da010404e8429086610d42178d751b3636746cb844d10961f843a68d5305fe342c08180608a6b05046a181f30a6a10bc05145358586365c0a08d4300e214d42c88d9b086622ec29281728a6b025c680815b058633dc6cb80fd0282350c01a80a5016601c43ef84651aea10a445d8ee90fca2b0a1f3ca1f1a2a2a520a0c5fb0282025c68087bf1b3a0f9c03785351aea00f44558447086a365c6c487c110b2380478583cb0b8e176c2328d2d19da011464ac23b035d22ae1f3806f0bf605041618cf7013a1ba402280411aa634b467681d701f627da1f3c7bf1b3a0f9c68588ab1b1201cc30584351c920fda455c0971a020f9c6cd810f0282181428888aa8f7f0f9c6cd8ef10f7d27d603780988f7f0f9c6cd87bf1e0d1fbe6768d0102ca03ec4fa47bf858633dc04b8d0102820f9c2fd87bf1a5a3bb46cd47bf8bf2366c031803b0b9e1fbc3de88631aa608943df888d1b8206fc1248251051a367c4fdc6cf1b4d1efe31586b10f7e0a4a3f7c5f90ffa387c6e0888f037e18ac12486b10e9a0a446a987bf8766369a2fdc3e71e26366a1f3c141012e34041f3843f086611246ba8d891b3a00f42e68f0c87d7066469643e781463d246a98141012e340410681ff1b3a34b43de85cf0076200c7108f33061f3c2c6ba4141858633dc03180971a020fe41878d9707ce3d246a981411aea00f41f58d2d0bb6075c15481990ffa3704051820d1b3a17e40e083ff037e342c6c482510f6a18446cf413f85ba04fa1f5c0971a0205046ba803d076e0fe47a48d53058633dc0318187008a07fc04e8f1b00e6342c6c4810f05ba0ffc09f8d9d0fde178c3dc81af014a08ec676414187f20f9c7a48d531e6605046ce43e7861e365c1fc82c319ee018c04b8d011b360f9c6ce84090bf210546c48d7500e6011c04e81d5041207fc6a98d2d0f7a1ff46e081bf04a2123c6cf43e79b360c3c6cb83f9012e083437183e71aea0ff46c4860b192a18da1f3c30f1b2e1b8c10683f9058633dc0318187012e340402385e10a6a020431b807300de33b42f88d891a16029401a83b9021e14443df886107d50c3e1fc82c3094a0c3c6cd841b081e36746ba85e11cb2) (ReplayFast.packedGroup 6 0x16a42f58d2d09ea1ed46d180311a02342c157810f0a6a0662001c06119b23a446c4800300b601746858d431066354c0308cd90006016467b80a700ba350c0c5805b1a16015c0a08d9d01b234b42e78e911b120f046cf85f3011a098c0f58dc5092201340248d971aea340435b8d251c4a3c42001c1411b3a036469685cf00063a446c48d9f0be602340308cd901221f3c3e68f1d1c02387c6e0889310c6066431582250d621adc6cb8da7021a350c0928d53055217fc3a68d011b46366c27e8ee70b2e35d426a84611cfd04961d98292821b367c0a08d9d0be602340308cd91db63da41248319051e0ecc6a940d9800602340308cd901b233dc02c809101b2090c67b40d980963a446c483c1031201e40538029021a03646808003011a018466c8c710922125411d8ed31dca05642c284810466175408e82a31a16016c04881251c0a1f4a0b1c4fd1b4503660308cd900963a446c483c103123cac67b8079014e00a408a8d0b00b6000c04688ab011e1f4440381191d2236240a08d9d1b3e31c424882331b2e058c35b84bf08c20362455cf0911553cae0308cd900b2000c0468243101703fc047424380c2336402c804b028236746cf87cd1b82090c6a180e784a23b6a001ce911b1205046ce8d9f00c233646388001000600c4019802f1a5a35d468085ef1d6e365c7848f3519ee08ec79581ed1a860944073880b1db53cd624a88a29e4f222406b4f0980c2042c66c4eb788460202149c1f10525090e0a08d9d18e208ec0f681af048617b47988d529d23367c0308cd900be05046ce85f31d523a446cb806119b2017c04688610fae02440a08d9d00c233640188033005e34b46ba8d010bde020421b8e9b89fa3ada748c06119b2017c6cf81411b3a02341448e910b9a172c0178d751b4613f46804e9180c2336402f8d9f028236742f9808d1cc50a262f982889b9f176c73f8e7708c208947694d0f8bc210e4040c04d010122e60308cd9083a104c74d8d9a911708142f18683858a06c22ffc2ab0d0514262ef8632885b01840458cd8828302346cf806119b23cd40a08ced085a080410581f51a5a354c6a185ff0a12222c67b80a501f2343a445c3f900c233644458d8900f222e4248850b1b2e104c20e8d751b3613d46fb8f091a01222e0308cd9005a3cd420584011b3635d427a8d0105523ae404587cf1c3e06642ec8ef08a13367c21681f51a86018466c814119da00b479a808d0a12365c11f8cf709223624082888a9587176c73f488b9b3e17fc04680611d22336211fc5ff005a03e411f45099b3e10b40fa8d430bfe082c6a982011a5a018466c814119da00b479a808d18e2041c6e7825d1e4e023c4458cf71b121f3c68580791c02387c45c8ac30a5612546ba85650bc2142468082a90332176427c8da28d0717640cc442d885a1a0a4fbc2a915a110b64fb8d2d1b9e10b46cb4dcf87f2018466c814119da00b479a808d1b3e041c04787cf1c022b0c7ae8d749587176c6e7442d87f210b24fbc06119b205046768e4713ee182c56149f78bc627dc6cb86e30c6e27dc6cb8e47085b018466c814119da10b4561cd89020a367c2fe806119b20504676802d011a3ad24fbc9f71aea018466c814119da0234252810708ca04444fc49f79c8e178c0a08ced011a367c0308cd915863d5c6cb810713ee3d762138d891eb717f47934f578dc610e431b4ac39c8e0504676808d00c233642f8860b1b123c9c6cb843915853c9e01681071d692b0e0308cd9020a27da51bc6e30c751fee305863689830a6c1864183946e36220a0c06119b22b0c0a0802b00623c9c696414183062b0c3718f35011a367c0308cd90282350c2ff8f570f9a02441fc87fb1b12182c248863719ee178c1288d2d098206fa7abcd9f0bfe060c79a808d1b8239ec0df825119ee12446c487fb1d5105060c18ac30dc63cd40468d9f00c233640fb8cf71ea602443e68e7b001605027a9c3f90c753cd60308cd900ba01646a181f719ed398e75880909587367c0fa8d430bfe018466c805d040234b40188183011a13040df825119ee12446c487fb1f3d13060308cd90062203c78e809101161fec2608d888ff7018466c8ac3080201346ba44c180c2336424880ff19ed060e0468d9f00c233646cb8f350402082c0fa8d2d1aa6350c01885ff0306104c203841d1aea36246cd84f51bee3404685810f05523c340958e051019060e6cf8f3503ea350c2ff806119b201741008d2d0062082c6a98d97011a3d4c04887cf0f9a1f4470f8dc10ff6201c7b48f0d1a16398c6c48df71b36042c2c8818309820e8c18b86b11c6338c40ca4f5380c233647a6c24911293cd679a8d969e87178421e86389e6b023479a4f3985ba2b5a79ac06119b2042c4ed4f2b80c233640158031035e34b23eacf1d0f7f042c04742678bc235d212ec5ff00ba040411fc251011e3a740df414784ce0242046cd9f00c2336463881d504ba003c01581471b3a3cd40468ced009a012c6ba8d2d03b2078c2ed8d431aa618340fb87d519ee0ebc11f80590f7e365c0808fb48f7f1b8c149408d828e3674015800f03aa018466c87bf1a86076469680531aea3ae43df8d430bc602346c485ff00c2336402e8f2a9e33110c31d4eb980c2041466c408d80c23364046810701f2365c51bc49119ed02360308cd900ba28dc04644318c16)) (q (ReplayFast.packedGroup 6 0x81412481bf03760b7468582430c0a107471f8d88848704346a9800b1a86018466c81dd1a0200bc67b80590202022c3e68dc10f9e387c0928d9d040a09240dd80030c0e39ec70087c11b123c2c6ba85e1084e18dc5058201062e0faa102c291051e08041128e771a5904960308cd91a0200bc0058d43021a354c0ee8cf700b2040404587cd1b821f3c70f85f90f7a3b6c7b48d2d04920a44147831906360674501410d80c23364680802f0016350c67b8059024a36740f085f9021a366c2108e170f9e1f3478e8e011c3e3704449863f1db635d412482430c561ac46d383b305220a3c0fe822510c634b2095c6f319ed04360308cd919ee03fc0928d9d0016350c2fc806119b207840178cf700b2043404787cf0f9a38047138dc11ed20b64102810f10ea04ac6ba42438b8e173c2e58d2d0a6a368a095cda707663bc409582a3055e0cbc0fe8d2c8257018466c802f0255081667b81251b3a018466c802f00b2002c6a181e1021a023c2fc82431b12000c3e78e011a1601f42928d23084a1472092c00b1a86018466c82051a5a07640178cf700b20494048820b1c8d0496105812490171b246cb412580061b2c7a980030d961f3c700806119b200bc09285c70bc20c3a102c0030bc6081474f46f380c203fc66c45ab809e222a276c5e31d05125637982a085f3176c6ba863305e7018466c8059084e0fe424a428b85163c44696428b8b8e17bc187410d80c23364206810d1b11099e02785ed059606c2121c02f1d6904360018061021a33620e6c6c71b4d060e11183568017000c309806119b231c4132800b03aa073c0e68019001e060c3658d9d03d2079c6a98d2d05f20bcc7a083570462192c11141838006099430981d5039a018466c81830b561abc1cd878d048636742f18d2d03c63c82121c00304ca184c0ea81cf001e07340308cd918e207a40f38d531a5a0bcc1d98f4107520a2a0c1c00304ca184c0ea81cf001e07340308cd918e2060c6ce81e903ce354c69682f905e6370a0c1c1d5024b3a0c001400b800609943098cf70016367469c81f50d9601fc0e68d89028a04943e78e1f1d06000c365806119b2171c2d585e30bbe1abc6968da3073600c473b819905561e341128d5307660a2a0a2c06119b20fe420082670c6d002e0018cf700c233640058125083e10346cb8141891e3622092c06119b201647128ced024a34b4018880a824b018466c81ed0476012c0d785ef1aea023601980908017000c132861300c2336467b80590f9a39ec0468d2d03da002a086c41f01c7123c6cb408d80c2336467b805900621f3c70f808d1aa617fc6d187bd1a0213dc72f408d80c233643e68e7b0006099430981f10017073c03f8d89081a3d52001c06119b2367c046800319da038c0928d0b1d2204346a1814119ee389400587cd1aa639ec4198e328283060c0a08d9d1b3e023407181451a5a173c2f98e910c561adc6cb84ed0485060e6cf808d0282367407181451a5a3a442e785f30c561adc6cb806119b2016402f81829d23038c0018ced011a018466c88931e3a22aa086c06119b2367c046805d01c6000c67681411b3a051469685cf005a17cc31586b11b4e090c3e787cd1c3e37044318199044a0432005c1411b3a051469685cf024a342c071800319da367c046806119b2016471282930f9a365c73d800b1b121d3430c87b51b35389601680591ebd0516071806119b2000c676802d0282367471287cf1c02051428ec8751ae905166cf81411b3a051435b8d970a3a366c6d38597024a342c6388437038a11d423785210a95051628e8d9b1c4a3c7444981448a3b14747124e3380163622712c0e3000633b4046806119b222ae08280948487038c0308cd9000633b4016808d1d4d0496071806119b2000c676802d011a016c048806119b2016c071800319da367c0a08d9d011a1f3c70081251b2e0a4c68f85cb1aea368c1218d530e9a1f4e2798d9a8487090c69681411b3a1f3c700800319da04946cb8d1f1aea014c0308cd91b3e0234071805b0526172c6d185c7047d14d6029823e8a3b14d428e8d748a6b1f3c70080e300c233640018ced005a050443a8d9c8a3b05046ce85ef00a61d343a38d531b4608fe0fe82c7036105160718d9f028236742f9808d0c56349478341258f9a1f8473d8dc1048634b40308cd900b6038c0018ced011a367c2768cf70016029407c823f1b12350c092861903da05140e744ed8f9a39ec0718d9f028236742f98491092b3aa46c4424380c2336402d80e3000633b46cf81411b3a17cc04685cf0526365c1218d891d620234071806119b2000c676805b005a0242149c02d0be6041c35b8e33011d090e0308cd9000633b4082806119b2016c071800319da00b4046808f0f9a1f8424880e519ed038e07182431a15038e0018ced028236740308cd9083e365c2068d890842366c75c8d9f0f6a18642488d4319ee017412880a501c6039a121c00319da018466c8eb9005a023402d808b00c233640a08d9d083235d42108d9b081a362420f8d9718e21f346e08125048613b424580d8824b05046ce8d9f00c2336403f80790249090e0308cd9028236742068d89083e365c1fc8d9f11761244092cd4301ce33da06cc51d0ac9000e0a08d9d011a018466c800307f2107c20684210832365c6c48d9b1aea11e475b81c50b8e) (ReplayFast.packedGroup 6 0x2c24c8d8900c233642498d97080e050407187cd1cf61f040fa8d4282bb18140df41138006002c030811319b10506005800300c233640a0811380be044a0a0c00b0006044c0308cd9028200cc6ba802f1a02367427a8e9a8283018466c8d9d081a17dc7588140828b01dc1384141810a01840488cd881c7002c001849901c5049612c88210fcd038e001800b092636246cb80e31a5a000c00580c11a861814092806119b200c4042813f82163ad2095c6b11c450496005800300c2336424c8d89081a3674001860700c23364203880b0289038e005800300c2336407183f90932362420684071b3a365c30385e302471b2431b40e38006002c071811389323622087c03309123cea071c10f01c63672087c06119b2000c00580c11a8601740428123022634040278267058a368c0d885cb021d044e001800b0182350c0308cd900ba021408941238006002c0608d4300c2336402e80851aa6048c1338f3082473404089c02f1f3d043e2f78d750066051a086c5ef086e0202071c5e30006073474140858016000c0308cd903aa03046a181d9010a34b2060c07719b902160ea800300c233640f08d9d001b178c74f400b80c233640058d43001a02140ec80c1009e34b2042c12b00c233640718cf700b202146ba8033011e1f3c7008f3b1b463c2c0428d75001a176c2e68d2d1b3a080413340e585ba0c92071c00300c233640428d750802362420980e2810b003402880c1010a13d46cd40c385fa205411740c1801a002c6a1806119b207640ee81e11a5a354c4458d9c810b0214676800d19ee018466c80c31b3a343c6cb810111720302061c06119b233dc21080ff01830304030809519b1030606180c11b39030e3e68e7b010a33b400680510016350c63885e11a1e365c45c87c11b1211f479e40c1801a1d1c0b14085801a02146ce84fd1b4603043a38d9a818313d4006408599ee018466c80f9005a00340058d4300b213d46cd80851b12181420580c11e260bca060c00d09ea366c0308cd9010a3624205800b1a8618141dc85e10006181c67b80f9014a00b405980510242061c02c8c6d18de0f8427d846101821214364863703aa38943e787cd0fb21ee46e08e7b018a030c0df87e31c760fa41b4824b049e0a5c2868113068903062f0800d00a2115c1f040858bc200340288f3d08ae00342f0805109f63cf400180b3091e1212006cd0100c233640868d530016350c0ee802f19ee0164060800d1b2e040404587cf0f9a38046e08085037e0924091828d024a3674108810f1aea347c0728cec824b018466c802f00b2040404581230f9a39ec3e78e1f0006181c1008d2d055206642e382f8810b33dc0308cd900b2002c6a18d01005e04346a981dd001a365c080808b010a342c3e78e010b4218142fc8d891b3a37dc6cd841d024a0c3a042c7cd010a04fa092c10f1b3a018466c8d01005e002c6a1810d1aa6077467b8059001a365c080808b0f9a39ec3e08d89084e279a087c10d02ba354a006c06119b233dc07f8d01037603040308cd9021a354c0058d4303ba00bc0c38cf700b2022c3e6812519da02940a08d2d032a35d41db800d021e342c00181c11b3a080427641c180c233640ee802f0bf210641f58eb51b1106562f78053035e08046ce815d8e921d340ae41418f9e387c0308cd9005e000c15487bd033236742ed86071dfa35d2092c7cf1c3e018466c802f024a34b415487bd033236742ed8d0f1ae904963e78e2700c23364017804b01ca35d423c85d500220a8c0ac812c81cb1f3c70f8e0100c2336401780e50b8e178c14584191b39039602587cf035e08046ce8e0100c23364017841910e903060608d0100c233640868d530016350c0ee802f19ee0164112837105021bcc04587cf1c3e0654696823b0fdd0306680806119b204346a9800b1a8607740178cf700b204942d080c11b2e040404587cf0f9a387c6e081bf0492048c147822501ca0654696412393f6000a072c06119b23404017800b1a8604346a981dd19ee0164080808b0f9a1f8411d80e519d9030609285a30b4234040308cd9021a354c0058d4303ba00bc0c38cf700b206ec0a08091112a1f3c3e682490fb2387c6e08291051e3da411281951a5a08ec0ce8ced014a03e406087b902460c6c5014195855206520a0cd01037604942e3806119b204346a9800b1a8607740178cf700060fe40e08d9d0c0e090c31b87cf0f9a080470f8dc11a5a050415482491c6107060308cd90b9a172c2108d7502bb1f4c6d141259a02018466c810d1aa6002c6a181dd005e33dc02c87ed0016350c1028d9d0bf204946cb8d010376018466c810d1aa607740178cf700b2000c3458c6d18de1f3c3e68f1d0fb2387c6e088930f7a3b6c0e08f691a5a0924125824f1a160b6c1478225047633b405280f9018205743f387c707d6362420686bb0c550fae00186110f6a397a102c1251b2e34040dd806119b204346a9800b1a8607740178cf704861f3c3e68e1f1b82081412481408487018466c805901fe10b20a0c00b1a86018466c81dd19ee016400181bf0c0a05020ddc6d100050496680806119b204346a9800b1a8607740178cf700b2000c080808b1e3a224c09286b10d9636742fc841f0c5504960928d9d00c23364680802f0016350c0868d5303ba33dc02c810101161f346e087cf1c3e))) (q (q (ReplayFast.packedGroup 6 0x260e4c189850b891cae32d8b068e4f0a74014445b8e561c9a22cc57d0901088e22c845b04453e660b48f9902d53e760258eea9f37012c7724f998092036a7cac16b02d201247694f919c5a0b52748c29f06ad1cd62d685a90e690ea61e18e90856f0ddc15b83a89f1f007c0aa4f8d87a61202056c0ad04453e1e15b83569f0b0e843c84f83827205b2393c7270b893dce2c08f729f030c0c0ba4f7f898639827bec4c302dd3dee07081769ef30e641ab4c9580963252179c37905e53dde32c84b11b66280a7b7c55f0901280e32c8a029eb71a7434f85c49e6f0de40b4450d871a1432149c41f05250f961fd83e49e4f014c79342f187fe0bc271dc6051c753c262028f369d731b6c7844e338bf23ae2713c05d1c4d22262058e3281cb07740724289880a0a22278c41109e1014602888888f730e343dc4de388ae378a79ec5d91e793aa602f8ea882ff06040bf45a386fe168a2d0c3770b41385e2108e169e67101c79940e780ba039a21ac03f08693a4e08d8e9285170e2c1454dcd8aee3d6a561c03f15851b5e0fa86d682bb01ac0ae41ad8bda06b2638c37518e1021630580849a47105c7b742f38b020bca435c52710d521960348864857b0d846e64117857a045a2fdc0530bf531b61ba8c6c840f161c6914095840e025272cc4411cb122ee03f88ba8bab014c2ea4f7582d6367c06d4f7382d205ac0538e129ee304dc0b6428b8b1a0a2a7b6c457098a127a7b2c39d01ee05e2294c6150a520fda6f1cde309053d8e2ae816c97132e242b24e4b82a2392a3c3cdaf0f0e1e0c2a982e305f93d861c3850c9ebf0e843c64f5d8d4203727adc457098a12127abc67d0ef13d4e263816e892b3b04628447b874205e217dc07105f511c6238847b0ac90bc601985cd028d0bbe178833f05dd074e0e98174822f045c24a4f518afa115c7154e3b9c763d447864f478ee23d062cb87a69e7b0abc0cc4f3780d60a2279ac1fd05a134a601f8d2884d709ac0df4f3189863bd26fac5db1be934160358d049beb00fc6fa488180d62202795c03f0bb639da756c01d1d5937d673f8df51ced3ca67888f1f9e3e200a682c6051a0901862ed80609e23176c788443183f210c2790c5cd1cfd3c662118f1388ee0712122c04b04893c263b88f0787661ea277ec05318dd3a7e24882728daf1b5c3068e9e848b17a412281ae8b4b18242d247fb8dae17743fd4c6f847a31ba11fc5ed047d22b630188ac8c6f178c37182010c6d3aa62008ea89de31b8c1058f189dcf038424e4edb83b2023a0d8c23f03620b142814eb98b9207843154eb78ae60db43b74eb180fe3cda753c4071eb53a7e2ee86369d3714440714e3f8bce011c21d8e3e9d230f0424d4e8f8c1a18d2732c2a914d1384670886809b2f013c6cb4e5f80be0fa2723c5e7086e38fe23b83e09c67017c718c1e30121389e0ee80909c4b0b7c5674e238ffe022a6eec5ed0a0d370e23484191cfd36de291830c8cdf0f0425140df8afe0dec06f41ad858e06b2333c6670cde17126d3c5e70bca13fa6d1c581015e029c2b2834b02d5367e6f880491a0d05fe0bf89d89b3b052c0a780289b3713642a285009b2f0b2c68e470b8cda19942e247058e0a1c2c2e24d89873205440ba4d758702161c3af8673098e115c3bd8d679cca12021f8c62d07e2112a6a9c4c71e51350e1c983a10f5d238e49f817d11c534e622b84869a5b359c66284011af1036606c849c9a470e043bb48198b0e2062683c5871a0d1fb618f87ec9a3b17b40d9485f8ad211f442f4d0b8af21e542ce4d07870205a23ddc5790f75340605981211a291f663d287d898db15e46364cf78ad62122676c21510fd337640e881499b313142cc4c9d86ea380a647c0770395323627288bb061531c61ca8797076931be2f481ae98db1e8c70145b58b6a3d1a501c56f0edd27ee1b783b491731e742ce48958bd206b2445c1b504a521de2bd8efe90eb15d477f483b89a615dc2dd427191a2230c138854d0edd20ce3478782905b085411748198702380a405c56f10bd1fc622b84808fdb0d743f68843074e0d0419f822f0566209440c47ed902e208c3f647ef874e0cfc15947ed845e0d0c15947bb8f3e3bfa338c7bb0fe119a633886690b891f9e1c3863f8b1a18fa3f0c3870f091f66266859e8aa322c43aa43eb885a1aec2a883eb11511f4e34788868f7f162c138448986fe12223dcc68f0f0d1da66ee876c840b081423547578c4e1d52244c57909111bce266859889131e7c244463f8e321e1231ecdb30ed1168e6f885870482380a2d0c19d059d14d60da82ea8a3b04840b4450d8d1e10b227dc4b1110d13b6410882c891319d4701447d918e20fc2c9442d91961e1a1f5c82908d90d16307872e861f18f415942f9919e36c442442f3827205a2148c7c511a10a2e391878484e30e2c38d8784849f0a5417e424b8f8a230a121c87711a9081641d88c6839b17b40d641c191861f143ab41bb80a234720cac04f0355058e2f181ac828315ec0b54113822605040358069191905060898c9d00ce323a089c05b00ba017c68340e380ba102c30280911d1e0fa204ac5e3008a06ba042c5e11f21018678887ff0129002e03a8db68007002c001806119b231c424b8085006600bc6ba88a31a0102160718003001612646c4806119b2124c6cb8407022602143df40e38006) (ReplayFast.packedGroup 6 0x8241ba83930b6a1fcc3af8b33046a0d5c17a81748b6b38341048a49155e1fcc3ae828d14ba0cac196868f071a085453f8a6f0e361e0c14a836311ae20f463c85b519011fce1ba8fee854b211c145420995622abc40f82091cae1fcc06a8a9f1c1a19642b784b114ba1fdc34782a4903f2abc1048e570fe6035454f83991c1a297459e8fb48fe73834104828e8fa7372c45942e99c1a0a3a104c20915610a961f584fb0d7603ec19e8db884132abc3e9820904ee0a0415282e885230a443aa42e98fee09561c9831514fe297451c868f036a0ba41a182551042234c3c142e982ea05dc09e80e105d213b412b42a58726362419387f301aa0a945868b23071a3ed2152c367054a207c6f68b1a903f0e347da8a9e8fe729bc52e838d144a40d46ef90168fa708241b88fee8a3b36ec12b42a5959a1f4c578427185e629ba104cec707260824537825b865a27ea104caaf0eba096c1b98fef04f6082418a832b0fee09c45858b1d16622d441b182150d1e0a5446988d7107a20845bb80ff04b109c61b98367054a2bf4589865b052a1c0413888250b02147415942a586ce0e4c7da82a514921a3c3ae865b042a19c440a88a7105a042435d42a596022cbc10a87011bf202cc80e425b84b629fc5578a4915620d9c3ae827b14ba1a3c10a8671144a22f4426425b95622abc524865b07260cac13d8a5d071a085412d82a5103e2c7a12dc25b0f663552153c1570fe60a9c0af4ec79c1a0a326f6c6271eed2d3e2c0837d019e3dc25a5c39302e907360e688950ee91dae32d876a96930d6c1594b0984820a3a2a9c36109f503c66d7875d0aa603c237ac6150de91dae380876a8b47168c14748cb96762c5c34788cb0f0503a640c820707021d7c1c98fef1be2341c195811704f60a0407442a58cb60dac6d882a5102f153c3b747b39bda191476342a5842a0dac3ad88170f660a94116472b8e562d2c585865d169d1cae58486590e552c265a48b089eaf0dfc7ab503d86fe0d5a81dc6a11f0940e62f4867e88e715f42b284730a0d093e1c4824ea06f152c281503586ca2ac2158c295056140ce2bf8e02846708cc2984ec78b521aba5a8cb51163a2cc43c18b4e90d3182c2e242a785520a9c434822a8fe70d8c3f94b3d870a0e3459e4b338afe327258fc68f1ef609623fbcb3316260e2c58f40ad84de02b23f9c7f30fee0bf440d8343054a08aa708c38b0e463b1c1454d598bca384212dc68f1ab1095e12d834104ad40c61b28ddf0c7d0b0e02982c2a05f177c38747d389621f4a776c04b1dd940b61e283bf09fd40ae1bd8ff707693cd679a82d49f8b409c7e280daa053173c0cc422f86ba08ba813c019001e036a812c023002e035a811c04105f540867d28a8a9693197c5a4501f81ee3d9422b86ad10a63f7e24f8fdf09861392110c2210196374a113c2270ed5383e1e98e0e916f1794340482f905e22da80ec36b0cb621ec777876a9ffb0b347fe81aea03717a434045b38b661a020a6c14d1b893a463b18e909eff115c7bf50198b0619cc7a94ff79fee081a80bc63f154d3ec62c388191f62191406e50158dfa220a809c2430a29404627085649f6737547d9500f9bbe3f3268dc5650a56346c36684a29ffb0b342f682d08d3b115c263849f0d3a3ff27bcc29b1ef140360908d068447088c1ab40e981d20d5a805c57f0ce61dea3c3c57101760faa338c38d103a1e1a0dcc1b9036e19c2078c3891b5e204407882fca01304cc1684ff9872a3fe20b7c16f0902013477250078d42115c2638f8509ca126a6dec68f071a36f43dc500588c62b0a801c38d0d1e0962800c45708b13ffe31286be994718543984b3387120e34599445d8c2e1cc20c1c563015e11740c14c91993632440f28ca29ffb131c24f869f0b8a199c2f584809ff715842ae85009ff31e6c3864fdd8c0e3f727fbc2c91a0d0fae258838d0d1e0faa7fac5871a0e0b243bd4ff380ba3da27f8c5871be209043bd4fb18ebe3d7c06e860f1f613e867d08a8a8f070e243c14fef87260ed27f6c31d14fd3fae30986ae9fd300640e540df8f42037a058c0c901613f9e17581729fcb157479b4fe387fe32da236c4b108d93b5e76b8174826b0ddc09a80cf02c93f8645e8daf051505c617581709fbf115c2514fdd8c121e427edc3ed09353f66020809a9ec70ddc15b823b058a3d8a7ebcc2118ce07945fb4fd58c121cc27e7c6250d793f361c6863e9f6b1a3c32c84b1110e1aec19e88a702ee20747da4fb79f6e0baa7e4c06f02a916d630785b50e613f1e41582ee9f8b004c0aa4fc38b1a1ee27dfc13d02e93e0e2c08f829f7b003c0e54fb982aa3ede14e811505993ed607082588f0b0d843b645538aa61e121a6c34d053a3ece1758176906715fc3bd47838e3620ca078c0f10f05192e1ab847b015b192c0564fb19baa394a094c57f06f604a23bcc2190d1a0962386c6a10f1d04b6339877882531c343bd4005825a00140944faf8ab2157c2434fad831e1c9a10fc765043e0d5a3c3c78704a93b76036809c845b196c10a822c8b431bec2d042eb81e63b72078c343049a0baa077c0f101dd12866d580ad09413eae03d81ce9bfb37f43314fa7825e04d40144fa5863629fa7d1c57d1f193e861918a38960f36740ba407780ee05da337c3c30cdd1be60ba8dd902a90a7e14f86f8930b0b3c168804f035d)) (q (ReplayFast.packedGroup 6 0x105c5b34f638ec61d847ea4f579eae309c2088c449ec330542048c109b07360c60f8f598e9231f26c1c7431b053d5e20a841b18493d1e6278f3d8e86304a794c743181d3bb63d68edb98421d0c6414ed59b4e35ba768c48f18493b1e76384050822308a763cc3507fe30926b7cd6f18293a9675283ff0812309a752cc37082a308a748c7610e653a161a881749ce31cc46054e3b8e9a30da714c7431881382e608806b17f137e62cc8ec09bdb0d440bb4de98e861d0460a48a1886614944504dcf99d21cca6e5c7650ec606241df85ef0b8937163a18c769b771d246044dab8bee17e45fe4da78e9a1d0460f4d8b89e6360e39d8c1c9adf1d0c62d4d6d987e13cc61b4d67987230a42008b6c9aab17342e58c2e83df01c402281ef013934fe2be8de90a0d34ae1628ef884d717e41354d178aee3bfa689c4571c51344601985d31e15066e2ed819a9a070b1c7764ca183ae38ea64ccc9919423302674c2d90fc5334615482ab1a0532866b184171b05326664c8cd1080235ba64cc3fd081632d264bc2d91b821f8a649c0311db5324611d85fa991b08ec7ce4c858c0a3a9257fc46904522bfa2afc55f0ab613fa1e8cedd0945066e0cd83d0960f0e4c58346479b4e19fc3b28646990313242cc4c798ea61e125bbc3750f4204b25a8c0870cfa359a59ec317074d2cee354849a8e130c7c27646798cf21c243bd4b398e321462599c37f1fe12c7e36c8f4685e3017c17848898062222258ac3731fdd00ee01d8f3c95fb00fc6e748e180ea371245ac06b1169217e03e8c8c857f0b147f282be903f149425347ab870e0e141c18b148e0f13cc16846f78ac6127a253c07d07ed128630c85c4869b32bc58f8cce80ab015476c87aa803f007c00980da80ab1b3c02a42d391ba0604484429d8b0e1dea0d4c3c10307158c24d416f86ee05bc16782d3031e04ec1a6416f86ee03cc0768189034a0bac7d6900880ab27442c7805510be15f4263845705e61b6c0b7405585e603cc07680f7166627442c787ab06de1e841c981750dc21b9414382850022129c0c188e1191e152c1d485250a4e126c6d584a10c36158c7488de70dee171409d81a900a9060e14e80f30a8a060c0aa429d80260a740998ffc830703dc14d818309363ac41f7830b0e5e16b438344a785e6004440f88e115fa15042534afd85ee05f4586831d143523860ba80f301ee0a6c6c48183191a126a40fc2f301e603dc2298455103e3ac41ec87f715fa2c3447047ab93a2163c3d54b3186f23e0a2a0c54113cd047e26e811e8f571eac36d812890bf2cc414287aa894f27a44f989e713e2162c253885f13b92cce1d989ae966319d40944b2f9f4e05a2593c54115d92c7658e8d6d08023602591cb1d195e2c7e1ff8cb8963b103420c8d5c963717a43434b178b0e37c40538f749627177c2f182ce961b05f45094b0b86f63fd2580c7c50ea92bf61e08fb702e92b362c184809583161424041d38c2e3b440e943df87c200542e2405587be01524fdc45708b23eec24d411f853a047a4c2c5e109fd1c1e383898489df13bc73849d59f0a0e84272817493a31e6c4d7c2f30f0d232e6bb8d8b081a330a45fc469160522560398847808a027215fc2bf1f0d20f6517831b1461207e2fd8e8508a91fde3fb883d103e076c0f38c90907b1fdc0f481df1921207e64981e11a191fde3fb881f03ae078c648481f9a66076465447f79a2e344c0ee8c988fe71fcc3fb81db03ce32823fbcc9703c234423f9cd2b199e076469f47878b1e05fc72b89e48e4f149c0ba448b89b238ac24585308def379c39383568c9706d46984535871214d22dac55f0945006600c8f8e8aa712a47ff44ed870e211c31f41118bf6225477c8110860b1ee46ef8a0282cb3be40ca8164854317b4387426f80663ca211ac32b065a0a82092c2150249082613782091ebe037434583a1046a1d84276837d1bce3ec4460817501aa16d418290210c9604d454f82eb13aa27442a989ae8c9708dc1988f5919d6124c0848d50860b0e840ba876106fa3d7c1828f591da916d61be811b022a3d640b244ed84de16d211bc305046d09be1048f5f01ba183c1d082350ec20dcc6f38fef11823b5c0ba84ed065a09bc7b1813501da247c1818d9d069a38747c844ed9ebe0dcc7f783a102ea0c0c46080dd0ec208dc1ab80ad05020cca11ac2351cad0bde17b81090216321217bcce9020a329a13bc94b02f626b211ac209046a0dc41ca83b504ee0c547af80dd118205d4388868b01c204f4181825514fe29740da82f584ae096e27682ee84ab0a0451c423584120bdc104839504aa0dd43b08f5f01ba31c44608175046a02b4137835704b608de08d82f4846b08dc11a45b584120bde705828e85eb1bdc15042559cae082412a826f9c160a3212acab114922abc104839504b629bc12a8e0b14b9095606e868b042a196c1b588be846f1d8417b830306ae09bc23d42358ec20bdc181864a84132acc11b82350412395c55788191be2193c0598e0d14ba0a3c7ab8a9f09620fac2a68f60846f095410482f5103237c411b80c90c9e341c103823516763d5c59c84b106fe26b44d7875f0b6a2c9c08b8357073a232a2dacd9f073205340ba42f59c1a08d41048b3b04aa0dfc7ab8b3915822c5c3c3864f2065095617482358b6a09dc1048aaf0fe629741c6828104aa) (q (ReplayFast.packedGroup 6 0xd4c27a8f350baa08ec6e18dcd881a3e226e1c02d005e2df26cbc1a31b2e13cc0ff874916e5365e0ff874d16d522ae2f783bf03fe068c3b285630aba06244558b670dea362e3a18b74915722ac6c58c3b17ba1b6c6214d8b9156068c2f783bf0eca158c2ae81890dea35b45ee86db1db535b63a180029157068c2f78053077e1d942b1834b0aba1d7c3b083530312193c45586f51ada13d421283e109e63cd42ea8283050208ec6e68eec9adb17bc0c483bf0aba1d942b186f50e86369c62d48ab83aa068c6c58dcb0be2044c5fe805d0e8631043078c3d1ada22344498dc11e3a3da407382d91742365c61b84211c2e22ac5dc8b850476029c7934d978ec2149c3994d6d9c6610843a48d6c9b17372c3588bdd1b1630ec3598c3d0c1e38a26c5cdcb0bde0efc3b285630aba062437a86110e8631dc35980028347044c0ff81d516c62fe40d18c0f1b96370c6088d970c16184460f8c17183637ac6e586111836182c60b807d00a60efc0c48d8b111a22444498dc1100e3c740738b9d1c8e30542108e17176a045401480a711562e02723cdcb0c16305c2f7805306960d4c27a842507c21244279846118260b4420f84bf0baa041c11d8b809bd31cec6f484f31839362e6e5860b182e362c7234dc39b86080460b4dc38346303c6e581ff16c62fe402e840d1b86071c723ce3318322f7436d8c209b871ac45ee8c190d661ae460d8c211826183c60f82f18ebe1d847a08de88347068c6088201182e07fc5b181d505e1068e3b2876303120f040d18c170bc621a20d1cbf9022607fc5b18d97183e180c1e081d50832068c3088c1b1b8634946f5c6b10d662f7460c4dc3883200cc02e888d1126370478e80e7011e2e7408584911825068e3b28763031217140d18e709b2f1d8c3b0852d1a3b1854397411383fe07541a88353061208040898b6317f2305c5e6805d0bf2347460f8e5d1b2e303c72387630ec234943588bdd1bd6370c60c4e4791263c740464d9783fe2d8c1008c171cba01743b285630aba06241df85ef0dea30440e38dcb0c1e306c0c483bf0aba1d942b185ef0dea304402981ff16c6080460b8e5d03aa1d8c3af8e47183a365c0ce82a09c8f17e42e587471e1218ac60a8c130d66391c60c4d9783120efc2ae87650ac617bc37a8c111b2e2ed40178e9b09e6305272ec419081a303c60886151b9534760ff811316c62fe402e8bcd0402305c0ea834b06a63cb44078f1d1a3a39742108419182a303c27a87070ba9397639d8c1d1b2e39045da4d1d8402044c60b8bf903aa2f347968dc1111a17e40ff8b63047a347460c841f1cb939c63b1875f0e760a8460e4d1d8402044c60b8bf903aa2f3479688091c0207fc5b1823d047630645c08d1d181e39c46c5c4211b163052738c5c917f22f347968dc1111a1c442fc8f870c563b446e1c6b31835347601685c91b85067e2348e7e822708040ff81d50eca1d8c0c481130e2239c47808c0300ba3e4c404880f1e3a3d6461483b7006602440458d6708260f046238f6b05463e3c68e819f1e5e171268ec603030e34740d98c630b8e17a43758c5f0ee619042478c609f1f012c5c580f909222e9a7b5cf93101a20c416f875f0ec20c941d18c670dca1ea27acc2010e7e1d1463184f318a53cbe1008c0300ba075411d8b8b005a022c07c8107174e311c24884930c353c063a1811297bb1d943af8bdc9da318446e58ed09d2330dc6138c570c22372a738c20103fe1d0c5b64dbb8eca1d7c35886b316de2f7611e901a979f123c5b8411384020d4c1a8830903fe07543b1876102262f3c6518b74979f0f043b285630ec615743b08189179e300c5e58c0b00b6185437a8dcb0e7217b45fd8523181202346008dbb0f9d2f3e02e8bd10c2a31945ee886f101e3c740468c31179e108462d84f31eb1023620c808c97a301741e087650ec61d840c48dcb0b8a17b45e88f590e72148c3b187610ac21cc42994bd197a21d8c3b08c651852318c39c80330122148c3e78c531b7738046914bd18ec61d845e88c6518521ce420b852318a52f463b18761084210646188c270d33148c39c411384020d4c1a8830903fe07543b187610d32372c0898f911f1e359c7c187391b56142c5e88bdb881a10646114bd183fe3ec45b3411382261d8c3b08bd10e622dd25e8cdbb17b62f426ddc7630ec21cc45ee4bdb85ba2f6c050886f18712f6e3b18761101a203c7808f1d1e5e024428580330e7230c25e8c7630ec239c234cc1ff022608041a98351061207543b085f10d32300c5b08bfd181610345e887cd1cf63f441f44bd1881a22ac0488b7f005e08ec5d98d971b751a660ff81130402075434c860f18ca2dd45ee8c41081a21bc4078f1d179f22ac0488749172600bc63e823b1b2e2f1a34cc1ff022608041a9835106121d8430d869905ba2d745eb873317a210342f885610a1614c41f488591c021d245ed84f31ed62f3a34cc5f1040207fc0ea85611ed220344078f011e3a20e4748850b0a623ed461c8bd116ce1a645dc8f2f083213d46114fb583fe07541f48fb1081a2f5c6b3869909ea2efa7d8c1ff03aa2db45ae83ff0d322d9427a8b5a9f4f314c2068b6a9f3b30cc2008b789f232dd4620840118613e3e5b08bfd08022fea7c3cbf9179a30444338c1e9f073dc45b58c370802309a7b8cf7116ca102c6114f7187fa) (ReplayFast.packedGroup 6 0x4e6015834b0aba05a409c81649d3700ac1a583510aba062474a816901aa05ac42b80cb02ca06bc09785af1dae00a274ace570f0e27b2744ce8916d2103461a4e919bd20712423c351108e39c6036806f02f136ee2b184a29b6f30e461483fb188d211e1fc802b108d229620d84031871188e1fc802b114a225431148a5914a37ac1fc8db7185207146dd8de98056158c2ae8efd192212126ddcdb71bd6229461483c1031215743b285630bde1bd463284a1180600ac1618dbb18a637a439e8c629bd30a8c1638c1703ba3daa6ddcdb71bd6229461485ef1b961844015834b03120f042ae87650ac61bd4161835309ea13cc16883ab8ebe0eac6334db7914a107c21087eb87821d942b1855d0ebe06243f5868b07ce17bc37a8db70e861cec6f4808b189a31641d58c7e9b6f0f040c4855d0eca158c2f786f500560b0c1a5875f06a6316c62784f509e60b4464183ab8b2e1b941d543e78ec61d84613897307ce30c24b9c7430e76303c0458c2e8fd70f8c7488ed107821d942b1855d031230b42f786f509e631dc39d8c748cc7190435986628c4737ac5b68623114a2d941e081890aba1d942b185ef0dea2dd46f58b6d0fd636ec5b447eb8fd622945b28dcb078206242ae87650ac617bc37a8b7509422d841fc85f1005637ac5b687611b6e225c6e08629000e3da438d89728fd706244528b650bde12845b081871b9618445b883c10aba1d942b186f516ea17c41fc80531bd62db46dd8b691e3236dc5b788990c821fac3758b73047e39763a18b629b77106c5b584f30e762dca6dbcdcb0c222dc40e28461005617ec1128deb16da3c645b78dbb0d2522960c487630eca0f0472e85c50c2217c42ae85630dea12846db8411083217341db83f91c522da45b08b7516e212445ac825100c6061c6dd814716de190434b889f114a1dcc1e786eb037e2dcc0ef808b16c539766db8411082a10641fc802b038622545b44e478e92304a0e1c5ed0bd217341db84911c8e015c03e807f00e62d745b08b6b16de2dcc5ac85f9091e2dc432082510386328c5ba41c3830e1bac17385a7079e070a723c5a907ee17b47148b6b16e6148c39d8b749c5300ac44a4db79bd60fe40158db7112a2db26f5c1890bc6071a6dbc413188e12446f64a2f982e00ac1a8835317ae07b4601830903ba0b7451746998ec61d8430a869883db3cfc6db88ba805707b401546cd8d9a310a23cc4791b9b30743a38c149b2f305c6078bb50d7236b26c5c0331d4112863b2876307821282383c4f50e0d34863a28c529a3b149c0fec7630ec2185c397402b83fa00aa5eecbdd1802022c6048ca30e76302a651c7630ec20f9a5eec3c10eca158c2ae81890e82302c37a85ed0e8e30225e1c7630ec2328a597c3ff1c9920360458b728a5b2da420d8b6a87cf1854291872e836717340d942a1987e08063a38c3683ff106461241b388323e2a0d1c73b18ed022e3b1875f011504ae3e68e7b1fa23212089c0751c59038e3b1875f18821cec61f808b858e0a82015c2010256068c08987650ec61d840c4802b01160f042e285ed18c6038c296872e81c71cfc632408b840204ac0158dcb180607fc0ea8c391ace2034028c7630ec21cbc398850b05b21752015c3e702560804601805d022607543b085f10b6e16a440686150c1e30e4630802b0e660b647b4880f1e3a01445c5802d020a0754045405198c230e40ff81d5009608ec0d98051174e22041fc84071ace020462340518476012c1a5855d031201d40538b2f1dc900ae285852718a6102c0718881005600cc016802f174e30a45c58bbf04760144772480d8256080460183e7034607541a883530616319416f8f93101a20c45e1828718ce1b947608c470e7e1d146318c530a9213cc455841318512f0e0ea87630ebe1d8439f8c6718c61ea47b382a0972f1c6464148ab94f20c6c54248698dbe310a2eacd2119090f9e09581ff04022db215dc5270e5d071e3b28763078221a2095c1a3022607fc15d812b16c2071c5b242cb809608ec76941c783fe071c5b3874d16d614946c587630ec234720e3c5f903fe07541ff874316ea071c3a68d250e922dac6dd8b7316f2149c3778b70838f0ffc03581c68513103402f81c6828f1b745ee412b8576068c08981d50ec61d7c3b081890e9a1d0c3a482890bda0a841658ffb028e04ac19284191f16212c42a8dc10fae0f9c29387330e5e0b642f886151fe62ff21f3cc0b00ba0232192c7650ac615746188c2307821bd20a3c5cd0b9230cc61586db17b904ae206805f03aa044c15d81a30e9a1d0c3a482890ec61d7c15082cb033a0a8c0958bb317f600bc0a3412b881a017c2fb8ffb0e8607541f3812b17ba0c921f3c5f70ec23b6c2938f450e650c967fd81d50ac60d2c2ae875f0ec21e9c3d4858f0b2e150c2a483a302d21204008832505b21ccc74a83e6864b1f8c406883106490a263b1875f0ec2355462c8c7d18fe3024293839700ba1cbc63a8615187e0a2462686e51e810aee0d188ab1b2e175415d84798e9a1d2462c42bb89fa0aec3a68c008577103402f83e31b9618740ff81d508f2114c7cf840d005e370c5de8bbb0576209c5e08bc70b92183c7848bc288f310346e580531b9a00bc6e18bbd047611e44138ed3178e2e5c3078881178517560d185d50e9213cc60445d59b2e22ac27981d50696)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x67a5e3c02b04ce31343b2875f0bd219fc3418c13163e1d246234b1f8da63142360c67f0d82060a55ec02b18de2e32477c749171522061f1818290d7044c5dd88ef0daa031c015855d0ac2141c7fd85ed110221ac5df48ef8056118c2328bc1048a2df2440c76115c62bdc2a28aef1c321c645e3486b8eca1d7c2fb886b16fa13c435886b90cfe2f02435c02b19291f7e304805083df1d1c0f74113822614e456581130a721d3e2ae856109fd07be3a68c1c822737bc0f781130e9e1d2460a474f822607bc6f786779f6219da393c75f0ec21b943d346778e923082178c02b06a23f52089c2f10cee3194629876306a21d8408985a90e4e1cba125c6d11f0d044e178867718ca37bc6298c2903de00ac3b285630ec615740c4824b009e06bc08986170b8a3ab478081cf16da051c64a827918be121c5c588ef08d22722089cc17018e00ac60181130fbe2db2089c06b00660774028860f18c222045d38fcb1b8239ec05087e3190a2f5c16c850b0225092e37d8e9a83df37bc1788677018e00ac1a8876106a607bc6148c53182e318c6328267177e00f44358c5f0ba63c2c4258e7b04961d3c60181dd190a2db42858f668e9f17b43b180c70eca0624740424b83de19dc6298c630ebe17b4178886b18be00ac1338c290ac60d2c2ae8c951716121c0b6846915ea2af43a7824b0f1121ae3b08b1f18cd07be3b081ef0b9a17246aa8c2718562c7c61941ef80560d440f7888f111a224c7008e7b1e3a3cd44358c2f1c823e3c5b94e418bee3aa2435ce7b05e2031c01581890bda099c4358fd118622edc7f2844516ca017c7204fe59cf61d943b189610b8a185c3e08bfa9fa3031c78580011ea9211e01585630aba15840a3884683df3cd42fb8def018e00ac1a881ef04ce21ac31586b117b630cc5e4803d1e1621543eb8fd11fab3e3c5bc4fd180be0232435c02b04ce17dc6f782f1018e3edc60f8c0f176a00f4785884b1cf63f4443581fd179a142c03483e89fa317dc1f180c700560d443b083531c162fe41f481e10a162d8c7b3c7331ece0c227dbc02b06a207a40ef8fb71f1e2d827dbc5ed018e1d943b181891eb22dd4740c61703fa17142a2890e83df031c60e8fd503d2077c5b981ef181137be1788677018e00ac740808b1bde318c63e85f71aaa3e6c6048fb7111a3f447eac62b0d622f6c63f4fd183c21f7c5b94fb79f36302403585f70ec2370473d83e90a161ccc16c87e303c22dcc2228f489bdf3a041788def1f6b320c7d8c6e517b53e9e3588bdb19053d6601583511f1d37be7408f591bdd3e6e3b187610c2e0c043984f598dca3d627c8c50b1f021cca7acc08b0aba15847ac85069bdf3a0433b80c70ec61d845ed8f591f2217dc7d3872f0e62142c29383011f362fec5d98bcb1c9a01a46f74fa79d022f6c30b8c0d1d02031c33b8bdb1eb23e447cdce8101162f6c03580c71eaa2cbe42c8e01165d3e466148bbf1c9a212c73d8f910c2e1f046014f918ec61d8439787310a160c046428c029eb319dc063802b0ec61d8434182c5032a171c2d485e906661cbc180850b0fbe3d646148b6d18be300c0198c8510b2380411d8e7f08d22e2a7accb79181a07840284ebd9eb218aa740c2f107c6031c01587630ec215846138c5b011631647408bbd0d0616a43978ebd0e613a061f187630ac21d844578e8118013a6e2ae85610a0d211e62a8c95108d0bc674d86771f220bc27c9c71f0ee53e463728c669f1f3d9c0ba4e9b85e219dc3728e9a83df11140f74f458e762f6c7a24f8b8616077473c4f8998061c441a88353182e0c2c0ee82df15b93e1e3b2876104ca3faa7b5c14716dd3d9e02284451e353d665bc8f1983c2303274dc7111c0a022c76d42f19e323d041788e9a965f31fc6198b2f17911a0e02786829e8b022c62c4f418e763cd65658c589e5f13143d34f27983207a45b74f198cee314c5ed8c6685e3022c38882f11db53a6e33b8e9a9e03111404f48ef8c9e158c2ae875f04762e2c243810511dd3bb65ed8c729d372f6c702cc671b871cec63f4bdb8ebe1d847a046778cee110c2b0855d159613fa583c1dd1f252b2e01582671ff523be477865911d9211e2348b888cef00ac51b462395da2ba43478aca818f0fe43118847018e19dc0e28f83160e2f6c11f8f9c97b72f6c203840118492f6e5b483fb16c92c1e42383f90cee071431180c71f062d9c6118413186a27ee11f8c428cef031c1fc802b160e17ec6e586070c76043433b8d0f13f52c1e3ee80c6847f165c11f41238c0e048a3eec6d50056158c2ae8147191a121a11fc75f0ec208fa36ac02b0ac615742418245090108fe36f87a6827304e45b38c35083a30da09cc13916d2100c5b54139880e102c622410d8056158c2ae810d0bf6120c36a8486821b158c2ae86770dc61212063c139108e188c1fc802b1ace2db461c85fb058607142058407044a0a8c2308fa7188e043427a8b8b177e370c002c10502b6031c0028e050fb904e6311884702ca0fe40e28e89027208fc5b3840916d6165c5bc423f881a108461b8597188505965ed8b6707fe2d9209cc623108e3a241fc802b0ac60d2c1a8855d0ac2062474d813902ee131c0768165076a08f411d8487077e014c1618b07047e0b1481b41658ebe1d843d341398c46211c744802b0ac60d442ae85fb0272051c2438f9b02ed) (ReplayFast.packedGroup 6 0x174c0638f871806194416583451715026603281130daa0f8c063802b057e2cfc22780450caa01b404c42bf8e4201947c381130daa1b0402783e30ac61ae460281e103be2dbc60c83c9093901960328721009e044c36a83e30056158c389871f10d60afc1658b7f03c2077c5ab83c917010afe015835506a22e6c5bd81df04762e7477c82bf002121ae1f185631dcd1c7e1f1856317160f96025823b1da61272032c6b10e420f2c08983e3018e00ac2b183e50d9e1c4c0328c5f1806174c1a2cf4f033d01962b1802b07c6044c39087130796019468f884b1c0239ec44780c70ec61d846068c850a161c7c1a28eda8e3f0f2c2e685f7018e2ebc1e48ebc87cb044c07ec6d50479019603280fd07c91b063b2875f20710f2e08986d507c61d943af83cb1852178c38f86c118551c7e1e58c29022630941f187650ac61d8438f86b10d6a30b4134c6070d5e09a424e471f8e3e1c861f1811303051c7e1e58c290bc6044c61286d50eca1d8c0c486070b8a1c7c5c184670d96272238fc02b079632346144655822619461f1856309390f2e1e58dec892b119c07e84be847b1d943af85e904790f2e027811307c600ac24a8c0f03be0f2a24ac04f02260f8c01583c916ca07841e5cbfb0182060a1e4c04510f109160328f54809f0f24015804f1706091461581130daa3552027c3c9079630a40158651176e013c0898c250daa0f8c6378c2b08ce1ae45798c330d9e060a1e5c3c902261b543b2875f0bc60f2c61584950cfd194608983c90daa0f8c3b2875f0ca230ac2f4867f03061b0c619465182260f2461286d5018e00ac3af865115d62b8c32f8467158e08ec5c1465187920f2c61485f7018e044c61283e3089e19442d485ed0caa30c438f805117f51c7e6178c2902420ae43a48d968cab0f241e58c290b9217dc0638113184a1ae4315888d0daa0f8c01585630ebe1d8432a888117f61c4e060849c8ca30f2c1e48c290ca225cc61846559cf637041dc81870fc63214390872311062bec32a8af68ca30f241e58c290b92044c61287650ec6062432885c50c2e183c5fd8f091859194608983c9184a1b54015865112cd0f2e1e481130daa031c01587650ec61d7c0c485e30e2612541e58c310c1217144b789670cb225b2389c3e30eca1d8c4b085c50ddf181c0c143cb831200ac08983c90bc6309436a83e3079619462338c95170512561f18c330d8e060a1e5c7110eca1d8c3af87610ac2259c37785c50a5e151c5e38c328793044c36a83b9018e00ac3b287630ebe1d840c483c9007a0f2c2e984950bc61c7c2318ae315ea259c4b18af71cfe171442585f10c0e18243168af30d6a194463b871311051c7e24a85e30796174c1e4803d0242044c063802b1ff63c2c42588551cf61f5c38f8b69008a112478d8e5117a62194627471f80be024224ac3c9024215742b08ddd0796174c1e4803d02261b541dc80c700561d943b1875f0ec2062424a886b188e118c57a896712c62bdc73f8af30ca2171442586b50be2370463088831d46183c6018c650e3e1f8a435c4950796044c36a802b10d6118c35c8af290d717dc1e585d3079200f408986d50772031c01587650ec61d7c3b08189192a21ac5c386b308d2067c6258af512ce258c57b884b0ca21714441860f0e26313a24ac3c9018e1ac424a86b10796174c1e4803d02261b541f180c700561d8c0c48c4708c62b8c4b38e7f089e213c0228899035e08943498f5b18c121ae2e985f70c56223c7008ea1033e2e1a1e5c3c902261b5406387650ebe0f2c62485e90cfe1ac458f8c47092b17dc6d643cb879204847fd83c90242044c36a80c70aba158428385ed01160f2c0c487630ac61d9401580c707c617b424a85450a8625845718ae70b8a12b4574869f0935125604585ed07c600ac3b285630ec60d443b08353092a1c44435896915f21c6c56d830b1d46126a435c7110eca1d8c1a8876106a61c6438e897515c20c2c75181828ddf2bdc38c8aee892b17b43b2875f092a08f611e8686892b1d8462f8e1900050f2e3b2875f0ec217dc6d686b10d6e19fc6398c1918d21e9c3a187e50dde000a1e4c1130daa031c015855d0ec21584435826709fe12541e4803908ca2b8c4b38af7079615142a4884b1c022bbc5788dc1111e1c6455e8ce911de17dc27884b913f133a63b287630ebe06242f185c50c1218b433f8002957b031c7548def11df1d8463281fd0e6633a460143c9892a00ac43582670ac2157427f81130daa0f8c0638abd1d0223bc2318ae30792113c700888f1d5239045c54ea98bee1ae469248ef805623bc34182c50bd2065411d8b8c91df00ac1338ea9157a3bec12288ef17013bee60c874918bd3aa60158c6b048a2e42740c5cd0bae318a55ec04f1bde178c0158c95157937be2f180c700561d943b1875f0ec206242318ae312ce2bdc2a285490b8a2bbc304862d0e321e9c6414495805621ac13385610aba13fc08986d5018e062424a8c470bc637bc6248e8108d232545c34e818eca1d8c3af876115c6259c2a485c518a22f1e31687a6892b00ac4358267022631342b0855d09fe1b540638bc7189212545c38d559c82355224ac46915c6152424a8c510e920ecc6094e4184763bea6f7c5e30eca1d7c58f867e9aab044c36a83e3018e00ac3af8c950476178c2278aeb15c6197c563419f8072)) (q (ReplayFast.packedGroup 6 0x2645ac80a516c2098c75840a596ca0edc0c381df11062d8c37e880c81331ad424a408d80ca1a2c25286d505961bda01ece29007a17b42b0855d086613fa01ec08d008a00ac0d7823b001a062404c8045005606bc11283c1031215743b285630dea1724039806508c6198c44d8e211a3e3a845c9803d0e823d045be84330d49023602280650d6a1904063802b1852174c231808d035e325411280a51715023601585ed0e9e10cc44a4065801a019404680e301f230e40628b6c81f300ac2f18deb16ce111c09183451879038e046806502260034063802b01c6308c61c83b70ba6178c07c85ab01162ee461f8e4d1096058462186df0c6905862f886070c12183461e8c4117fa19043758187110503e60068c1113f630dc07c86090e8a310207cc00d02c230442f1811300561d943b1875f0312171407c896f10d225b432c84c312cd03e601581890ec61d942f185c5001a308c0ee8bfd0fba07dc64a8ba1170a11a407c88ec82c3031c015863718220d441a986090c1a31047c58bfc81c702340328deb1852038c0e18c1703ba300c30c81951bd600ac7588263174e01640c484a10bda318c01980c71a4621543eb8160838701946f5808d18ce068e3af87610dca3c1a071c0e3011a37ac61480650226068c045874f19460eaa0d1c0330ba637ac063802b182e068c601805d1c4e043c3e78c631c0217b4133819f17d2325466d41a39bd6031c01581891d62128413185ed174e318c02c810e832b314c21587b5145d038e2478064811b003404680e318463b4461640e3811a0194071800d032a068c5b38c111eb238ea0cac195034703145e74195811600345b38c3f1eb20802071c08d00ca00340718c3d032a070c04581a30e9d070e0068c3d01061874063802b182207a40e184510d9a2ba20e1cc3d03471b345ed8c42832b00cc00680c70eca1d843588c4304962ff46d5819518221d0c620860f1e9a1aba0cac00d01162f6c15040e3811a019408980c70056038c045848f18ea06543588c7b17b61d1c62b4195832a301c15f8e32832b3cfc18081a2828f078402e826a81c702340328147091e10ac30e80c700560d441a98c1b03d2038c3da81ed06122f646038ad705c22f420a3c08d00ca123c62b874d1835038e30a8dc4811b01940ca80e3079217cc08986b30b92031c015875f03860f2c700842f011a14e421583e503d22bac57486e50fd600cc0cf8f210cbe2b1c11d8b94811b044c2e4800d018e062422281e90c5622344498dc11e3a023461785ed09420c945838bfa811b17240638033033e3c840468c590bda211a046c0c700663c8423081e9089a389c0468059028e2e441658bac828f00ac0c485ed04ce051a222c02b181e305460e844d04ce2ed2217c0650226038c0ca86b30be60f240e183cb1c0210bc3a48c0f1a463052217c065032a19da1f2c1130b92031c1a88c0f0066067c7908b8108c20b2c0bb43cb8be61acc32085c9018e00ac447889f0c5638cc0f4842f17f1070e08985c9018e2d8c0e1888f0c561d243a1874d16e63edc5b541c396ca044c2e480c7005638040cf8b57192a1d340e1419581c60f242f981130d6619042e480c700560f2c447888d1c02370444e808b088a06545b28b73033e39345ab83e516b51116015842f9fa63ac20cac08b1c02044c2e480c7005606540738bfb1812067c7268b7f17660f9611d8d2a832b17cc0ca81e100ba3da416c8e010226031c1e88bc31a2230c21e5c08b0782044c06387650ac615740c483d107ca1d1c1e586f519463e6c6008e3303860f9a1f2cb7318fa38cc7cd8c0887a3022c30e8e050e821b947a243cb9f6a316a071c3c902261acc2e4800d018e308c5b383cb07a238044478e3317fa3e6c07143d1818e00ac0cf8b850476340c77c8c3f058a39345dc43cb806617cc35985c9018e30440f48d25111e224c7008f1d033e3c845c2846105962e8402c808c879300340628345088a30dc1e4874d18210f2600682030e8e30fa1a2c0450d1600ac2b183d0818b00ac06241c396d610ac0e142bf911e3804688419589222e6a0a3c4a11765044e0068113028e30ea089cdeb0226051c62f4113828e065408941ad98d61cec6518002832b051c7d88c72822731543a38acb18d503162178894813325cc1924065801a30d46f58c470072003461a8deb188e0f043b285630aba06242f686f501163d1a027c7650ebe2c6a01ccc4d0e761d1c6278ca31889003608986d5009e0f2c0068065188e0f8c04c8c4d047a00e40158e9b032a0b147234039844a0f2c089800d00ca311c2e680c7189200e462586410d6608ec5c38469014b37f40cf4039801a044c01c823b170d00e60068113189208941e58065188e173402783e3018e00ac2b1803908d2067c42787130fb62ffc0f081df16d2304c1e48ba3014a03ec06240998b9a031c01585630bda08f464a8c49170e11a40cf884f113206b4112866318961c4c5ff81e103be02620d6c5ed005606bc0d68045182607a45b4409996d2080c609406582260f8c0c1800d0226178c0158e830d8e3142006c02b0e42003439083cb00ca118c2328099009e044c36a83e3018e00ac2b1823d0d9e1c4c62f8b8d180a08ec64a82cb03be3be42f68ba918320b1459782448133044c36a83e30ac61b041f28b8c80cb1c841e581130daa019404c86c118be) (ReplayFast.packedGroup 6 0x198c80a8896805b00ac0018c91001a0b0c2fd875f0ec23a442a480650f4e3142006c003094a00b4006843f1d2100360018dcb001a185425280e2807b31543a68c18801b003401e8da7001a35bc01ec02d000617bc015855d0ac2080c045400d805a000c01e84410056003477e8c5e805b00ac001802d001a012c77e8c3a8097012c25280031d221094029404b805a003400185ef077e00ac3b285630aba062477e8c3b183237ac37a804a805b00340018dcb0056324477e8b6f171a00b460c808318d23a9c79381dd18be183460240839832181c307804b9ada317a016c00d000600ac6488efd171a041c01684a51d22372c2f880c700a610f462f804b18d2184c60281e11d69012e01580031dfa00346488f33171901163e68c970255003625280031b9600346f586ee801b000c2528e910aba1a2400184a5001a3a4404c809f00a6012c6e5875f0ec21e9c022860f0105027e3af8761087e1e9c5bc40998056000c1618c91094a2cc474885fb050a02642a48e94813300ac00185fb050a012c252864f0ac6157404f87130131027e25280030096372c04f80e38c1e060a052c55d1bf1027e001804b1b9617bc1df876303123d6c30d40839db6319a025c003094a3a4400685ef077e1d942b1855d03121bd4212842916d6014c6d38b6c801b193c25280031b9600ac2fd855d0106012c0068e91050a18b42298611013337e4373409597162e4c3a18b80801b012c04184a50006372c7488053001a1ad404a84530c22013a04ac6070c1231dc62b8745183500360258003094a014c0158e91001a372c2f783bf031202546f586070089025604187650ac6157422984a10dea3e24632400d894a003430e804b010612940018dcb07de114a029c0030bde014c015855d0ac206c2045c6830a05012e25280031b9600ac3af8761007a10f40258613011632446f485490f4e026404a8f1918cd026635c8c66812b2bcc2338b948117000c02585ef077e1d8c0c48f5a80cb2cc41428e94809f1ae435a8c608097000c01e8425008b12940c1403d894a0036748800380560194252800d00063ac403f80e28007000c0068deb007a019406380451852300c01985d308c6017473f884f10aa201c3eb804b011e077460b875f0ec212f425f858f0d62319c1d987ac809700346f5803d00ca129436a8101020e2e9c1658b8a808b000c01e8065094a1b54063802b0eca1d8435c85c9008a2fec0f08e33028e22341248dc10096119c5c18c95059616a45cf80e7185a1abc3678c32809700346f5803d0106019425286d5018e00ac57184550a720f9a022c06500061ae4006803d018e362c700888f1c6601140f48bdd17f10116063803d0006019435c8d8b1c02223c7198463094a1b540158af31a4a17cc60686cf180d000e0068deb078200f403284a50daa031c01587650ec60624001804f1856317c0198465171a012c0228c690c2217142f68c6b011630140f0805d059608ec5d481ab0202023c3e78e011c9a1d245e082c51831022e027800d008a31a4015807f19e501160278065001a0114602802b1d621a2c25280c4808b013c0328003185611945c6800d1bd6317c01e8033094a1b5406381e104ba0b2c5d4400380ca129436a8003047a30aa001c00d1bd6019425286d5013200f40198083001a37ac03284a5008a115436a802b0ec239ac4258dc101162bdc027808b001a00f404a8c050bf201747b482d90e361a640014095801a062425085ed0359022e006803d00ca129436a81e9047a306404581ac808b00346f5803d00ca129436a80c70056158c571823d18be07846028eb100fe33cc131849e801b019425286d5001a011411e8c3a808b003461180451872173403284a5007a020c22783b70daa031c01585630ebe118c6c58b4113722b8c42581e903c230445fe808b0e2630fc61e86410be64052022c03d001a308c0198065094a1b54063802b0312178c0228c3b0ba6118c73f884f1132027c11280a5187a02543588e82814b1ad4349409f801a308c03280451876118c01e8033018e174c73f884b1b82178c1db802b0eca1d8c0c481631dd6005c2e286090c1a05846208bfd187e2c1c1638c10812b1d943b186070b8a27243638c42808b00346f58065094a1b5436086d3188500f601e800d1bd62d9c04a82251846178c03284a50daa031c01587650ac61d840c4823d192a30ec5c285d308c6067c4278899008a1ac435a8269187901163b287630d2630f430386cb1392171201ec065001a031c01e8c2316ce30e40278c3b08c61ae40228b851a3e213c4038109097d011603284a50daa00ac720403d80ca129436a803d013e011411e8b6e809f019425280fc808b01141e08065094a1b543b18189159602943a3874118d631f4360804f0c2a19a2052c3c10eca158c2ae818918aa31642f4873b0dea316a022c04500560d442198f1b02e9027e01e8065094a1b5404cc23d18bd00f601e809906a2027c0528c2c81c733cc062c2630ded027e0328463008a00ac062809f18ae019425286d50aba16642c88a11020604245d582cb171d027e0398433013d03161a880a5893205da04cc03d07821d943b1818916da2dc430885c50bda02365b9873b0e8e2dd46518b6a807b0194063802b0c821ad401e8b6d16ca17242f98463011a2d5c2788d1f1096213c44c88070cc2))) (q (q (ReplayFast.packedGroup 6 0x5c07c855d0ebe0f0c1df81a9035e121c00e9024835f16f42d786dd0d0100761a5855d078200741df8169016e059448741a9835203e400b875f0b7a16bc26886811dd906a607c801709860f0c1df80170aba193c2439025069600740d480b702d106a61df801701f21d7c1e0816512fa270c32d84c7137d005e0d480f90ebe16f42d783c1002e0efc34381af03621b8c14384cb1dba05944dd897d0cbe270a0d8c6e518e506be2de875f0b5e1a1c0478eec8353008c33740f9804606a2063c02307820f0c06380f90b2e126a07cc023018e0f041e180f90b2a126a07ec405083e32aa07cc0fd099a03e207ec0c70b6e007400b80270a92142404d890f07820efc0b28dd481f3008c1d440599bbe202a011c023123e03f42bd80591dfe1b3c02c4027804e03e207ec0590046247c07e81ab8f4a21d207ec90911ba05ec47a402385a606ac02c8017004603f414280da81fb0ad407e41ad89ee0b320d5c05907860efc0d584c708b106ae3628058833f1314685408f811e275c4c5865d139901660d5819f01fa247c2ba805881fb03f447a41ab832a067a0b2c1651acd067e2de85b71c1a1aba0cdc40d195906562c0805882c70c9c1da41618cea3dd20a3c7a10cea3272086c36f021904ae3d7820882470d843b441138ebe161c6ea410d85360c9c168410191ea247c07ec17d11b9009e6ea902d077e30cc0018bf7007e175c1e08c4306961d841a985b7004e00742e080fd05460b3c08083f90a8a3c14397884b10aa320c73d826110ca06645ef8e0502aa0bfc2248c0d03b22de2080c90f0782310c1df8c33003a005c1ff8f9d1c92319a07ec101021a151407e899e821b1d844d185b70b821cbc5cb89a08203000c5fb83bf1866175c1e08c430ec216dc013801d0b820aac610810107f21514782872f1096320c73d886517be055417f87c1181904063af80fd0e02270a07ec3c118860efc00e801701363e7207cc3c3078a31fc2b240e390fa164a063c5750b32133406385b70b5e18cc2648ecc818f031c1e083bf0992112a063c045121d027e2bb8cd8811f023c4e4865f130d023e32c865b1301011600b83f9003a026c1df83c1011e027c1fc85b70b5e18cc1df83c1011e011404f86df1931027e58e840b0842105c6af408f808a027c06386df011e038a063c3bf07823262047c3c1077e031c1fe840919610116022808e81cf00fc0cd40e387820efc1a6409f8b5e16dc1fc809f077e0f045918633199d027e2d785b707f20f0407183fd013d038e1df83c107f216dc2d78cab195e10243198cb0818f32ac20a8cba813f10543198cba811f0f041df808f195e32e41fd8cc2811f0f041df808f080e104c6ae408f87820efc6b284011aed011602283c1077e023a04cc4191fc5023e0478cab080632b2047c40f07fa32da022c4170089020e2b982051d6d01663b08dd4808b0f041df841d0816356a019c41f0b9a00cc73f8e97006b0164080841f011d00b602d802c805f173c315402d806238c2015c36b0cb615ac3b7400d88ee13e427486d90ee2191a002c61510d9000e002800d005a31140018dcb00560b0c01a8c13058e31343a3873d005d00d63a2874d005f313c3048c46805b00ac00182c30bde00b4163802f010600d40e280810e4e0194086863a806b000c016802f00560b0c16382671b96031c21d8439084601140018439010600bc3938034811714445ef40838056031c00182c3005a099c163802f098a071421184390876372c1a5855d008a1d143a68c65177e2db40b486171922300c5c581dd1d3101163b08bb5182e2d8c6088da70c2e2fe470b81e10089019661080358e9a319a017c035098a00ba01ac005006900be015802d04ce00145de800305860b1c60a8dcb0be2031c0e2843b0872108c5b58c53186e00bc0f4805f1cc500d63938c5c805b00ac0018005005a17bc341855d0ac2140a016c005000600d421c802d1b9a305a016c003006a10e4002804b000a00b2025c74903de3162016c02d18c500d60018005038a012c01a80651daa00ac05180c701162de43728082811707a451940838006372c30b860f0056031c5b08f6b16e2077c3598ae880cb1d7c3b08c210dca3cba025c02b00063c4c05180051b9617c40638deb0c0e1824306804b16c6304460c8c151836307c5fc83b90c82024c0c38859183a1744375877280970d4c1a886090c1a0c2c029804b1465014e2b0852f16c22dd45b38b6b05be143c594404b8c1a18240ee8c010e8a302a01acc63182e00b63a58c52800b0014015800305860d2c1a98706800b00340018dcb00560b0c163802d0c2e001474580031f62372c016861719060f44002c0031b9600b43068004805b00b4015800305860b1c01a8005009610dc7d8805301462de2029c003005a00d40028539001a372c1e380530fd6186a029c02b00060b0c163802d006a00140258fb1181a00d400286d10056000c21b80c703c22ba41e88fa6809700347454035800610f47788e90800b00ac00182c30bf632442f78683001a0a8c1128c47177e2e2c21b8f59006a07145b68461000900b6001800d1b9618240168c471f62319a016c02b00063bf46e5860f0c2a00b47d88c0d18f6061c0018437038a00ac16182c71b9617c42fd82250096000c21b802b018e1d7c57581e105e1012e2308c4318fe31cc1dc85cb0c82) (ReplayFast.packedGroup 6 0x314420e8b7880df3eec78a84fe80cb1394742405780ae30840328f6319061cfc3a28c7f035a3172032cc2100061d8c1a5875f0ec20d4c63380650e923b6c62e8c7f0e6216a40d4405780ee01fc62188bb00ae319c0328edb0a46317202bc077031601fc62184a10c32015c610800317ee01bc5bc81e300620d441a985df0bc231fc61985ff100638846918c5d1c8a207c186407f802e01dc0c587650ec601fc633860d0b8a07d4049407f87c601dc610800317ee01bc5bc81e300621d8c1a8876106a6158420685cf00fe2f7c186802d0f9e387c457816d033101fe03b83071db501de16c8c2100062fdc0378b7903c600c41a8876106a63034185830909ca310c3f18809101e387c78e85ff111231fc62e816d0a4e066470c85cf18cd015e610800317ee01bc5bc81e300620d443b0835300ae0b6403f8077181a0c240a9807d18861f8c404880f1c3e3c742ff888918fe317470c816d2052319a03bc35100ed024e610800317ee01bc5bc81e306960d4c2ef85e1162631fc7ce82ab15a101fe1a88353061601ec18640579842000c5fb806f16f2078c3b287630ac2015c03f807b18862f7c0498c830a6e0b842898adb165207247ce840d1d5a178463340938ec61d8422e405780ae320c0498bc31885024e02b8c83181a30840018bf700de2de40f187650ac61d841f186050126203c0ae8f0d04922f7c03a8baf04a231ec30786af0da21272049cc0d0c0a015c6418c2100062fdc0378b7903c600c43b187611e3a38844448c5d012631fc2ff87fd1b8205747868bdf00ea149c5d7873904a2183c63d409389e63d8c61981b318cd015e60680571842000c5fb806f16f2078c01882df1d6620244078e1f107217fc63f81f700fa310c049881283ef30840018bf700de2de40f18031181a015c75988091c3e17fc63f880f10723c745ef802d012607dc621409396f2024c7ce84f318b907de1a8807902f1070e3b183510ec20d4c18583090c120aea0d6c0030ec60d2c3af8353035a40ba0d4c1ad1dc505b60018bf705560aa463f84f7179102de00b818b0eca1d8c20483fd18ce30cc30685e10b8902760018bf7080610241fe8c5118ce30cc6878e3f172a065c639406f984202741068c67049601bc04e820d18ce05b460681c31842000c5fb835106a602dc5e487bd0ffa37044378bdf1ce6004c0238c3307fe310c188852506160552037c09d041a319c0b68c0d0352070c610800317ee01cc0378c4317be0ffc20480a1186631744048e1f0f7a056e27a8bc8813b0d4473881a91842000c5fb834b0aba0d4c7d4815b013905b60d48c2100062fdc1a5855d06a6408c0f982fb02b72e540218bc9059a05b4154815b157506a60d48c2100062fdc1aa8563069615741a981d503f63f5c0eb8bc9059a3034154902300e21b5c5ca864918e6091c2438aff1865070e0d48c2100062fdc0fb81d51fae075c606902300e21b5c32481c283ef30840018bf706960d4c0fb8c0d03e60bec0218bc9059a27da0fbc1a903ee319c1068a3683ef30840fb824a847b010c73941f780062fdc610876306961d7c3b0835303ee2f2416687bd0ffa3704437874917be31fc76d85271dc608062d4872e83ef308402180b71ce601cc5ef8e39188506a6610800303ee08047eb8c671db6005c62887650ec608f4606818b2046379430b85c5172a06a463d85e70be61adc2788c32847b08f4125c74d18b908f60018bf70b9e0c446218f0918f6080e30780508403005c0fb8c2100062fdc3b287630aba15841068203181a075c4af823b0402320c30485c50bbe2612100cc0d18420804621823b0fbe320a11dc35106a61c441858e788407408c36b81a8840330841a883531bee0c445ef830d19060b8456b41f798a230840018bf70ac60d442ae835303ee30340eb8201041a080c619840f07f631746218df706221fec5ef830d190631cc24082e108c62b62101cc5103ee08041068c2100062fdc60681d7008e080c62e84031e1e310a101c5e11842000c5fb834b06a20d4c27a84f303a239441668cd117be0c3464182e1159d080663384050836310c62e83111db507de628835106a637940f981f718ce101420d84111886317461981d103d907de2b181f7093d07ee0018bf7040230847eb81e303ae2de4606804303f508060ea800317ee028c5bc81e703b2319c0f4cc0d07223a120eec1d500062fdc77880a318ce079c5bc41c3986631cc0018bf706aa158c1a5855d172a091c2438229117d06a66398c5100062fdc1aa8563069615742428b95048e119c1148b02823304646ec834702d1065634285e70905044e3af87610f51031e518831f1459005e00b80c7123d005e00b82d281f32f7c2898c8280470e6c3c7401781f206a400b85bd0b5e035449289151c1a23f4089867f125619640ca81a9124a031c01189310f4e1a3c6d041b1864e38d20d7c58b0f7106a6142801682031e5c3db4017802e03e60638100811f3a4c1ab40178b02005c6ea40458ad6009e424853d08f9007632e850c802f008c1e081830ebe1d840638027002e011448f801d094a130c4be89c3138e26fc2c5865b0a1a38344ca401d8ebe1d8406380270b7a16bc340808f0039009e26584c7002e01143af89c312fa16f42d786871376197c0d8401d8f4e31ca00bc55d0b6e03e400b8443047e1b8c2848026802f)) (q (ReplayFast.packedGroup 6 0x13cc63184f5177e0b5415789e0813b311c629840f083a22946148b6d00e6011c3294039806600e41d980a480733d2401c84f3011b023420f841116c902360ff8b6880733a24046841f0071024e1d986cf0225022e00185cf0b962fca03fc52d083e1084622406980d20d440bb8351028a0bfc0ba40779d8e36da034c1f100d2060a037ce89188e2db42038c3880d3031475840578d861eca028c05700a1019630586c70d5e1ea413d863a80af182c2ae856100ae082c03740579bee3a12028c033041618ec36386df030500ce019805118ce015c0018bf702ba2de40ec81e8806701940288c670066310c02b87610ac201a403b807f18ba102c2018b7918a2083c72c85a50c762c9c269852f0a7e2d3203fc05700a2319c105805118ce015c0198c4300ca01dc2f087610ac23944641807f17be14dc2898af880ef30cc1fd83fd18a23bc462e406980ca014463380331886015c2b080770c123d8c04583030a6201a405b407780ca014463380331886015c2b080770a5e14dc034809300ff07445bc8407024d01de641807700ca014463380331886015c03f8bdf013a317407c81f9041e30345bc8f9d106a056a07cc0570066310c0288c6700ca01dc641807f013a31741a883530e362b6c189860d016f3d0c049409d97be320c1a88353081602dc5bc8c0d0626083c1738ada80ff01940288c670066310c02b8391181a1c6c3f188091c3e01fc62e840b013a2de203fc06500a2319c0198c4300ae01fc049c3491f3901fe001809317ed01de032805118ce00cc621805700062fdc2858077181a022c641850f0e4601fc62e87e3041e20247ce8e1f012713cc27a8c7f00762f22045c7630ec21824397407f80a2319c31d803318860194285850f18ba152c2668c5103060fec3038f43186501de285839103fa03e2032c05118ce015c3b080650a1601dc60681f903fa2e5c576407780ae0144633820b002e0144633807718f6181c032850b0066310c0018bf70eca1d8c3b0895f15da17142e385e1186634a440487e305b21c8c39c8c8280ef0144633803318861a2c034808b1a0901a60288c670416015a032c05118ce00cc621805700ca01fc63d85fd00d221841e78077181a01ac0df820b011709242b187610c461b8c24d40778ac201da034cc8507d23034034839117bd01fe00b806500a2319c0198c4300ae000c5fb87650ec61584303820b12be17142e385e1186634a442c8c85181a01de1c88f9b0a6d01960288c6700ae082c572405180ca3174049805700062fdc02881db03ce303415c8b7880a300cc621806518ba102402b87611f36303402885a900ee1ccc16c83030116175203bc033188601dc63d806518ba10240018bf70bee015c2b0850b0a623214374807f00622de203bc0331886019462e87630ec2158403b8c0d115e01940498c5c80ef024c0018bf703b61024101406580ca05745bc406580ae01dc7cd8c0d00ca00cc62185f700062fdc1a887610062103402885a90c1e31ec03f8f911cbd01fe0018bf70eca1d7c42c88391c3e224c431802f044a1ac4359868118e501de03280331886015c2b08c8302ba2de4206807717be14dc289886715ca07c460640778066310c0ae8b79081a000c5fb8031190601942fb85cf0c3a0ee40c2875f0ec201dc6068289005e38140a986b105b201fc3f185d518e620241e787190e2a387c2d38b470cae218a0a9c033188610340018bf7006217dc2e7876102a606a438e816d1cbe39f473b41a98baa1c64596416d844a1874702840d00062fdc01885f70b9e0ee40c2875f0e3a1c5c72f88591072387c3b988930332195c01782a318e61ac46ac41538ebe1d845a3871b165501fe0018bf70eca1d7c45b822509e610d461940778066310c02b876105fe07c42068aed0e362b5a032c05700062fdc0f381528067015c0018bf70ac61584032803300ee319c0ed81e7181a2de46f288bb079a186423f853303ba127a03bc03303f607542ae85610c163c54283855d0ac23d0c2814033802e019464180570eca1d8c1a8835300ee3174019807f18ce182c6fb85e117be10c42e28c0d06260b9c48041078bd6128203fc07718ba00cc0328c8309e6370a019c351006612440bb403398a205745bc807f1866019464187650ebe041c5ca803302da2b8c2318c7304821a1c3fd81a882db314403f815d16f2041c5ca803300062fdc61985db007e019464187650ac615743af8461090209043fd8c670bea37cc39d86b1116e31fa019c15d16f201fc0018bf71866176c01f80651906015c0f8820b181a319c301816d08c200cc6f98baf0d6e126463d416d80ca320c02b81f1181a180c1058c6700fe30cc3b2875f02da118c63982410d0e06a62f28e0482db000c5fb85db007e1d7c6fa8b411be60894358865b0d0a31ca083cc511866158c2ae80b3020e11942418a0e82bb3d2402b407f9866015c03f8c670832054e7a48b7880ff30cc03b8c5d00ae01fc5bc8413024f3bc4628407f8c16015c2ae856100e6083c3528dfe80ef01dc61980651906015c3a08c6700fe105c0938b7880ff005c0328c830e82319c30580570eca1d8c03f85c50416257a03fc5df0e7a31fa03bc06500ee182c03f40938e82320a03fc07f190501de0328c8300ee01fe3a08c6680ef005c02b87650ec617842e283df1216097c7dd84c7041e) (q (ReplayFast.packedGroup 6 0x1bc03c835306a20c2c001834b059e01ac60a8c0105560b7c590406b8c161d140354079983a302463e8e271d3a2c1a037c35106a613941848f6280d700c43708c1d17f2017403587cf012101ae00b85d90eca1d8c3af8e011c3e3cec73b8c0f044a178401c85c5183226f432d89c080cf00c40338c1518b230dc2ff805f1e3d019e018806718222fe47058f9e80cf00c40338c3f17fa01a62ff87ff1c4d019e018805f11121f3c3e68e1f1cf617fc7578c090fbe31f2032c017006a00cc37080010006158c3b1834b0ebe0d4c2ef902f0a12216c16685b90c1604cc09d82eb0945014601a80330002376c0fa81d500061d8c1a5875f06a601447c181391a1e019427e82cd205d019601885630aba15840338c1518b230dc5c485ff00be0192033c031081630fc6088bfd170a17fc02e8065820a388a028c035006600046ed81f50dc2000c3b2834b0aba1d7c3b083530c16142416787a90f4e097c032827b00a216642488069082e30bc6168bfb00ce2e7a034cc591802315c5d28067855603fc1288a0080b7118c5714051982a303c20b8b62809b000c0268be317e60ab45d8404d978a0aac1578bb4807317743698680806b005c0018bed0002305c019876506aa1d8c1a8876106a600d45b681e3006200e41088c0300ba0134028805b18ca0c2c16f8eb312b62b844048e1f0bfe318c03385c50c2231840348c470dca3e243478e9f159101a620e841318a613cc61440678ebe2b7c0018bed0062171c2f585e51cee30a462f84130cb6311c3728adc80b71d8c1a8876106a6139430a83090e6101360198001006a00e460180030422305c5f68b6d03c60d441a9823b18ca01342728bd706123ce2026c001182e00cc01a80391806000c5f68b6d03c601740188f9f187100e61a88175182e00e427288bb0a4a3484632403980f6062c60b8051009a00e2028cc3916da102c0378fb118a501360018bed182e0d2c1a9804d09fa0b3c63182ab14d101360018bed182e0d2c1a982cd1cca2efa01cc01716da30e402f800317da078c1a88c2902ca09bc5df811500722e2c0248737005100e608289e6806b000401a861f00062fb460b8c0303ae39cc0098043008e2efc6148f110ffa370473d80391f9201346328eb300d6018c3a28c39174e2284629404d8a1613942938c3918a60ff46424039982e000c5f68c0303ae0d441a982d906161f8c2728c38806b000c5f68001182e0d2c1a8835317ae00d415182cf059a13f40218c2905f6176c01f83091806075c03381990ffa370475980a118ca2f0c61c403597ae000c5f68001182e00d415582a918c62efc27e804318520bec601809b00062fb40398c3909ee314c1fe8ca0806b000404b8bd7182e0d441a9830918060b7453240078ac615742b08b89082a2e0a000c033034600cc001876100a200042e785c901163ae45f74001800200cc03480930072014402d8035000e0b640018079009a223c4468e1f1cf60ecc05b809d17e902de001876117861ccc2858c8517ce02760188805033101362fc875f0ec2013203cc051006601a404980390002016c01a80070bf21d7c3b08079111e0136026862a80f302dc04e8051006601a404980390002016c01a80070bf2061c03c8772816f01a401c80510002016c01a87610e36271204ec06900a2000402d8717006901e60198069012600e4028800100b600d400382e305ca0c543ac875f0ec21c6c5a38aed07662cdc1b083a71082210c6d88079160a09d41418b19168a08643468b5505f901e610b8657102e0bf2003c2d900b6000c3af876117c22ffc60381850b9e00c435b809d0be60ecc017800700be223c4488bfd1c3e201c5e188631816089438b87730c82301436d86850f5a11842c784ba80b7000c0f081e717c100d60008051007200cc034809300061d7c3b0803517e2301c1d985f900ba3da46e087a9111a1ac401740358002014401c803300061d7c3b085f3006a01747b480791b82002444683b30d6e38cc3d486db17dd00d602885f3000200e4034803300061d942b1855d0ebe2f845ff80310d6e00bc44788931c3e3c744318035044a027402d8bcb01862dfc0cb80b71809030e00b8069173600cc1d98bff000200e41a5855d014e042c50288e7141605346e3804902d102760018be1006217cc35b802f0faa224a03cc5f31ed23704446875f0ec200bc026c6b11e0d000600b809d00a200e4019806901260c54001875916d22d845b88b5f16a60ecc0c385f90d6e173c0ed802f1e12223c4468b671c02387c6e0889d014a2d6403c80c50166029c07c80070002019c0cc886316ba0d8c11284e516ea030c0de824d024e092414781510db60fdc5b785b9200a23840268b64824f1d643b08b2d164a1dfc34883a70ee6210437682fc81870d8c0038187036e0b9414a80c31f261a52061c6430c82030a07cc00316be076c2fc802f111e387c06280a71122201c4468dc116d23da416c8bc316ea3cb45ae83b30aba1d7c3b087a91d82163c2cc84bb0a4a118419a82831f8903160018b5f0eca158c2ae875f16ae00dc0cb886316de089405bc6db032a1a02052c25100c609aa04ec3510dd205d2028c051188e00cc0348c0300720ecc0018bed02263b04358858f1e922db4085805d1926349c3e8403980a2000c1a5835300722fb4623809d1e922db4209810b1852) (ReplayFast.packedGroup 6 0x120a005c017001501a600b8fac80cf005c0b74065802e0532031c0171fcd018600b869c80bf005c7ad405d802e05c202dc01705d5014e00b80ee80a3005c22d404d802e3dca025c0171b3900f600b870a806b005c3334033802e1c12018c0171c2500be00b88e0805b005c75d4029802e394a006c0170b89001e00b8028800b1e9c10440018066000401a8005000e00347d880390c3a000c2b1834b06a21d841a9802d005e139440f85250616184424f88a10422023427a82cd09e60134567806515aa2b4c20f8723189d00be016835106a60c2434c802f09e600c46278411186100c601884111e7900c62798f28805f00b41a8835306121a646c1402d86a63a2430e807709e6011c1a88e730612360c3b0802f005a028a017c7e50e6500b63af87610f4e0a1c760400d800e001401a861d000200cc00185630ec60d2c1a8855d06a605dc0ba800d04223c9411e816b005a39b4143827b050200bc1858d89072e3ec424d402f80060d4c1a582cd06a205dc07087590ebe1d8454d8a9914ae29a450f8a79152e290c1b6838d052a055c3478124805b139418588a0801b000401a8007007228ca003c097000200bc016800d006600d400280071d0a34746c1400780060d4c1a582cd000e1d8c1a8875f1f621c3c27985a9006207547d581748063000c1a88ed703a600c45f1874317e900c60188c1316d230d46128bbb00be09ba018c0311822308c5b38bb902160182018c0311cba2dd2018c5f7006204fa017c001006a001400684f706a23b5c0e98d82805b00cc0008035000a001c04b8fb11d1100360198001000a001c13282631b75001e1a988bb0a460d4430c881f061a07ac0f6875f0ec209ec13e87a8800b00d40008765001a062c0038ed508f200140254007800e00340c58035000200cc001802f17d63054613804b094200f43e78ed509ca2f54016809716d500f60018beb007e30540f285cf0ebe380470f8ac31e56066402985e518aa3a8432e865f007a3112017c00d006a0004017804b8ec61d842b088af1da900f63728b42805f00d40008003005e1d345f1402f801a001c01a80010066062c25080970e9a171c6078b63007e079c017803d0db61b943678c191826306c23185f31be500f601f802f0b8e1d7c5a18f87183617cc3a38d251be6307444785e51c3e306432f8f2a805f1ac47c38c1b0d661d1c60c85e51839001e0008035001a001c37d8478800f062c0038c151ec2307420a84a10bd6303a003c74d007a00bc0c5800317d631640f2804b1eae3a9430c84a1091e179462b8c550be61acc3208051113e387c0cb9023000d01460388697049207cc0e7404b802e062c3b287630bd6171430b8ed4807b062c210840d0832316461b8107184d00be0c58b6b16e6102420a8b67020e2d92006c0350c3a0004019800306aa0d2c1a9803900ce0844017807f0096014401e805d16be2dac5b9841516ca17ac27e800d01020b345ad8b6f16ae091c02d405d80060d542b1834b0aba0d4c2b0842108322fac62c8c270bd613f40068081059a2ef462a82471712016e15482291589014660a842116c5012e5b08421180100f6001835306961bec167861d042200e41a8803d16be2dac155840900ca2d9c272830916ba0b74567403d80060d4c1a586fb059e00e4210840d17d630dc01880530bfe01443fe84e51b8221bc5ea402f806a1874000800300ce084401c803300c601a435886db0dca1b3c01e85c9009630545f18b6317f2304c60d81ef005e0174719829309fa2e744478b81181e380470f804915f9012e01e85630aba012c3a684fd188a309c240805a80d300cc3af87610f4e00d430e80010006019c108803915d2018c3af8aeb0eca15742cc84c515c6196401e867f037617943a74063806a1874000800300ce084401c8068805f17e4017888d1cf637042e78063014a3da460d82df05ba091463b8bd909ca30f201cc00300d600e45f1406b800607940ef8be080d30d2c1a982cd15a201ac0264067806a0004001834b0aba1d7c1a9856100ce3a1411e82cd00d23b52035c7630aba1d7c2b0870f0bd61402034cee10a01019e0008479006900e60f281db17f100d601980350dc200e4106863a80a730541558c5880a30d4c1a8830b182a30040298c5a807300d401986e1000200e4028863a80cb2dd40018b5f16c60d441a98b610616014e0eb8e2480a301445b58b630dc2000c3b1834b06a21d7c1a981f500ca2dcc8178509059a182430584fd06163dc4029406596d61d2c5b1405196c6376c0d681f516e6070c7b1873f16e900e601a80330dc200043b2875f1bb607540fa8051047e044c0e181ad05023d8c01c8065183a302463e8c4d18d60b7c0858a071412196c4ff4065835a0194001835306960b3c0338c1f189e0aac08589e080cf00c439f8bf91826042c4568bcd1bee22d4608406580062f8c5f9873f17e9014601a80330002376c0fa81d5000601445f5806900ca019c5f9406980062f845f1835506a20d4c20e8417081600245f28be70922123c2f0806f038e2e641398bf106162fd412882df131d019e0018be100ba2f8c2b1855d0ac2043c5f285e100ce374441387df17e9019e0018be117c60d441a9806f038e0c2c5fa82df134d014601a80330002376c0fa81d500620144032806700de01e40358c1f00d2302a035c03100ce))))) (q (q (q (ReplayFast.packedGroup 6 0x5160c98ce2824f0e4c6f3855d1dfe044e0ec896a804b0a1414385b10b8606241d7836f004a252c499893b016e1c3c0c981650272337a012c0b9004a23fc10a838d0eba06e467540258ace15cc77f89d28037061409f8927007224140d1857b0036044c0e3401b920a0d8401c854300360e640ca892d122e16e40c585c3031e1cbc0db84ec8037245c1b0801b004a05544808f4b125a383414588f911ae06cc0cc41138dca166201cc921007204fc493404f899e000201cc113009e00e446c813f024e05ec478837d02e21ea2093c04f0072236409f85bf0b6238344c8812706fa035433f89a9031a19642b780b307d605c44db41278072054c46c41138072236408981cf034624fc1b68e0d028a1a2c093414581ba070c093c4fb016e26a2089c13f009e03542d885bf0cfe0bcc08986591221044e2d885c30e1e044c6d241159186232441287cb0fdd021618f8361057a39bc19f830e809f0ba401cc8d9027e16fc2d8803907620dcc1b886811c1a013c46080dd0926021410484b9028a3662042c5751171013e1b8801500420dcc06b836f0b6216fc3408085009e0822042c5b10b8602dc387813919e233bc32d8114809f16fc2dc86af0b621a040a28da102fa06f201cc13f0b7e16e42d883931c1a06fc6f386af000200e4340828d0ac6157446c801502ee05d40278ed31f2a04e45c6865b02d9013e0c58015003606240108f7d0986035c0938fdb09362b04214842704220cac71640398726379c00085bf0b7238340df86af11b204fc2d88225050200e44b889590d1e013c634867f0482130c5c781091895013e0f483f90ac619646fa8965185a130c24d8c4b010a013a01cce0d0726379c0df82810002158c2ae85bf0b721abc09f818b03d600e4101820f03ae196435a8217139e1a3c4cb42178ac61574261849b09020214623420f8b7e16c40c581890cfe090426184830936021421487f683d70ecc0ec41d783d630140eb8c1883cf132477941d9831600546f38c0d03ce05d40ec89f516f1080e0f48c1b03ae301a0ffc31f0245043e22b8f4b0742043c0949006831b06340c4837d048d07f61ce816083f7160c3bd41f98a8e1662034c1a500d107de26d8d1283e715ac3808753109107be1c0829c80270f8423a846f1d19003e009800f02a905be2c68b38825315f40b740178b0a005a04cc4110131042e3c9810a8087010c4fa406f825201ba083c39f020d06c61c781b083db160c33c41eb80062fba0f4c00317e1079e0018bf683730da41534187830e06e20f2ced70df1078e3ae867083c30d8c3b541df80060ada0eec36b045900a61ba83950051026e26c8545013500a63cb80290201076e3c9812c81031e540404185830a24120e3c877034506fe0c6818f0ec20e541ab41618ebe40f209fc13f11b1057632787af103104fe0df8129073204fc0ae81db135a06fc09481c713320584467839d074226444db81af136235d40ee41c785e606fa0b0c82302c21bec09f81db037e04a40ef81c71a8620620e3c13f02ba076c4d681bf0252193c0e341df82ba269414a81bf1a0e04840ee80d512f20d8c18c82b283bb0a8c0ae89a5027e26b40df83810b0e062c01089a91f3212bc13c86750506264440c86e512ba0cbc18c864a82c306fc1c0858700421dec0ee900b02c107760df858707021dec327813f02ba076c4d68129038f26c425c839d0742071a0edc13f030903c638d80f083a30c5c14a8b48839f09dc0c088e2838f26dc4c889b1032f162c286413f804215e40df8381027e12243cf812d1ee904fe0df8129073a04fc1d181bf070204a42df85b90b86071c0b883990d5e06cc3988921125a23e40cb868f1b52355c3b88ff50661071e09f83a3038e06fa0e4c5471901071e599828e827f04fc3d18904827f06fc1c081c7027e37c20e3c1bf02ba04a41ce85a283530b241984139835204e20e1c9b113221a3c4db41bf82a605763af815c827f1e7c09f41bd926e2534347895483770c8c27641b7862a0c2a0d9c31b120106b626687e4835302e405d897e834723c40bd88d883331f2c45941978e3624020cac7991eb9061646c81811235060e3ae82150d1e19c20b8c7610742379a0b7c4d11f1905b632c897e828b05f40a2416b8f4a345a0b2c70112a105761c983751bcd02de2bb80b682b72314464881b0f9608bc1a083a682a724140bd88f0829b04f4708414592a2196c49a413f802a0084244812d01b504e649a80bd128904a63af83811bcd049e00a802101ae3c5c06d41258f5e380a08ac9770e022622089c8ff0e02249a087c6db0e19042e332878f068e0d3c701855b0c99041e351879081ff0fb479840f987263b5c5a58ed90ebe0dd463687a3076a0b0404740ef8742230402d84571bb103161ce808a81870d6c384402980521e3205bc4c50b39029e1b9857b028202740b440a582ee3b5c02640a18e521c94006409d969601dc76c406b8b0619e43af8d1309b6115c24f8ef5013a01ac274877a813b115c24f8ef500d6116204dc3ed0a61025e22b8fde8127124c06e40918f3a0e543c6408d8c9e04a2045c177001605d2040c5790f1a00a43c7407f8e020c7c63c40798d521a9c0064077814e0124005407182ee0d1c0b5406f8af20e040b481411b3e05dc0ba80a7001500a63078e030c8a00a2035c6450c22003200bc3d701a2) (ReplayFast.packedGroup 6 0x9dc13c868b1cb62ab2144c4e31a25077e32c846c80530dc41da82810606387474980291c5a077c16a427d88ae15dc0008565042e138c0698e1a84f71e7405b42798d1e09de32c84b1110e1aec19e83391b7109d622b84e7013d09ce1cd826f8f321c320ecc5dd03b109ae1bc826083ff2a9c0ff89eb04d30604544426785e629b2052c37d07420292058c45f01610996068820e84c7383452d41ff954e27ac0be81e91445039e6998fdd0c6a17742ef85e10bc634d469b8d2f1a1a196438080e683971c040ff407b991e072c03d8e6684c315ec0a081690092097e1cc87370309051e2c3814684bb377c3df408186fe0202128c583010e115c33e85651c863eba126c4b31f9d08a633a875f010e115c2638e431599020e114808302fa236a041c0831239042e34d810a84773e1426c823b08f5025e1ed83dd00f2085c02e80971f09092e1f684570986126a124c7b1041105e60258178848b130c7d142419bae074207fc4d901fe115c70780771cc1032e06580d1000d070e2ef85dd03dd00c62c0814f009600c40e1407189b216040b9817700e2012c1a88f02847f0854093423d802e002e076800a82533d4422b84c70ec6000409480350a8a0f4c1f8423b893214da083c1070f6108be3e9880a845b13840a5812f1c5d08a647981e9120e020c48e818111b508661cc8fbe842f085c68941bf870206fa10bc4dd00b508462bf8014841f00c47744205870207e61cc80a483d30dcc0dfc393014906f60da82ee81df3d2c6f88d0700ee2302041c0ef120e020c49781b98aea1e742ce8e5b0367124c76c4083837206f40df80831696029c09e8949036637ec4688e0d1f9a24e20dfc0830b1a029c4a441b9837206f60778906837306f40ab8083169604f40dc857301f224a20dec083123106e63ae83bd077616342ab81b28107150c04141138aee134c2cc40838106029c07788e5010615ec2cc84cd01de027c4d581e7010615ec00085991366044c4da8df11b3e07e4064804b0915044e0778e0d132615ec2b781b919da044c1ac897b133605040b48135019204bc025806282270d9c0dc408381de241c46d809f0332044c3ec89231252020c489411391b6027c08981e71286251c3ec894f037a193c32c8c6d12a506f625583b7077611ac41488a90aa506662bc87a30b35044e2b3859b01de044c3d189410ae226aa089c19912a615c44e540ef837a044c0f481c701de027c0df892e838f150c04f41bd8226244c0de81e700021ac407783a3013e02dc22b87a909ce341a0dec1c701de044c4898923125e134c1c387e5037a2462101c79f10ed03be0778113122507a64a3817b11d503be0f381eb01de054a0eccfdd0c6503be0f381eb038e0764312883b0aee1d841db83b9013e131422b81e90d5203bc10184b71ab621746bc420391be139c0688e0883d7230424c89d483b320ec49141c783ce243207bc4570aee3d9407b8f6d02ca1aac253852b000215920dec53f0379044e0e3892303b2044a062c37d0ff203240b480cf018907660f581d9125d07ae1018f5d03d5080e0e38799124507ae0e3892283b3150c0dfc539037e24620e3c1c703d2079c0ec8943095207ac4ab8e0d12721a3c31286bd114e36bc3c18fc3127a36244a441eb83d623020ecc1c700de0e840ec892e83f3367c6838df107021d7c813801f02da3e640318d1908be38aa0ecc1c700de0e740f381f911f601bc1cc81e703b107e625484b111d1076648182f30d1e0c6c3c188d311ae1f1c3e586bd116618941ad899c838f24a40f383b7077619642b783611406071c462883703b211aa0f5c7950126342a0f4c17b11b5076625488e883af151c0fc859f0af21ea20e7c57b06fa1fe403b8168838f0d842b781b883870f646cd41bf870e06f61de83b90e3218fc2c6901283730edc1dd84b10cb208145014083876e0eec2588082836f15e43d1859c83670ef41dc87190a35068e2bb8e14833315cc2b78946831f196475b40838cb2020a0c6c6750f2620620c5c3891115062618d831914cd0616032817482e315ac17c87be8017115c2c2805b02320d441a58175001605a208cc1190ac905b61c08b1682cb131477a4153898a1fa2014c3030665005600a802880ef005403b406b802a01aa03cc01500f1028600a80a081df005407740c5802a0312045c0150115020600a8080813b005404e40a5802a0292053c015014d002e00a800a80cb00540324063802a018a030c01500c1017e00a805e80bb005402e413f802a3eca02dc01500b5014e00a805280a30054028404d802a0132025c015009500f600a803c806b005401a4033802a00ca018c015006100be00a802e801b00540064007802a001a09cc17b142d049e1c68dbe82271334766409593a23d7201cc215200500961908ef68043196c6da401b8d42354a00ac0210072006c142802507620eb436d80151bce15742b1800102523e6200ac039004a1b9436d86cf00361e6c1d683b10dc20ecc14288d90b7200542e1802101ae379c2ae8563000212147ed81390e5e0252012c01b00720a1c46c802502fa23c41c9837303b223da012c03900360a142df85b90b62170c01288751305009600d839300720a1c012837310ee044a012c01b00723fe4496803900360a1400a802101ae04fc46c827f050e0624093836f004a256449b898d0172)) (q (ReplayFast.packedGroup 6 0x4841668841108636bc411828b03a22a9c0588a6e803f29243af8a8b02a22a7c74a89ed070205b46f88d9f0b0e341c05e801f204e036c09080a90156066c40c82070c9e1bec3f68a6f1ef23fdc7d28cf502061b746a8419b82e6346c7cb4151953e066c10e89ed04122abc75589ed0962054455882cf04a903ee2b7865904f203ec1f542cf8c4e0b3c7bb41518f2e2acc3478281075a28e46f088a71b5e3f0c3c1815102e90b3e1b3836d14de0bcc512421d9c1a2abc54f8a490cba066c52e89ed041212c405e8ced15621e5c10e8ab283373a544f6812b833604aa166c8b306760d6c53780b1025e2a9c0a680628337066c10442cb8e32296a15ac719144509f61798a2a84c7182439a863882a32a9c0a88a7e843f1234290421d8a1a15341f541d78992075a0d3ca2b034b05ec4f940c7895212c44f34025804a031a0cec26314a904e652a813913bd02fe05f80bd0176285205fc9d9017e27720a3c1b514f50406706827c81d30e847a58ed71f7103063d081470702161c3af8393162a03a4815816d1f3237c41998e6701523f02056c37100a20c9c761408f86e201441938e5480cb0e8476b8f4b11821d841ba810118e202b40474051833a1d841bb8f79043a0e6c14d821f034e069402880651f0a030423d41f986fa07e211bc75f0b0e367c0d48d06846b0bcc0c4414b93ba0604520407186ba0d6c4fe401d9c1a01c415a801d00e207a404980330586024c15f82cb057100ce1ca817502963b643b083750f2e31c4080878d015a1c943948357046e08d4019828c859715a41b5865f0ede33b446289d9103602fc41642c99ff20b2200ec01d00e20ad64f4817d05690b1618a81bc803b00741624179956a27bc6768a4a803b01c40f482c102f2162c04982bf003a0b26513817d13dd0b1e1b68304803b12b400e417982f20b1603881e9058708cc4ef425d961a276a0fbca1902fa27820bcc07104ba1e841c981bf1b120a14008828702f207dc15f42c1945605f44f941f7858205f458680bd03ee286a160c9d913c6276c05f81f6857f27740be8a1484bb01c40498d8903d2097215dc2f314e9097615c825d149e33b44f942b9945205f44f8425d84ba05f46768a1484bb278c12e89dc856f162c0718780856b07a451042b38f4e0ed2154c6131f550a7e32c865d149907de0da8ce683bf12b425789ee801b115c00640ff8a8a03fa0c2c56f03bd056e1cc818482171d8c0fb40f1871203c2050c35d02b500f61c28383161d00ce3c9810b06f60aa401985590eea19b401e80a1053d097612e880a855f2a1c25789e485530dec0198776845f285c530818f14bd01c63c38d890552060411780931b3e05b403842ad86ba22ca117c09313be278c4ee89e913e20c6c1b0822e855327943c3809314820aa413e8d9f00e10aa63c3818102da290413eca8714aa33b454742638636294a11dc1510e5a08ea0bccc8f02f1058e1c7816282f3392c7f48178846705f450b41799c963ef40bc400d898600347d1422d8ac63f6c00042258ab23dba0cbc4b9032d086e6c489e283fb086c0fe41c188ae131c24d402d80b600b2066c4570936378c03c402d805a0334003419b81de1ec20c4c1c103120c7c53240c18182066a0e0c18914ed01361be804c83370a6c189400d8cf619ac006402d805a001a0a7cd2d0132066c6ad404b8192012a09ac05b09c208ca016c02d1ba5012e067804a80a70e740bb81750296014a082c3210c4e0702049c093020a0df4079804c820b2d3c03840b1845a04d4031805b029e012c01680b08127383404982810f0d039e34782631165024e049878681bb14d41a1818a8127362476c839301c2323c0ba813d04fa0a1404989e313b6277c18e81b501ce3d7c06e87110d160bd2073c9db13de189c4f1831d044a1e5c4f883b301cd024e6c483931db203840ba813d04fa0a14647817d161a285c50d8a27036a12e408283b3012634f2082c17d161a289c31384b91b12286c18e83931a6234cc31d84430872111c7ee8c9b0c6a04142ef8ce5013a141213ec27d050a0aa213ec17d161a285c5158a1b0e3609f43df42a993e6278c4ed89df13de06d4153c68f0a3a06ba150c4b10a1909a6048858700de1d7c1c98e4f1b3e06a6765813e80df09a4048806f0f760ba2037c9eb00de2a240bd8a2280df0244134837f13d6341c077826115121ccc244806f01aa2aa454e8a5b14fa2ab4258868f0f061c6c18d88d30f8e1aec35e864f0c4a07bc54981a90992353a14ec3ef16750a4e22b875f16a101be1ce806e84d309a44f5406188ae1bc4030426984d22a9a128c0d304a109f60da831d1f8e234204bc7611a2613740fb83a1012d099e42682399dde21ea118c23104720d5a131c33d024d024655581ff13d600a40488a9d02f6288c04f854904e902462b7817b1446098c52380c50122072c133426399da098a062c57b018909d622b8577000209d408c81691a2a032c0798ede830f115c2bb811904ea3b5c0658d148107020c0c3427781c20f52048c38507062afc588837d04c100a67068a8903fe00a40b589eb14b62a741428ced148d00a64f581ff1512296c55482770aee029c5118ed900522ab434784cf1526024425b8885148d024613e809e80532d2c76c80750726396c3ce809111721a2c30784a5110a00a4523427794b627ac54e8ed901c2) (ReplayFast.packedGroup 6 0x193c0cb40fb8b16279400e8a8700de15a4257853d01c63f3202fc05f135d039e32d819680bf09f402f809b0039017e1c982f301220e342c589d914520ad431f80c70ad6234446a8dfb107e164c25284af097228845138175027a146402f80e681bf158c1114059851629da020c56d02b2010400e817d0f0e27ac4f989e90b1201644f88e871f9a235441f859301be077a02cc1590f0e0e340be89eb0b120db418289ef00b20a1415f404182b2163c020817d0f0e27cc4f7839306de0e3434781af02ee234c070882100720afc140825d054e06d412c89e304260a6c1938161056503c608681e481373d4400084c301fe026a020c159098e01040be878713e60e4c0ba813d025202447438fcd11a237ec02f816f01cf0f8c0e040418452010206dc53d0e320ada067c7611ea1032608f8133023a180202fc69f08ae042c02f803507b61162063c53d1445031606380c480c31d7c1284055897212bc55040418b060dec09690192016015403080411dc9031e179817e818b06044f040bd852a0d8c42180bd10460ac205ec75b1082210c17e8db1044d02ee32782bc816333144658409196d02ae193829b162618d47478609036102a61bd812480cf0e1c152403d873638d426082a90f21007e00f803d00ce3b642ba87e5039212340008e2a81131d7c2bc81b7043e0662033c1ab01f202440448aa1154606e4552858d1db203840538a211c1a29643478fc3024e233c46982151b62208452283650f12095c53586fb0502019c51a8327028d022607c8091011227bc55a856f03722adc0538a27017602a438c8b4b027a3b641b68e0d14be3f3446788d10fea36c4415815f06ca1e240908a710df60a04086806714760b1454040898aea03e405880a70112024405580fb169604f42c68e0d142e08bc16580bb117a23144388837030a155428b85390a7e320452b40ab8b1a383405540898122163470689f109622984044868f0f720a7c46987c71bc20a0451e40b1814e06e455c8a2b0cb20db450188c50f8e154c0f38a9a8157276416389de811327c41508a6081030db41b58a1480c70d9c1b68a18807b007c01e806301022a1c4f284cd0aea3bcc141859d150a28c405186e1095602243148cc4810329043dd806480b3016431f4063807a007c03189e902f628840ca8aa504062a8c04081ad153902061b082f30e1229aa031c063010206540d380ab035a01ba055c38706c218fc4678db1101602ac058817b03760a0c50940b183760a0c4ed40ab942a05ec4ee40638102065417980ab070e0bcc2b783610aea133470686f30fca14e4037863f0e32233c46b807f1b621f2c5288063116607e40c440ab8ade0d8453a831f109223243e588b31c1a298a040c195010202c43dd80aa81630bcc0d6806f0406030c53940819572080c0d340638ade202c4248a3e80971c6c53e403d803e0ba40258aa1150e27a40bd8a21150e15ec3fc80c514b20df41308a7b02d20324067808b07422a9401e80628097007c174804b151a020454889e50962383452a868f016201bc6c48a770f06234c3e386bd0c4a075c54240b195220e34546868f096218fc46987c70d7a18940f38a8481032a344608f4b0742073c0408a1d151e196405e818e8097007c17480db009627bc55b817b144e15ec06287f906fa05a452f80cf04c22a0418d80c7155202c4538835b052a22cc0788840818f0c6c276833b06b638440808a7080973834073806f0096045c09c404b9c1a36243d5812f0d1e012c0b6806386361e0c46b87cb11a62084468882b0e3622cc19e833b200609dc176404b9b1215ec3fc80b10096033c0c4833102e605d40318351023204d424684970a8e031c6a6412f834e045e3fc837d0096033c098806281cf38340738a63027215ec3fc837d019e09840b48a53033a13b419d835b1c222944080c13d025e018a073c385020218fc2c688d70f96045c0a880e7063605b64f1814d82f6286a073c3850c7e235c3e5858d09da039c19d835f01c2286c0a6817282a308d41c2863f11ae1f2c2c684ed01ce0cec1ad80e102e604f470882f314c9045e347839902ee05d407081cf01ce049c1d2831f04260c14055875f06fe3de44f0817b1431040670681a70ff20df4130810106b60aea080ca830e3a0c6c285873313e612c41c288b3108636c45018ab902a21324080853f022d05466a78b0916160cc208bc1010c4a13b41d38a83108a1c745804101953622ac27640db803e0ba44608f4b039e036c4f7817b144d036e4608f4b039e0e8404080ab06c2196450180bd918a1f1c2a981e71cd902ae514817b13e102a63b381791c1a297a032c10113c901367068a54803f054400f8285009a2ac454f8a49015627b2026c01f0726054413f8a5d13da2a7c3d08285149200cc5598175027a05dc0708215050e28e41ba83b5062a0304008804d14fe06d438d825b031500ce0198064809b292405e8a3906ea0e4c1da8d89064e2a9c0328a6f039a2acc0c987191f02338200fca9f003e2ac42b78e95009a2a2c53f83831562072c138404d93da15bc6c48aa7009a2acc05580a9149101361cc89ed11823b5c055804d149102ae6768eaa81532a2c1c3836109da18fc0e583151f42233c5378db1053616843c2401f9516054400f86751d2a06346cf8d0703de2acc37d820514fe3e9408b81fd14ba))) (q (q (ReplayFast.packedGroup 6 0x1dc7a540058efa001206cce0d010503466d98eb6818f15d426784c502a6129c03185a90b6503162bb87f08183020c038823f010d02fe06a8e94817b020418f807d01570bcc74a401f85e6395a008c011003d00160088004814b004410440a180221caa049c011204102260088fec810f0044524408380222972040c011151501fe0088b3480fb00445374079802229fa038c011156501ae0088aae80cb0044512405d80222ac202dc011152901560088a3880a700444f6405181f22d2c0448ed8808b151c0d1401782ee368c045400b9d9215ec22b800b00020a242738e6902d2034410b8ede8017115c2bd8017001605cc76f8f3100fa34640b44043823203641a3885700b501060e78f4a807315ec79b403589d63eba018c35b01fd00be008824880570e0c01340298cb602846808100804f0d9c1d381230a9e02f2010cfe10ed900760958011802206041d18787004e09a400e802113be014c032885104c90086008818107461e1c0138269003a26bc4f08d8913c60c5c0498071029600844f98215055a21040c181e313de1a2c01a40279c1a00440c0802f0042030c4f940119c1a009c0be89df02b200bc01082c1002203ec0b8821b005100460138159057238340ac878706ea05f4083802f00561e845bb8285050e00444f482bf039a097405f8144805705f44ef802102b20b044f781af11a620843478787072600ac7bd8038805705643c3837500420b040be856d012627ac06d84a500aa160c33e806300d5009e02080271c1a00bc0108a2b142e1d9c0b880fb022e286a013ce0d03d229540138043055e035425280510b1627940a58103096a08540938a850d16115c11e8d52804f014401780410ece010c013802b0062162c022402780a2162c020856b0ece024c013809080872954020802f06ce014402180d5008227940a580e71519010e2c58041150e29541828a8c8083017403f804300820ae402e807f008601042c78e5716ee09fc1ba87a11442041c017828500220afc05f8287161a07340a2404180f201046ba801d150e09a42c580210ad212bc11b839900b2235441f80e90b25010e02182b900f307a4547404380fe01740408e0d144e285c0d7868f032e234c32787c700f209340218a1e80f31a3c25c80790182036a040c1bf00fe01743c3804d151a00842c7815d032d01fe4ec89f1037e279201cc9ef0072277202ec02100ba28aa03cc01d144501960758220806b131c3f483f50069018e3f8804307ba018a01ac1c1098e161422b822d20220fcc2b280cb09be00d2031c001042d01760108051072608dc55c405180422a42018c12904d1008601080dc805701940a54021804203bc015402d810e1c0c1bf81ed07421d840638d1300c2085c03c802d00ba01f42da402b80560294010c0210f0d00ae028856b0042163c3c3814b1e962304031818119ee0c7c46487cb055a277c06280eb0e2201fc01580311d0d018e010814b0f0e014403284570b0a0e8476b856b00421d842b281190196059c26c88a300de120c2c484a5004d01460108a8f030227c2010ce0d004100ae4f8854103e500861088020801b115c08584c3053a0032010c1e90042024c164802b097202ac0488589005e05f408a402b859200bc01089f101263a1c015828104b900ae67b8701020900860f482c3005e0ae416480e300c602ac15f8081017e00ac0be84b91442008404184570d16189450f84c31fb602442c4811480570204059802b117a08543ad89d913d2055c12789e31b1202440288f7f13cd045e6c48090822b009c51440858e02021202ac055003d000e0018230818f15f40634107854600ba080c35b0229004e21b801280a3162402840ff84820e0c59e40518a76014207dd00f19ed019e1ad831700cd03a629e8a8881c70a8c06e402186d6008206ece0d005d031e26e8094818b041c7af404b80962ab2060c56d0ad2288205ac4071b01016602c8a9080ab077c02a89e8815715ac2b68a2881530dbc0b140958ec2381a01ac0351ea5020e3e1802a8103085411c802a80bf0dec0ed40518ad600ac259847c805f00bc52889df05e608ca021c457048900be01781f7018a00bc0f48a6680832ddc060403d8c9e18f201bc71d00bd00be02083a1135e0dbc04a802f01263d2c76b8281027a00dc4f58e8713b627bc3138043007a278a021c71d063a06f44178754806f230407083a105023b5c7a58093012a0dbc179817d04ba031c5138a230c4e00dc50d803d864e0144056808f007a02ac27b804303a61fca01bc71d063a017c2a84033863a1d5a017c041012a26bc01988c11e96038407682f3005e02a44f789f113b227744f1802b0eb602040ab8215071222f446188c5103a0bf43e2881b0ef2094c14c829705b6077443d82e3006e02d404186210dfe1d42054c041135e025401988c11e9603b401782f3015205f451440a99182038404a836f0ad6020415f817d042a21fc5138a1b144212e4015865b117a23146da881d10361f1c345818b03ba1afc58681910c4a0cb4074824b143d00be1b78327005e0a340d0813b1d850236007821680bf204440e831d01b9010602080c500be02a41c9808d046e28aa046c0a900be162c0df89d9011a00745108a230ad212bc7e680c701c502365bb8a27011a065a054c05f0b1e28744f28a910b0e03ec6ba8a8d0152) (ReplayFast.packedGroup 6 0x1a00ac5e10bba177c31786310036005400c801f818a004200cc5df0bba006200ac5970f4e1ebc1ba80148037006c00b8ecd003717742ef862f00331e9c05887ae802f1314008401583f61352009c0110bc218bc009806b0bba12940624013802218c408f8053094a17842ee80c4801b322c0838c86801700340058119022e32a2006cd45194e048c6a4400b994a03f46a340079b1a35ec40f8d08800b00141d0801108ae407c003800f1ff209bc350801b2076131c04080e3010607040798615070a014c1fb801f00fa02ec7d1400780221ac40678003000e00bc029400780221ac41d087610aee131468980d71dae133c0f580330216025c06681d91fb201a2002c761002201742bb84571c56000c54780030ec20044003819f13e205ec00240079d2a017c02e4005801628a2001c00500a601ec0014005802202dc3d280039696004400981ff08ae003c001875f0b060054038858d0726383404181771dae376434780e101da001c03080c08007004c02e805303fe003c1c981e91c1a0194041817706da15cc0708017010e00341408055000600140318019117a231c01b87c900f2057c09080ac80331d840f4806500221e2437d808f01190016002805280070e4c007805300ba07a40328e0d0106005c043828100aa0dc40bb80ed01c23b5c0598109003216341c6868f1b7a10b4109864f0006091a00cc00f0022018c31380d10c9e15f4021400d80fa003c029805d03d201940418017010e0294006877d0f4d00362b9801100c61d8438082171a26025c0064017817203fa006c00d01a603e408f803d1f5d004e009804f0021004e00884570aee004c1c981e4802700441c780b7098a06dc2bb859911723b640a48e0d027e344c14480331c36034c02b80c6801f0044035800f00c609ec0098a271cea27ba009c00f00c601d47a583a1151a01ac00880ef0072035455a8a7114960c7c380802b150205240658e09024202143278035002d003e4f7806b0022003c5468e75144e004c554804504e9004e00880d5149601ac06180f514e20c6c1358a80801f0044035809f00d6003c5408d890022133c000806b00a22ad455480a7144e00442bb84571c1a139c52f80f1071a40c4538400f80d600440e3838b05b201ac0538a2700a22ad42b9836d07263b5c5a58ed913de00442bb8aa9001e00640aa80212062022c08e811b0df629c428384cf01920dbc1ed870700023c8c0788013062a11cc05a80da80c7040c008807100c609d4515406380c60694548410383ce01c207fc21504cd018e038801102d62adc4f980a71456014455c8ed9098a027c07f811f01f2018c32780d081ff152403840df996603fc65f40d99ad635fc0828cca81af027c00840a999a6363c0868d8480973b140254089811206ac0294089835601ee094807b06ce0a8c0088b77050a0a1c02a8ff900e2021c0c984c701b2021c10a838d00aa04440048109020608ac03c88151b1236bc31f809080f701f41b78011050a09fc143807b071e0a6c054832701be1b9436d812508b101ee03d828503d20e4c0ba80e301ad01ee03e80d9002209fc14380550256022403c807b036a04b437284d10dc6049a096c12d076634f40848ce6825b34c40848ce48257115c05486e50db638da081c2150212040c1158cdd031504a60088b7700b9049e07d8d40824b0a6c2fd8ebf1d8503a60748e50804f105c01341238832009a08fc4b7004d04662098026822f10440134115881a009a086c407004d041e2028026820b1004013410187fe009a07fc3fb004d03f620f802681f718a401340f98c4a009a031c57d00c503d61ae84ec803b07a400e4017826e005a06ec7990f15035e00c800f01ad027641e8323063a29da04cc4530132009a034c44f00d2009a02dc76700b5017e0298767003a016e358820500bd00a600e8e56804f009c0148e6c8067138c112402980b6038c0288091004e287c0088a9902d6027c54b8539005222c445e83650f123adc4268a690df6193c521809d050204345198a7904f60374019402980a2038c0488daf00521e747068a9b1f9a295a078c39309de03c203fc0a500a5009e0f4802700fe09d4008404188ae1314356885302a6127c07a8528805302dc008402780b6009c02081950051010601383a31cda03bc02d803914d21c0454c4029804e230402d83a31cda010401c8dc901de2a5c5348a99148600a40f040279b8e2a6c02d80270ebe0044005c4c50015010e04b8d38804f009c53c8d89070e0e8c179806f0c7e372402d88d704c21f2c1ac83a6804f0e8c73682f314d20e0c18d80111532035438080271485002e764857b030e115c021800a813b15dc04e84f51a71037638c871d165902d61d982f68127038c04840759e9601d4460405f80d6014c02e803180222ddc040803100be02fc0498071010e0d7427680e303fd00c60088b77010201f403c8673016a01940f786fb201a00c205ac01116ee05ec04040af815e139a058c3751065026604c80b50162037465c40eb8002344a074c5ad0401039e2668ecf1dfd038e04d801081bb02d42028cce816b0264058841b080632ea058c41f083a02d204cc0b1119610842058d7880d303740a7809901f9000e034800281bb053c06e841307f632ea06eccb1080e357a06dc55b0b3901de121816e80730de40a080391182)) (q (ReplayFast.packedGroup 5 0x10c03a40258dc21b2c03d401580b6005403340238046043407e8c3880472db40838b66803701b4032401780e6004e7ec8044801b056c12f8012801700340058cfd021a33fa005c00d010603f467d4003811a0084051800b00a200840f580028017000c0718021008618ec01f80530d9201f401182628007038c00180e300de020400b808d0042028c29c80110016013418a8025013a0a6c1cc817510be021400d803904d9021604680210146038c03480e90109002e008861d01f203ec0078a31007205ec00582f314250136031858d0eaa22c46d787e11f9a0132040c01701c6008429c89eb0006018c4ed89e506461f9c07d829080a301a401a8080802f038c00b806f00a20242046c01109c60084075408b9a260042043c037002100360068c88804f009c65f80fd1afd021606c80df023204346b04083822a041c64440078c16001a040c0811b0e358c0918cc08103020408081151969020666b81051ae5002e012800a80ff3ba4057820e802f1c6403140138026005a020c041002d01f606e801680f7039c00b405180a2005a03cc273002d01d6379801680e3044c00b406b81ee005a033c153002d01960b2801680c3068c00b405f8f76005a02ec8cd002d016e05b801680af3b3400b40559902005a029c5bb002d013e3f2801680933bcc00b40459c36005a021c575002d00fe3cc8016807b1e9400b403989a6005a01bc4c5002d00d62cb8016806315ec00b402f8aee005a015c09f002d00a6014802b1996045c66a402b824604646c840299ae232cc07e8d6a804f041c08a8cca8043152400b401d899a005a00dc0170a920002003c63b000e18ca00bc053003e006c00b8031000a01c403c8081015601f403380928037004401480198136000a00bc019002e08ec00140178032005c00d8e948033006400e401f81c6000a00ec063010202f46c4806f002202fc07a80868037007402940199b12000a00bc00500b63a5200accf9000e216a005c3370015004e2bb8142800f004c003862f002e01fa009c0070c5e01fc2f085dd003d001e2ee85e1000e004c2cb801e8027001c00b8ecd000f17842ee85df000e004c2af84590021004e317863109aa15f4317863109aa001c00a85e10bba177c0098457090e00042828049072a06a2003c0070c5e18c400c857d09a900663178631000e135400a80950032147c2a54019802a00641ca87910366001a00cc62f0025001e317800700271ec40e18e94800f001c00a87970c5e17842ee828120020282003c3a30bc6004c004820b0bc217742ef86310b5207546a58d691b2a00fc15585ff100220c410681f5198e34ec082802701ca) (q (ReplayFast.packedGroup 4 0x14840f24003803a006c0088009000600e40128a7700aa00040184003802200940048a771c7a04f401c85390086008c02f80910006007402a8a8f143a2a44005816f10e636c41b287891d6e299c37d864f06520b5c0064009803a013c00880710a720154004807900c6017c048800b004d00c61cc8ed71c7a05dc0a480cb00fd009e10c80268013002401d80250299002600e803100a6038c0258008807700944f1802300c6000c14389e500be3624048839902ea04f400e8057009214e4005802780ee1f9a012c089004a0074008810f00c61c6c027800980be0044087806300e214e402a809100121f9c2c688d11bf6145426b80ea804b0b6402f80230022018c02a80710e36000429c80430122002402c858d11a237ec28a84d71a25008e00e8064803700f402e4003803a000c02b4013810e01a4008804500363f62005c011001300241f1801d1dea01b479180470025002600483e3004900261f1801d013201a427a800b09e6013400181d509c6008c033811516d2344c0e2800900761ff46e0873b0e92009c6538ccd03e200fc6e78c9e80cf008c1f1801d013201a42718c470115008e1f1801d013201a427180230115019601f805c80ab0044010807080a3008402a404d8152013408a81071991013665e80fd1af9010e00e804e8073) (ReplayFast.packedGroup 3 0x2200bc01b8051003e00440008e0d001600b40024001803e000c006800101f2364c0048011005e01ac149800a8007004400a8003000d0036001800e8003047c000400b80060a3a004c0030f510006008802b0042000c01b8009074600040358d13051200cc5848044801300240108061001300ac00180090032003402d87a9141a026c4f58719006a1d7c0058e3c801b00ac00c8003004200dc22b876109ce0a2468984ef1a7e11640208b088017000c005800d002e001c25386150051003600a801280170f742718471001900264f28b4b072600bc22b80370056002402480008013)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32729 : (runProg 6 (evenMask 217) (s32729,get4 s32729 0) p32729).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1.H1 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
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
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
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
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [12] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [54, 63] [12] 0 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [58, 63] [12] 0 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h12 h16 h60 h64 h72 h76 h79 h80 h88 h103 h106 h124
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u109 (R u103 (R u79 Z2423 79) 103) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s32729 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3493,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u88 Z1028 88),(R Z4813 u72 72),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1822,Z6424,Z1822,Z1822⟩,(R u49 Z2589 49)⟩,⟨⟨Z139,Z3763,Z139,Z139⟩,⟨(R u88 Z1238 88),(R (R Z4998 u12 12) u76 76),(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z1971,(R Z6709 u64 64),Z1971,Z1971⟩,Z2782⟩,⟨⟨Z360,(R (R Z4074 u12 12) u76 76),Z360,Z360⟩,⟨Z1395,Z5449,Z1395,Z1395⟩,⟨(R u106 Z2184 106),Z7285,(R u106 Z2184 106),(R u106 Z2184 106)⟩,(R u60 Z2959 60)⟩,⟨⟨(R u16 Z797 16),Z4336,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u93 Z1536 93),Z6060,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 (R u106 Z2362 106) 109),Z7776,(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,(R Z3232 u64 64)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3540,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u93 Z1082 93),(R (R Z4912 u12 12) u76 76),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1838,(R Z6532 u64 64),Z1838,Z1838⟩,(R u60 Z2639 60)⟩,⟨⟨(R (R Z192 u72 72) u76 76),Z3823,(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨Z1304,(R (R Z5025 u12 12) u76 76),Z1304,Z1304⟩,⟨(R (R u103 Z2028 103) u111 111),Z6811,(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,(R u103 Z2821 103)⟩,⟨⟨Z459,(R (R Z4106 u12 12) u76 76),Z459,Z459⟩,⟨(R u60 Z1428 60),Z5588,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2219,Z7541,Z2219,Z2219⟩,Z3015⟩,⟨⟨Z923,Z4448,Z923,Z923⟩,⟨(R u93 (R u79 Z1595 79) 93),Z6136,(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u49 Z2490 49),(R Z7845 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3305⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3614,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u88 Z1137 88),(R (R Z4955 u12 12) u76 76),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1860,Z6596,Z1860,Z1860⟩,(R u49 Z2682 49)⟩,⟨⟨Z268,Z3875,Z268,Z268⟩,⟨Z1345,Z5143,Z1345,Z1345⟩,⟨(R Z2055 u39 39),(R Z6855 u64 64),(R Z2055 u39 39),(R Z2055 u39 39)⟩,Z2867⟩,⟨⟨(R (R Z534 u12 12) u15 15),Z4147,(R (R Z534 u12 12) u15 15),(R (R Z534 u12 12) u15 15)⟩,⟨(R u29 Z1474 29),Z5759,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u60 Z2259 60),(R Z7622 u64 64),(R u60 Z2259 60),(R u60 Z2259 60)⟩,(R u60 Z3060 60)⟩,⟨⟨Z960,Z4582,Z960,Z960⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6216,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2518 113),Z3328⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3651,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u88 Z1179 88),(R (R Z4977 u12 12) u76 76),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1924,Z6660,Z1924,Z1924⟩,Z2755⟩,⟨⟨Z300,(R Z3986 u72 72),Z300,Z300⟩,⟨Z1370,Z5362,Z1370,Z1370⟩,⟨(R u109 Z2122 109),Z6957,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u88 Z2884 88)⟩,⟨⟨Z714,Z4276,Z714,Z714⟩,⟨(R u29 Z1504 29),Z5980,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2323 109),Z7739,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z999,(R (R (R Z4738 u12 12) u72 72) u76 76),Z999,Z999⟩,⟨Z1761,Z6352,Z1761,Z1761⟩,(R u113 Z2551 113),Z3382⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3500,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u88 Z1032 88),(R Z4847 u72 72),(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z1826,Z6440,Z1826,Z1826⟩,(R u113 Z2603 113)⟩,⟨⟨Z160,Z3773,Z160,Z160⟩,⟨(R u88 (R Z1248 u72 72) 88),(R (R Z5006 u12 12) u76 76),(R u88 (R Z1248 u72 72) 88),(R u88 (R Z1248 u72 72) 88)⟩,⟨Z1976,Z6756,Z1976,Z1976⟩,Z2786⟩,⟨⟨(R u16 Z368 16),(R (R Z4080 u12 12) u76 76),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1407,Z5499,Z1407,Z1407⟩,⟨(R u106 Z2188 106),Z7372,(R u106 Z2188 106),(R u106 Z2188 106)⟩,(R u106 Z2989 106)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4362,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1564 29),Z6076,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2383 45),Z7789,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3242⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3572,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1114,(R (R Z4919 u12 12) u76 76),Z1114,Z1114⟩,⟨Z1848,Z6548,Z1848,Z1848⟩,(R u60 Z2648 60)⟩,⟨⟨(R u65 Z226 65),Z3827,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1321,(R (R Z5043 u12 12) u76 76),Z1321,Z1321⟩,⟨Z2042,Z6833,Z2042,Z2042⟩,(R u103 Z2830 103)⟩,⟨⟨(R (R Z482 u12 12) u42 42),(R (R Z4115 u12 12) u76 76),(R (R Z482 u12 12) u42 42),(R (R Z482 u12 12) u42 42)⟩,⟨Z1441,Z5666,Z1441,Z1441⟩,⟨Z2229,(R Z7545 u64 64),Z2229,Z2229⟩,Z3042⟩,⟨⟨Z929,Z4518,Z929,Z929⟩,⟨(R u88 Z1637 88),Z6152,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u113 Z2506 113),(R Z7851 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R Z3312 u124 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3620,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1148,(R (R Z4961 u12 12) u76 76),Z1148,Z1148⟩,⟨Z1864,Z6612,Z1864,Z1864⟩,(R u113 Z2714 113)⟩,⟨⟨Z281,Z3879,Z281,Z281⟩,⟨Z1349,Z5328,Z1349,Z1349⟩,⟨(R u103 Z2061 103),Z6860,(R u103 Z2061 103),(R u103 Z2061 103)⟩,Z2872⟩,⟨⟨(R u79 Z550 79),Z4167,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u93 Z1485 93),Z5807,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u106 Z2279 106),Z7706,(R u106 Z2279 106),(R u106 Z2279 106)⟩,(R u60 Z3067 60)⟩,⟨⟨Z972,Z4608,Z972,Z972⟩,⟨(R Z1733 u42 42),(R Z6232 u64 64),(R Z1733 u42 42),(R Z1733 u42 42)⟩,(R u49 Z2523 49),Z3337⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3689,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u88 Z1184 88),(R (R Z4981 u12 12) u76 76),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1943,Z6676,Z1943,Z1943⟩,Z2764⟩,⟨⟨(R (R Z325 u15 15) u39 39),(R Z4011 u72 72),(R (R Z325 u15 15) u39 39),(R (R Z325 u15 15) u39 39)⟩,⟨Z1381,Z5378,Z1381,Z1381⟩,⟨(R u106 Z2170 106),Z6984,(R u106 Z2170 106),(R u106 Z2170 106)⟩,Z2893⟩,⟨⟨(R (R Z720 u77 77) u80 80),Z4292,(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R u29 Z1508 29),Z6000,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2331 45),Z7743,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R Z3179 u64 64)⟩,⟨⟨Z1009,(R (R (R Z4742 u12 12) u72 72) u76 76),Z1009,Z1009⟩,⟨Z1789,Z6372,Z1789,Z1789⟩,(R u113 Z2555 113),Z3413⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3506,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1039,(R Z4871 u72 72),Z1039,Z1039⟩,⟨Z1830,Z6500,Z1830,Z1830⟩,(R u113 Z2613 113)⟩,⟨⟨(R Z165 u12 12),Z3795,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u88 (R Z1252 u72 72) 88),(R (R Z5011 u12 12) u76 76),(R u88 (R Z1252 u72 72) 88),(R u88 (R Z1252 u72 72) 88)⟩,⟨(R u103 Z2010 103),Z6793,(R u103 Z2010 103),(R u103 Z2010 103)⟩,Z2802⟩,⟨⟨(R u1 Z420 1),(R (R Z4086 u12 12) u76 76),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1411,Z5526,Z1411,Z1411⟩,⟨Z2198,Z7494,Z2198,Z2198⟩,Z2999⟩,⟨⟨Z883,Z4378,Z883,Z883⟩,⟨(R u93 Z1581 93),Z6092,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u16 Z2453 16),Z7806,(R u16 Z2453 16),(R u16 Z2453 16)⟩,(R Z3263 u111 111)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3585,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u88 Z1122 88),(R (R Z4941 u12 12) u76 76),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1852,Z6564,Z1852,Z1852⟩,Z2670⟩,⟨⟨(R Z244 u77 77),Z3858,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1329,(R (R Z5049 u12 12) u76 76),Z1329,Z1329⟩,⟨Z2046,Z6842,Z2046,Z2046⟩,Z2840⟩,⟨⟨(R u106 Z492 106),(R (R Z4120 u12 12) u76 76),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R (R Z1462 u76 76) u124 124),Z5700,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R Z2237 u111 111),Z7580,(R Z2237 u111 111),(R Z2237 u111 111)⟩,(R Z3047 u124 124)⟩,⟨⟨Z933,Z4538,Z933,Z933⟩,⟨(R u88 Z1647 88),Z6180,(R u88 Z1647 88),(R u88 Z1647 88)⟩,(R u113 Z2510 113),(R Z3316 u124 124)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3637,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1167,(R (R Z4966 u12 12) u76 76),Z1167,Z1167⟩,⟨Z1868,(R Z6628 u64 64),Z1868,Z1868⟩,Z2736⟩,⟨⟨Z291,Z3883,Z291,Z291⟩,⟨Z1356,Z5342,Z1356,Z1356⟩,⟨Z2068,(R Z6868 u64 64),Z2068,Z2068⟩,(R u88 Z2876 88)⟩,⟨⟨(R u79 Z557 79),Z4182,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u93 Z1492 93),Z5868,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2303 45),(R Z7711 u64 64),(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨Z986,Z4696,Z986,Z986⟩,⟨(R Z1737 u42 42),Z6260,(R Z1737 u42 42),(R Z1737 u42 42)⟩,(R u49 Z2527 49),Z3353⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3716,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1193,(R (R Z4987 u12 12) u76 76),Z1193,Z1193⟩,⟨Z1956,Z6684,Z1956,Z1956⟩,Z2773⟩,⟨⟨(R u79 Z343 79),(R (R Z4050 u12 12) u76 76),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1385,Z5385,Z1385,Z1385⟩,⟨(R u106 Z2175 106),(R Z7035 u64 64),(R u106 Z2175 106),(R u106 Z2175 106)⟩,(R u113 Z2927 113)⟩,⟨⟨(R (R u79 (R Z771 u77 77) 79) u80 80),Z4310,(R (R u79 (R Z771 u77 77) 79) u80 80),(R (R u79 (R Z771 u77 77) 79) u80 80)⟩,⟨(R u93 Z1528 93),Z6016,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2338 45),Z7757,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3195⟩,⟨⟨(R u88 Z1020 88),(R (R (R Z4749 u12 12) u72 72) u76 76),(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z1799,Z6388,Z1799,Z1799⟩,Z2575,Z3427⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3530,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u29 Z1057 29),(R (R Z4908 u12 12) u76 76),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1834,Z6516,Z1834,Z1834⟩,(R u113 Z2617 113)⟩,⟨⟨(R (R Z188 u72 72) u76 76),Z3813,(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨(R u29 Z1267 29),(R (R Z5019 u12 12) u76 76),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u103 Z2022 103),Z6800,(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R Z2813 u39 39)⟩,⟨⟨(R u65 Z441 65),(R (R Z4099 u12 12) u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u60 Z1417 60),Z5550,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2214,Z7523,Z2214,Z2214⟩,(R u60 Z3005 60)⟩,⟨⟨Z907,Z4426,Z907,Z907⟩,⟨(R u93 (R u79 Z1591 79) 93),Z6116,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R (R Z2483 u80 80) u111 111),(R Z7811 u64 64),(R (R Z2483 u80 80) u111 111),(R (R Z2483 u80 80) u111 111)⟩,Z3298⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3593,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 Z1132 88),(R (R Z4947 u12 12) u76 76),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1856,Z6580,Z1856,Z1856⟩,(R Z2678 u124 124)⟩,⟨⟨Z261,Z3866,Z261,Z261⟩,⟨Z1336,(R (R Z5056 u12 12) u76 76),Z1336,Z1336⟩,⟨Z2050,Z6849,Z2050,Z2050⟩,Z2852⟩,⟨⟨(R u106 Z504 106),Z4135,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u29 Z1468 29),Z5720,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2242,Z7597,Z2242,Z2242⟩,Z3051⟩,⟨⟨Z954,Z4553,Z954,Z954⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6200,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2514 113),Z3320⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3644,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1172 u24 24),(R (R Z4970 u12 12) u76 76),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u109 Z1905 109),Z6644,(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2748⟩,⟨⟨(R Z295 u72 72),(R (R (R Z3974 u12 12) u72 72) u76 76),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1360,Z5354,Z1360,Z1360⟩,⟨(R u109 (R u106 Z2110 106) 109),Z6876,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,Z2880⟩,⟨⟨Z671,Z4258,Z671,Z671⟩,⟨Z1500,Z5960,Z1500,Z1500⟩,⟨(R u109 Z2314 109),(R Z7729 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3105⟩,⟨⟨Z992,(R (R (R Z4733 u12 12) u72 72) u76 76),Z992,Z992⟩,⟨(R u106 Z1753 106),Z6280,(R u106 Z1753 106),(R u106 Z1753 106)⟩,(R u49 Z2531 49),Z3373⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3737,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 Z1231 88),(R (R Z4992 u12 12) u76 76),(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨Z1963,(R Z6697 u64 64),Z1963,Z1963⟩,Z2777⟩,⟨⟨Z354,(R (R Z4066 u12 12) u76 76),Z354,Z354⟩,⟨Z1391,Z5407,Z1391,Z1391⟩,⟨(R u106 Z2179 106),Z7207,(R u106 Z2179 106),(R u106 Z2179 106)⟩,Z2942⟩,⟨⟨(R (R u79 (R Z776 u77 77) 79) u111 111),Z4326,(R (R u79 (R Z776 u77 77) 79) u111 111),(R (R u79 (R Z776 u77 77) 79) u111 111)⟩,⟨(R u93 Z1532 93),(R Z6028 u64 64),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2358 109),Z7770,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3208⟩,⟨⟨Z1024,(R Z4790 u72 72),Z1024,Z1024⟩,⟨Z1818,Z6408,Z1818,Z1818⟩,(R u49 Z2579 49),Z3456⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3495,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1029,(R Z4827 u72 72),Z1029,Z1029⟩,⟨Z1823,Z6428,Z1823,Z1823⟩,(R u49 Z2590 49)⟩,⟨⟨Z141,Z3765,Z141,Z141⟩,⟨(R u88 Z1240 88),(R (R Z5001 u12 12) u76 76),(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨Z1972,(R Z6712 u64 64),Z1972,Z1972⟩,Z2783⟩,⟨⟨(R u16 Z362 16),(R (R Z4075 u12 12) u76 76),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1396,Z5464,Z1396,Z1396⟩,⟨(R u106 Z2185 106),(R Z7291 u64 64),(R u106 Z2185 106),(R u106 Z2185 106)⟩,(R u106 Z2978 106)⟩,⟨⟨(R u16 (R (R Z802 u12 12) u15 15) 16),Z4350,(R u16 (R (R Z802 u12 12) u15 15) 16),(R u16 (R (R Z802 u12 12) u15 15) 16)⟩,⟨(R u29 Z1554 29),Z6064,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2363 109),(R Z7781 u64 64),(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R Z3233 u64 64)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3564,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1091,(R (R Z4915 u12 12) u76 76),Z1091,Z1091⟩,⟨Z1845,Z6536,Z1845,Z1845⟩,(R u60 Z2642 60)⟩,⟨⟨(R (R Z193 u72 72) u76 76),Z3824,(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨Z1307,(R (R Z5027 u12 12) u76 76),Z1307,Z1307⟩,⟨(R (R u103 Z2029 103) u111 111),Z6812,(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,Z2822⟩,⟨⟨Z465,(R (R Z4107 u12 12) u76 76),Z465,Z465⟩,⟨(R u60 Z1431 60),Z5620,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2223,Z7542,Z2223,Z2223⟩,Z3018⟩,⟨⟨Z924,Z4468,Z924,Z924⟩,⟨Z1606,Z6140,Z1606,Z1606⟩,⟨(R u49 Z2493 49),Z7846,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3306⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3615,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1138,(R (R Z4956 u12 12) u76 76),Z1138,Z1138⟩,⟨Z1861,(R Z6600 u64 64),Z1861,Z1861⟩,(R u49 Z2694 49)⟩,⟨⟨Z269,Z3876,Z269,Z269⟩,⟨Z1346,Z5152,Z1346,Z1346⟩,⟨(R u103 Z2057 103),Z6856,(R u103 Z2057 103),(R u103 Z2057 103)⟩,Z2868⟩,⟨⟨(R Z536 u12 12),Z4151,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1477 29),Z5784,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u106 Z2269 106),Z7625,(R u106 Z2269 106),(R u106 Z2269 106)⟩,(R u60 Z3061 60)⟩,⟨⟨Z962,Z4584,Z962,Z962⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6220,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2519 113),Z3331⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3672,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u88 Z1180 88),(R (R Z4978 u12 12) u76 76),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1936,Z6664,Z1936,Z1936⟩,Z2757⟩,⟨⟨(R Z321 u15 15),(R Z4006 u72 72),(R Z321 u15 15),(R Z321 u15 15)⟩,⟨Z1375,Z5373,Z1375,Z1375⟩,⟨(R u106 Z2164 106),(R Z6958 u64 64),(R u106 Z2164 106),(R u106 Z2164 106)⟩,(R u88 Z2885 88)⟩,⟨⟨Z715,Z4277,Z715,Z715⟩,⟨(R u29 Z1505 29),Z5988,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2325 109),(R Z7740 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z1003,(R (R (R Z4739 u12 12) u72 72) u76 76),Z1003,Z1003⟩,⟨Z1765,Z6360,Z1765,Z1765⟩,(R u113 Z2552 113),Z3385⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3501,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u88 Z1033 88),(R Z4849 u72 72),(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z1827,Z6444,Z1827,Z1827⟩,(R u113 Z2604 113)⟩,⟨⟨(R Z162 u12 12),Z3774,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u88 Z1249 88),(R (R Z5007 u12 12) u76 76),(R u88 Z1249 88),(R u88 Z1249 88)⟩,⟨(R u103 Z2004 103),Z6758,(R u103 Z2004 103),(R u103 Z2004 103)⟩,Z2787⟩,⟨⟨(R u16 Z371 16),(R (R Z4082 u12 12) u76 76),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1408,Z5501,Z1408,Z1408⟩,⟨Z2189,Z7390,Z2189,Z2189⟩,Z2990⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4364,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1566 29),Z6080,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2385 45),Z7797,(R u45 Z2385 45),(R u45 Z2385 45)⟩,(R Z3258 u111 111)⟩⟩,⟨⟨⟨Z35,Z3575,Z35,Z35⟩,⟨(R Z1116 u24 24),(R (R Z4920 u12 12) u76 76),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1849,Z6552,Z1849,Z1849⟩,Z2651⟩,⟨⟨(R u65 Z227 65),Z3829,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1322,(R (R Z5045 u12 12) u76 76),Z1322,Z1322⟩,⟨Z2043,Z6839,Z2043,Z2043⟩,(R u103 Z2832 103)⟩,⟨⟨(R (R Z483 u12 12) u42 42),(R (R Z4116 u12 12) u76 76),(R (R Z483 u12 12) u42 42),(R (R Z483 u12 12) u42 42)⟩,⟨Z1444,Z5670,Z1444,Z1444⟩,⟨Z2230,Z7546,Z2230,Z2230⟩,Z3043⟩,⟨⟨Z930,Z4519,Z930,Z930⟩,⟨Z1639,Z6156,Z1639,Z1639⟩,(R u113 Z2507 113),(R Z3313 u124 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3632,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1160,(R (R Z4962 u12 12) u76 76),Z1160,Z1160⟩,⟨Z1865,Z6616,Z1865,Z1865⟩,(R u113 Z2720 113)⟩,⟨⟨Z282,Z3880,Z282,Z282⟩,⟨Z1353,Z5330,Z1353,Z1353⟩,⟨(R u103 Z2062 103),Z6861,(R u103 Z2062 103),(R u103 Z2062 103)⟩,(R u88 Z2873 88)⟩,⟨⟨(R u79 Z551 79),Z4170,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u93 Z1488 93),Z5809,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R Z2293 u76 76) u124 124),Z7707,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,(R u60 Z3068 60)⟩,⟨⟨Z983,Z4615,Z983,Z983⟩,⟨(R Z1734 u42 42),Z6244,(R Z1734 u42 42),(R Z1734 u42 42)⟩,(R u49 Z2524 49),Z3339⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3690,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1186,(R (R Z4982 u12 12) u76 76),Z1186,Z1186⟩,⟨Z1945,Z6680,Z1945,Z1945⟩,Z2770⟩,⟨⟨(R u79 Z340 79),(R Z4015 u72 72),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1382,Z5380,Z1382,Z1382⟩,⟨(R u106 Z2171 106),(R Z6991 u64 64),(R u106 Z2171 106),(R u106 Z2171 106)⟩,(R u49 Z2895 49)⟩,⟨⟨(R (R Z721 u77 77) u80 80),Z4294,(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R u29 Z1509 29),Z6004,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2332 45),Z7746,(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R Z3180 u64 64)⟩,⟨⟨Z1013,(R (R (R Z4745 u12 12) u72 72) u76 76),Z1013,Z1013⟩,⟨(R Z1791 u39 39),Z6376,(R Z1791 u39 39),(R Z1791 u39 39)⟩,(R u113 Z2556 113),Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3512,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1042,(R (R Z4905 u12 12) u76 76),Z1042,Z1042⟩,⟨Z1831,Z6504,Z1831,Z1831⟩,(R u113 Z2614 113)⟩,⟨⟨(R Z166 u12 12),Z3799,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u88 (R Z1253 u72 72) 88),(R (R Z5015 u12 12) u76 76),(R u88 (R Z1253 u72 72) 88),(R u88 (R Z1253 u72 72) 88)⟩,⟨(R u103 Z2013 103),Z6795,(R u103 Z2013 103),(R u103 Z2013 103)⟩,(R Z2808 u39 39)⟩,⟨⟨Z429,(R (R Z4087 u12 12) u76 76),Z429,Z429⟩,⟨Z1412,Z5527,Z1412,Z1412⟩,⟨Z2209,Z7495,Z2209,Z2209⟩,(R u60 Z3000 60)⟩,⟨⟨Z894,Z4379,Z894,Z894⟩,⟨(R u93 (R u79 Z1582 79) 93),Z6096,(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R Z2456 u64 64),(R Z7807 u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3292⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3586,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 Z1124 88),(R (R Z4942 u12 12) u76 76),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1853,(R Z6568 u64 64),Z1853,Z1853⟩,(R Z2675 u124 124)⟩,⟨⟨Z247,Z3860,Z247,Z247⟩,⟨Z1330,(R (R Z5050 u12 12) u76 76),Z1330,Z1330⟩,⟨Z2047,Z6846,Z2047,Z2047⟩,Z2841⟩,⟨⟨(R u106 Z495 106),Z4126,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R (R Z1463 u76 76) u124 124),Z5701,(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨(R Z2238 u111 111),Z7582,(R Z2238 u111 111),(R Z2238 u111 111)⟩,(R Z3048 u124 124)⟩,⟨⟨Z934,Z4539,Z934,Z934⟩,⟨(R u88 Z1650 88),Z6184,(R u88 Z1650 88),(R u88 Z1650 88)⟩,(R u113 Z2511 113),Z3317⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3639,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1169 u24 24),(R (R Z4967 u12 12) u76 76),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1869,Z6632,Z1869,Z1869⟩,Z2737⟩,⟨⟨Z292,Z3884,Z292,Z292⟩,⟨Z1357,Z5346,Z1357,Z1357⟩,⟨Z2070,Z6871,Z2070,Z2070⟩,Z2877⟩,⟨⟨Z558,Z4183,Z558,Z558⟩,⟨(R u93 Z1495 93),Z5874,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2305 45),Z7725,(R u45 Z2305 45),(R u45 Z2305 45)⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨Z988,Z4702,Z988,Z988⟩,⟨(R u106 Z1749 106),Z6264,(R u106 Z1749 106),(R u106 Z1749 106)⟩,(R u49 Z2528 49),Z3355⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3718,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1200,(R (R Z4989 u12 12) u76 76),Z1200,Z1200⟩,⟨Z1957,(R Z6688 u64 64),Z1957,Z1957⟩,Z2774⟩,⟨⟨(R u103 (R u79 Z344 79) 103),(R (R Z4051 u12 12) u76 76),(R u103 (R u79 Z344 79) 103),(R u103 (R u79 Z344 79) 103)⟩,⟨Z1388,Z5386,Z1388,Z1388⟩,⟨(R u106 Z2176 106),Z7087,(R u106 Z2176 106),(R u106 Z2176 106)⟩,(R u113 Z2928 113)⟩,⟨⟨(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111),Z4311,(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111),(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111)⟩,⟨(R u93 Z1529 93),Z6020,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2339 45),(R Z7758 u64 64),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3202⟩,⟨⟨(R u88 Z1021 88),(R (R (R Z4750 u12 12) u72 72) u76 76),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R u103 Z1808 103),Z6392,(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u49 Z2576 49),Z3451⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3531,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u93 Z1070 93),(R (R Z4909 u12 12) u76 76),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1835,Z6520,Z1835,Z1835⟩,Z2626⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3816,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u93 Z1281 93),(R (R Z5020 u12 12) u76 76),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R u103 Z2024 103) u111 111),Z6807,(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,Z2815⟩,⟨⟨(R u65 Z446 65),(R (R Z4102 u12 12) u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u60 Z1420 60),Z5554,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2215,Z7531,Z2215,Z2215⟩,(R u60 Z3006 60)⟩,⟨⟨Z908,Z4427,Z908,Z908⟩,⟨(R u93 Z1592 93),Z6120,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R (R Z2484 u80 80) u111 111),Z7825,(R (R Z2484 u80 80) u111 111),(R (R Z2484 u80 80) u111 111)⟩,Z3299⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3594,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 Z1133 88),(R (R Z4948 u12 12) u76 76),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1857,Z6584,Z1857,Z1857⟩,(R Z2679 u124 124)⟩,⟨⟨Z262,Z3868,Z262,Z262⟩,⟨Z1337,Z5075,Z1337,Z1337⟩,⟨(R Z2051 u39 39),Z6850,(R Z2051 u39 39),(R Z2051 u39 39)⟩,(R (R Z2864 u24 24) u64 64)⟩,⟨⟨(R u106 Z505 106),Z4138,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u29 Z1469 29),Z5743,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2247,Z7607,Z2247,Z2247⟩,(R u60 Z3054 60)⟩,⟨⟨Z957,Z4556,Z957,Z957⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6204,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2515 113),Z3325⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3645,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1173 u24 24),(R (R Z4973 u12 12) u76 76),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u109 Z1906 109),Z6648,(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2749⟩,⟨⟨(R Z296 u72 72),(R (R (R Z3975 u12 12) u72 72) u76 76),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1362,Z5357,Z1362,Z1362⟩,⟨(R u109 (R u106 Z2115 106) 109),Z6911,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,(R u88 Z2881 88)⟩,⟨⟨(R u16 Z682 16),Z4266,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u29 Z1501 29),Z5964,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2315 109),Z7733,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z993,(R (R (R Z4735 u12 12) u72 72) u76 76),Z993,Z993⟩,⟨(R u106 Z1755 106),Z6284,(R u106 Z1755 106),(R u106 Z1755 106)⟩,(R u49 Z2532 49),Z3375⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3756,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 Z1232 88),(R (R Z4993 u12 12) u76 76),(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨Z1967,(R Z6700 u64 64),Z1967,Z1967⟩,Z2779⟩,⟨⟨(R u16 Z355 16),(R (R Z4067 u12 12) u76 76),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1392,Z5417,Z1392,Z1392⟩,⟨(R u106 Z2180 106),Z7257,(R u106 Z2180 106),(R u106 Z2180 106)⟩,Z2946⟩,⟨⟨(R u16 Z791 16),Z4327,(R u16 Z791 16),(R u16 Z791 16)⟩,⟨(R u93 Z1533 93),Z6032,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2359 109),Z7771,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3209⟩,⟨⟨Z1025,(R Z4793 u72 72),Z1025,Z1025⟩,⟨Z1819,Z6412,Z1819,Z1819⟩,(R u49 Z2586 49),Z3471⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3496,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1030,(R Z4839 u72 72),Z1030,Z1030⟩,⟨Z1824,Z6432,Z1824,Z1824⟩,(R u49 Z2591 49)⟩,⟨⟨Z147,Z3767,Z147,Z147⟩,⟨(R u88 Z1242 88),(R (R Z5002 u12 12) u76 76),(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨Z1974,Z6720,Z1974,Z1974⟩,Z2784⟩,⟨⟨(R u16 Z364 16),(R (R Z4078 u12 12) u76 76),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1402,Z5472,Z1402,Z1402⟩,⟨(R u106 Z2186 106),Z7312,(R u106 Z2186 106),(R u106 Z2186 106)⟩,Z2979⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4352,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1555 29),Z6068,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2364 109),Z7784,(R u109 Z2364 109),(R u109 Z2364 109)⟩,(R Z3234 u64 64)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3566,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1095,(R (R Z4916 u12 12) u76 76),Z1095,Z1095⟩,⟨Z1846,Z6540,Z1846,Z1846⟩,(R u60 Z2645 60)⟩,⟨⟨(R u1 Z195 1),Z3825,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1309,(R (R Z5028 u12 12) u76 76),Z1309,Z1309⟩,⟨Z2030,Z6829,Z2030,Z2030⟩,(R u103 Z2823 103)⟩,⟨⟨(R Z480 u12 12),(R (R Z4108 u12 12) u76 76),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R Z1434 u12 12),Z5653,(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨Z2224,Z7543,Z2224,Z2224⟩,Z3037⟩,⟨⟨Z926,Z4470,Z926,Z926⟩,⟨(R u16 Z1618 16),Z6144,(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨(R u49 Z2494 49),(R Z7847 u64 64),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3310⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3616,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1140,(R (R Z4957 u12 12) u76 76),Z1140,Z1140⟩,⟨Z1862,Z6604,Z1862,Z1862⟩,(R u113 Z2708 113)⟩,⟨⟨Z270,Z3877,Z270,Z270⟩,⟨Z1347,Z5314,Z1347,Z1347⟩,⟨(R u103 Z2058 103),Z6857,(R u103 Z2058 103),(R u103 Z2058 103)⟩,(R u88 Z2870 88)⟩,⟨⟨(R (R Z537 u12 12) u15 15),Z4154,(R (R Z537 u12 12) u15 15),(R (R Z537 u12 12) u15 15)⟩,⟨(R u29 Z1483 29),Z5785,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u106 Z2270 106),Z7689,(R u106 Z2270 106),(R u106 Z2270 106)⟩,(R u60 Z3062 60)⟩,⟨⟨Z967,Z4587,Z967,Z967⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6224,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2521 113),Z3333⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3675,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u88 Z1181 88),(R (R Z4979 u12 12) u76 76),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1937,Z6668,Z1937,Z1937⟩,Z2762⟩,⟨⟨(R (R Z322 u15 15) u39 39),(R Z4007 u72 72),(R (R Z322 u15 15) u39 39),(R (R Z322 u15 15) u39 39)⟩,⟨Z1378,Z5376,Z1378,Z1378⟩,⟨(R u106 Z2165 106),Z6960,(R u106 Z2165 106),(R u106 Z2165 106)⟩,(R u88 Z2886 88)⟩,⟨⟨(R (R Z718 u77 77) u80 80),Z4278,(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R u29 Z1506 29),Z5992,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u111 111),Z7741,(R (R u109 (R Z2328 u77 77) 109) u111 111),(R (R u109 (R Z2328 u77 77) 109) u111 111)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z1004,(R (R (R Z4740 u12 12) u72 72) u76 76),Z1004,Z1004⟩,⟨(R Z1787 u39 39),Z6364,(R Z1787 u39 39),(R Z1787 u39 39)⟩,(R u113 Z2553 113),Z3386⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3503,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u88 Z1034 88),(R Z4858 u72 72),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1828,(R Z6448 u64 64),Z1828,Z1828⟩,(R u113 Z2605 113)⟩,⟨⟨(R Z163 u12 12),Z3793,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u88 (R Z1250 u72 72) 88),(R (R Z5008 u12 12) u76 76),(R u88 (R Z1250 u72 72) 88),(R u88 (R Z1250 u72 72) 88)⟩,⟨(R u103 Z2007 103),Z6766,(R u103 Z2007 103),(R u103 Z2007 103)⟩,Z2791⟩,⟨⟨Z406,(R (R Z4083 u12 12) u76 76),Z406,Z406⟩,⟨Z1409,Z5516,Z1409,Z1409⟩,⟨Z2191,Z7490,Z2191,Z2191⟩,(R u106 Z2991 106)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4370,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1568 29),Z6084,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2394 45),Z7798,(R u45 Z2394 45),(R u45 Z2394 45)⟩,(R Z3260 u111 111)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3577,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1117 u24 24),(R (R Z4939 u12 12) u76 76),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1850,Z6556,Z1850,Z1850⟩,Z2660⟩,⟨⟨(R u65 Z232 65),Z3830,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1323,(R (R Z5046 u12 12) u76 76),Z1323,Z1323⟩,⟨Z2044,Z6840,Z2044,Z2044⟩,(R u103 Z2833 103)⟩,⟨⟨(R (R Z485 u12 12) u42 42),(R (R Z4118 u12 12) u76 76),(R (R Z485 u12 12) u42 42),(R (R Z485 u12 12) u42 42)⟩,⟨Z1450,Z5671,Z1450,Z1450⟩,⟨Z2235,Z7559,Z2235,Z2235⟩,Z3044⟩,⟨⟨Z931,Z4534,Z931,Z931⟩,⟨(R u88 Z1641 88),Z6160,(R u88 Z1641 88),(R u88 Z1641 88)⟩,(R u113 Z2508 113),Z3314⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3633,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1161,(R (R Z4964 u12 12) u76 76),Z1161,Z1161⟩,⟨Z1866,Z6620,Z1866,Z1866⟩,Z2731⟩,⟨⟨Z283,Z3881,Z283,Z283⟩,⟨Z1354,Z5335,Z1354,Z1354⟩,⟨(R u103 Z2064 103),(R Z6862 u64 64),(R u103 Z2064 103),(R u103 Z2064 103)⟩,Z2874⟩,⟨⟨(R u79 Z555 79),Z4174,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u93 Z1489 93),Z5856,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2297 45),Z7708,(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R u60 Z3072 60)⟩,⟨⟨Z984,Z4616,Z984,Z984⟩,⟨Z1735,Z6252,Z1735,Z1735⟩,(R u49 Z2525 49),Z3351⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3691,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1187,(R (R Z4985 u12 12) u76 76),Z1187,Z1187⟩,⟨Z1948,Z6681,Z1948,Z1948⟩,Z2771⟩,⟨⟨(R u103 (R u79 Z341 79) 103),(R Z4016 u72 72),(R u103 (R u79 Z341 79) 103),(R u103 (R u79 Z341 79) 103)⟩,⟨Z1383,Z5381,Z1383,Z1383⟩,⟨(R u106 Z2173 106),Z7029,(R u106 Z2173 106),(R u106 Z2173 106)⟩,(R u49 Z2908 49)⟩,⟨⟨(R Z722 u77 77),Z4300,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u29 Z1510 29),Z6008,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2333 45),Z7748,(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u88 Z1016 88),(R (R (R Z4746 u12 12) u72 72) u76 76),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R u103 Z1796 103),Z6380,(R u103 Z1796 103),(R u103 Z1796 103)⟩,(R u113 Z2557 113),Z3422⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3527,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u29 Z1044 29),(R (R Z4906 u12 12) u76 76),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1832,Z6508,Z1832,Z1832⟩,(R u113 Z2615 113)⟩,⟨⟨(R Z167 u12 12),Z3800,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R u29 Z1255 29),(R (R Z5016 u12 12) u76 76),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2016 103),Z6798,(R u103 Z2016 103),(R u103 Z2016 103)⟩,Z2809⟩,⟨⟨(R u65 Z434 65),(R (R Z4088 u12 12) u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1413,Z5531,Z1413,Z1413⟩,⟨Z2210,Z7514,Z2210,Z2210⟩,(R u60 Z3002 60)⟩,⟨⟨Z904,Z4384,Z904,Z904⟩,⟨(R u93 Z1583 93),(R Z6100 u64 64),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2472,Z7809,Z2472,Z2472⟩,Z3293⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3589,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 Z1125 88),(R (R Z4943 u12 12) u76 76),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1854,Z6572,Z1854,Z1854⟩,(R Z2676 u124 124)⟩,⟨⟨Z255,Z3861,Z255,Z255⟩,⟨Z1331,(R (R Z5052 u12 12) u76 76),Z1331,Z1331⟩,⟨Z2048,(R Z6847 u64 64),Z2048,Z2048⟩,Z2843⟩,⟨⟨Z502,Z4130,Z502,Z502⟩,⟨(R (R Z1464 u76 76) u124 124),Z5712,(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨(R Z2240 u111 111),Z7583,(R Z2240 u111 111),(R Z2240 u111 111)⟩,(R Z3049 u124 124)⟩,⟨⟨Z941,Z4547,Z941,Z941⟩,⟨(R Z1655 u80 80),Z6192,(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u113 Z2512 113),Z3318⟩⟩,⟨⟨⟨Z87,Z3641,Z87,Z87⟩,⟨(R Z1170 u24 24),(R (R Z4968 u12 12) u76 76),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1870,Z6636,Z1870,Z1870⟩,Z2742⟩,⟨⟨Z293,Z3885,Z293,Z293⟩,⟨Z1358,Z5351,Z1358,Z1358⟩,⟨(R Z2082 u72 72),Z6872,(R Z2082 u72 72),(R Z2082 u72 72)⟩,Z2878⟩,⟨⟨(R Z562 u76 76),Z4186,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1497 93),Z5938,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2306 45),(R Z7726 u64 64),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨Z989,Z4704,Z989,Z989⟩,⟨Z1750,Z6268,Z1750,Z1750⟩,(R u49 Z2529 49),Z3357⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3719,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u88 Z1228 88),(R (R Z4990 u12 12) u76 76),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z1961,Z6692,Z1961,Z1961⟩,Z2775⟩,⟨⟨(R u103 Z345 103),(R (R Z4052 u12 12) u76 76),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1389,Z5388,Z1389,Z1389⟩,⟨(R u106 Z2177 106),(R Z7127 u64 64),(R u106 Z2177 106),(R u106 Z2177 106)⟩,(R u113 Z2933 113)⟩,⟨⟨(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111),Z4312,(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111),(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111)⟩,⟨(R u93 Z1530 93),Z6024,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 (R u106 Z2356 106) 109),Z7761,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,Z3206⟩,⟨⟨(R u88 Z1022 88),(R Z4752 u72 72),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R u103 Z1809 103),Z6396,(R u103 Z1809 103),(R u103 Z1809 103)⟩,(R u49 Z2577 49),Z3452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3536,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u93 Z1076 93),(R (R Z4910 u12 12) u76 76),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1836,Z6524,Z1836,Z1836⟩,Z2628⟩,⟨⟨(R Z190 u72 72),Z3818,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u93 Z1286 93),(R (R Z5023 u12 12) u76 76),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R u103 Z2025 103) u111 111),Z6809,(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,(R u103 Z2816 103)⟩,⟨⟨(R u65 Z447 65),(R (R Z4103 u12 12) u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u60 Z1422 60),Z5579,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2217,Z7539,Z2217,Z2217⟩,(R u60 Z3009 60)⟩,⟨⟨Z920,Z4431,Z920,Z920⟩,⟨(R u93 (R u79 Z1593 79) 93),Z6128,(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R (R Z2485 u80 80) u111 111),Z7835,(R (R Z2485 u80 80) u111 111),(R (R Z2485 u80 80) u111 111)⟩,Z3300⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3596,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 Z1134 88),(R (R Z4950 u12 12) u76 76),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1858,Z6588,Z1858,Z1858⟩,(R Z2680 u124 124)⟩,⟨⟨Z263,Z3873,Z263,Z263⟩,⟨Z1343,Z5079,Z1343,Z1343⟩,⟨(R Z2052 u39 39),Z6853,(R Z2052 u39 39),(R Z2052 u39 39)⟩,(R (R Z2865 u24 24) u64 64)⟩,⟨⟨Z512,Z4143,Z512,Z512⟩,⟨(R u29 Z1470 29),Z5746,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u60 Z2248 60),(R Z7611 u64 64),(R u60 Z2248 60),(R u60 Z2248 60)⟩,(R u60 Z3055 60)⟩,⟨⟨Z958,Z4574,Z958,Z958⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6208,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2516 113),Z3326⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3647,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 Z1175 88),(R (R Z4974 u12 12) u76 76),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z6652 u64 64),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,Z2750⟩,⟨⟨(R Z297 u72 72),(R (R (R Z3976 u12 12) u72 72) u76 76),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1368,Z5359,Z1368,Z1368⟩,⟨(R u109 (R u106 Z2116 106) 109),Z6951,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,(R u88 Z2882 88)⟩,⟨⟨Z688,Z4270,Z688,Z688⟩,⟨(R u29 Z1502 29),Z5968,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2316 109),Z7734,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z997,(R (R (R Z4736 u12 12) u72 72) u76 76),Z997,Z997⟩,⟨(R u106 Z1756 106),Z6288,(R u106 Z1756 106),(R u106 Z1756 106)⟩,(R u113 Z2549 113),Z3376⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3758,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 Z1234 88),(R (R Z4996 u12 12) u76 76),(R u88 Z1234 88),(R u88 Z1234 88)⟩,⟨Z1968,Z6704,Z1968,Z1968⟩,Z2780⟩,⟨⟨Z357,(R (R Z4068 u12 12) u76 76),Z357,Z357⟩,⟨Z1393,Z5426,Z1393,Z1393⟩,⟨(R u106 Z2182 106),Z7259,(R u106 Z2182 106),(R u106 Z2182 106)⟩,(R u60 Z2947 60)⟩,⟨⟨(R u16 Z792 16),Z4332,(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R u93 Z1534 93),Z6036,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 (R u106 Z2360 106) 109),Z7773,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,Z3211⟩,⟨⟨(R u88 Z1026 88),(R Z4800 u72 72),(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1820,Z6416,Z1820,Z1820⟩,(R u49 Z2587 49),Z3488⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3498,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1031,(R Z4845 u72 72),Z1031,Z1031⟩,⟨Z1825,Z6436,Z1825,Z1825⟩,(R u113 Z2602 113)⟩,⟨⟨Z153,Z3769,Z153,Z153⟩,⟨(R u88 Z1245 88),(R (R Z5003 u12 12) u76 76),(R u88 Z1245 88),(R u88 Z1245 88)⟩,⟨Z1975,Z6755,Z1975,Z1975⟩,Z2785⟩,⟨⟨Z366,(R (R Z4079 u12 12) u76 76),Z366,Z366⟩,⟨Z1406,Z5476,Z1406,Z1406⟩,⟨(R u106 Z2187 106),Z7323,(R u106 Z2187 106),(R u106 Z2187 106)⟩,(R u106 Z2982 106)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4356,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1557 29),Z6072,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2365 109),(R Z7786 u64 64),(R u109 Z2365 109),(R u109 Z2365 109)⟩,(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3568,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1102,(R (R Z4917 u12 12) u76 76),Z1102,Z1102⟩,⟨Z1847,Z6544,Z1847,Z1847⟩,(R u60 Z2646 60)⟩,⟨⟨(R u65 Z221 65),Z3826,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1310,(R (R Z5042 u12 12) u76 76),Z1310,Z1310⟩,⟨Z2041,Z6831,Z2041,Z2041⟩,(R u103 Z2827 103)⟩,⟨⟨(R (R Z481 u12 12) u42 42),(R (R Z4114 u12 12) u76 76),(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,⟨Z1440,Z5658,Z1440,Z1440⟩,⟨Z2225,Z7544,Z2225,Z2225⟩,Z3038⟩,⟨⟨Z927,Z4474,Z927,Z927⟩,⟨(R (R Z1628 u24 24) u64 64),Z6148,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u49 Z2505 49),(R Z7848 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R Z3311 u124 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3619,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1146,(R (R Z4960 u12 12) u76 76),Z1146,Z1146⟩,⟨Z1863,Z6608,Z1863,Z1863⟩,(R u113 Z2713 113)⟩,⟨⟨Z273,Z3878,Z273,Z273⟩,⟨Z1348,Z5317,Z1348,Z1348⟩,⟨(R u103 Z2059 103),Z6858,(R u103 Z2059 103),(R u103 Z2059 103)⟩,Z2871⟩,⟨⟨(R Z538 u15 15),Z4155,(R Z538 u15 15),(R Z538 u15 15)⟩,⟨(R u93 Z1484 93),Z5788,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2273,Z7691,Z2273,Z2273⟩,(R u60 Z3066 60)⟩,⟨⟨Z970,Z4588,Z970,Z970⟩,⟨Z1712,Z6228,Z1712,Z1712⟩,Z2522,Z3335⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3677,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u88 Z1182 88),(R (R Z4980 u12 12) u76 76),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1940,(R Z6672 u64 64),Z1940,Z1940⟩,Z2763⟩,⟨⟨(R Z323 u39 39),(R Z4010 u72 72),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1380,Z5377,Z1380,Z1380⟩,⟨(R u106 Z2166 106),(R Z6970 u64 64),(R u106 Z2166 106),(R u106 Z2166 106)⟩,Z2887⟩,⟨⟨(R (R Z719 u77 77) u80 80),Z4280,(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R u29 Z1507 29),Z5996,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2329,Z7742,Z2329,Z2329⟩,Z3158⟩,⟨⟨Z1005,(R (R (R Z4741 u12 12) u72 72) u76 76),Z1005,Z1005⟩,⟨(R Z1788 u39 39),Z6368,(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u113 Z2554 113),Z3405⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3505,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1035,(R Z4859 u72 72),Z1035,Z1035⟩,⟨Z1829,Z6496,Z1829,Z1829⟩,(R u113 Z2612 113)⟩,⟨⟨Z164,Z3794,Z164,Z164⟩,⟨(R u88 (R Z1251 u72 72) 88),(R (R Z5010 u12 12) u76 76),(R u88 (R Z1251 u72 72) 88),(R u88 (R Z1251 u72 72) 88)⟩,⟨(R u103 Z2009 103),Z6770,(R u103 Z2009 103),(R u103 Z2009 103)⟩,Z2796⟩,⟨⟨(R u1 Z408 1),(R (R Z4084 u12 12) u76 76),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1410,Z5523,Z1410,Z1410⟩,⟨Z2197,Z7493,Z2197,Z2197⟩,(R Z2994 u124 124)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4374,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1580 93),Z6088,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2435,Z7805,Z2435,Z2435⟩,(R Z3261 u111 111)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3579,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1119 u24 24),(R (R Z4940 u12 12) u76 76),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1851,Z6560,Z1851,Z1851⟩,Z2667⟩,⟨⟨(R u65 Z233 65),Z3854,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1327,(R (R Z5047 u12 12) u76 76),Z1327,Z1327⟩,⟨Z2045,Z6841,Z2045,Z2045⟩,Z2835⟩,⟨⟨Z491,(R (R Z4119 u12 12) u76 76),Z491,Z491⟩,⟨(R Z1461 u124 124),Z5675,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R Z2236 u111 111),Z7578,(R Z2236 u111 111),(R Z2236 u111 111)⟩,(R Z3046 u124 124)⟩,⟨⟨Z932,Z4536,Z932,Z932⟩,⟨(R u88 Z1643 88),(R Z6168 u64 64),(R u88 Z1643 88),(R u88 Z1643 88)⟩,(R u113 Z2509 113),(R Z3315 u124 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3635,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1165,(R (R Z4965 u12 12) u76 76),Z1165,Z1165⟩,⟨Z1867,Z6624,Z1867,Z1867⟩,Z2734⟩,⟨⟨Z290,Z3882,Z290,Z290⟩,⟨Z1355,Z5340,Z1355,Z1355⟩,⟨Z2067,Z6863,Z2067,Z2067⟩,(R u88 Z2875 88)⟩,⟨⟨(R u79 Z556 79),Z4175,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u93 Z1490 93),Z5864,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2301 45),Z7710,(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨Z985,Z4618,Z985,Z985⟩,⟨(R Z1736 u42 42),Z6256,(R Z1736 u42 42),(R Z1736 u42 42)⟩,(R u49 Z2526 49),Z3352⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3696,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1190,(R (R Z4986 u12 12) u76 76),Z1190,Z1190⟩,⟨Z1951,Z6683,Z1951,Z1951⟩,Z2772⟩,⟨⟨(R u103 Z342 103),(R Z4044 u72 72),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1384,Z5384,Z1384,Z1384⟩,⟨(R u106 Z2174 106),(R Z7030 u64 64),(R u106 Z2174 106),(R u106 Z2174 106)⟩,(R u113 Z2921 113)⟩,⟨⟨(R u79 Z767 79),Z4308,(R u79 Z767 79),(R u79 Z767 79)⟩,⟨(R u93 Z1527 93),Z6012,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2337 45),(R Z7753 u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R Z3182 u64 64)⟩,⟨⟨Z1018,(R (R (R Z4747 u12 12) u72 72) u76 76),Z1018,Z1018⟩,⟨(R u103 Z1797 103),Z6384,(R u103 Z1797 103),(R u103 Z1797 103)⟩,(R u113 Z2558 113),Z3424⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3528,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u29 Z1051 29),(R (R Z4907 u12 12) u76 76),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1833,Z6512,Z1833,Z1833⟩,(R u113 Z2616 113)⟩,⟨⟨Z177,Z3810,Z177,Z177⟩,⟨(R u29 Z1266 29),(R (R Z5017 u12 12) u76 76),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u103 Z2019 103),Z6799,(R u103 Z2019 103),(R u103 Z2019 103)⟩,(R Z2810 u39 39)⟩,⟨⟨(R u65 Z440 65),(R (R Z4098 u12 12) u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1414,Z5537,Z1414,Z1414⟩,⟨Z2212,Z7516,Z2212,Z2212⟩,(R u60 Z3003 60)⟩,⟨⟨Z906,Z4386,Z906,Z906⟩,⟨(R u93 Z1590 93),Z6104,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2478,Z7810,Z2478,Z2478⟩,Z3294⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3591,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1131,(R (R Z4946 u12 12) u76 76),Z1131,Z1131⟩,⟨Z1855,Z6576,Z1855,Z1855⟩,Z2677⟩,⟨⟨Z256,Z3864,Z256,Z256⟩,⟨Z1335,(R (R Z5053 u12 12) u76 76),Z1335,Z1335⟩,⟨Z2049,Z6848,Z2049,Z2049⟩,Z2846⟩,⟨⟨(R u106 Z503 106),Z4134,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R (R Z1465 u76 76) u124 124),Z5716,(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨(R Z2241 u111 111),Z7585,(R Z2241 u111 111),(R Z2241 u111 111)⟩,(R Z3050 u124 124)⟩,⟨⟨Z953,Z4550,Z953,Z953⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6196,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2513 113),Z3319⟩⟩,⟨⟨⟨Z88,Z3642,Z88,Z88⟩,⟨(R Z1171 u24 24),(R (R Z4969 u12 12) u76 76),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6640,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,Z2743⟩,⟨⟨(R Z294 u72 72),Z3886,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1359,Z5353,Z1359,Z1359⟩,⟨Z2083,(R Z6873 u64 64),Z2083,Z2083⟩,(R u88 Z2879 88)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4187,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5956,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u45 Z2312 45),Z7728,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨Z991,Z4716,Z991,Z991⟩,⟨Z1751,Z6272,Z1751,Z1751⟩,(R u49 Z2530 49),Z3359⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3722,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 Z1229 88),(R (R Z4991 u12 12) u76 76),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1962,Z6696,Z1962,Z1962⟩,Z2776⟩,⟨⟨(R u103 (R u79 Z346 79) 103),(R (R Z4058 u12 12) u76 76),(R u103 (R u79 Z346 79) 103),(R u103 (R u79 Z346 79) 103)⟩,⟨Z1390,Z5389,Z1390,Z1390⟩,⟨(R u106 Z2178 106),Z7165,(R u106 Z2178 106),(R u106 Z2178 106)⟩,(R u113 Z2934 113)⟩,⟨⟨(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111),Z4318,(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111),(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111)⟩,⟨(R u93 Z1531 93),(R Z6025 u64 64),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2357 109),Z7769,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3207⟩,⟨⟨Z1023,(R Z4789 u72 72),Z1023,Z1023⟩,⟨Z1815,(R Z6400 u64 64),Z1815,Z1815⟩,(R u49 Z2578 49),Z3455⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3538,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1077 93),(R (R Z4911 u12 12) u76 76),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1837,Z6528,Z1837,Z1837⟩,(R u60 Z2636 60)⟩,⟨⟨(R Z191 u76 76),Z3820,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u93 Z1287 93),(R (R Z5024 u12 12) u76 76),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R u103 Z2027 103) u111 111),Z6810,(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,(R u103 Z2819 103)⟩,⟨⟨(R Z455 u77 77),(R (R Z4104 u12 12) u76 76),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u60 Z1426 60),Z5580,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2218,Z7540,Z2218,Z2218⟩,Z3012⟩,⟨⟨Z922,Z4432,Z922,Z922⟩,⟨(R u93 Z1594 93),Z6132,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R (R Z2486 u80 80) u111 111),Z7844,(R (R Z2486 u80 80) u111 111),(R (R Z2486 u80 80) u111 111)⟩,Z3304⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3613,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u88 Z1135 88),(R (R Z4953 u12 12) u76 76),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1859,Z6592,Z1859,Z1859⟩,Z2681⟩,⟨⟨Z267,Z3874,Z267,Z267⟩,⟨Z1344,Z5109,Z1344,Z1344⟩,⟨(R Z2053 u39 39),Z6854,(R Z2053 u39 39),(R Z2053 u39 39)⟩,(R (R Z2866 u24 24) u64 64)⟩,⟨⟨(R (R Z533 u12 12) u15 15),Z4146,(R (R Z533 u12 12) u15 15),(R (R Z533 u12 12) u15 15)⟩,⟨(R u29 Z1473 29),Z5757,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u60 Z2250 60),Z7612,(R u60 Z2250 60),(R u60 Z2250 60)⟩,(R u60 Z3056 60)⟩,⟨⟨Z959,Z4576,Z959,Z959⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6212,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2517 113),Z3327⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3649,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 Z1177 88),(R (R Z4975 u12 12) u76 76),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6656,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,Z2754⟩,⟨⟨(R Z299 u72 72),(R Z3979 u72 72),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1369,Z5361,Z1369,Z1369⟩,⟨(R u109 Z2121 109),Z6956,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z2883⟩,⟨⟨Z696,Z4274,Z696,Z696⟩,⟨(R u29 Z1503 29),Z5976,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2322 109),Z7735,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z998,(R (R (R Z4737 u12 12) u72 72) u76 76),Z998,Z998⟩,⟨(R u106 Z1758 106),(R Z6292 u64 64),(R u106 Z1758 106),(R u106 Z1758 106)⟩,(R u113 Z2550 113),Z3380⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3762,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 Z1236 88),(R (R Z4997 u12 12) u76 76),(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨Z1969,(R Z6708 u64 64),Z1969,Z1969⟩,Z2781⟩,⟨⟨(R u16 Z358 16),(R (R Z4070 u12 12) u76 76),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1394,Z5434,Z1394,Z1394⟩,⟨(R u106 Z2183 106),Z7266,(R u106 Z2183 106),(R u106 Z2183 106)⟩,(R u60 Z2957 60)⟩,⟨⟨(R u16 Z793 16),Z4334,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u93 Z1535 93),Z6052,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 (R u106 Z2361 106) 109),Z7774,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,Z3229⟩,⟨⟨(R u88 Z1027 88),(R Z4801 u72 72),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1821,Z6420,Z1821,Z1821⟩,(R u49 Z2588 49),Z3489⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32729 ok32729)
