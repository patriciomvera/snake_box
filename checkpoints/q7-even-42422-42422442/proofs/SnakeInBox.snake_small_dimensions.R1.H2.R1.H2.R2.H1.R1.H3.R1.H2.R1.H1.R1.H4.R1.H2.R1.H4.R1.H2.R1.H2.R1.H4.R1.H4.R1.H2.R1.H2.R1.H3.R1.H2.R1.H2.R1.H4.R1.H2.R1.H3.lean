import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1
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
private def s36477 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211559) (lf 1130533264412213352) (lf 57349)) (node (lf 11142112669538808283150) (lf 1008901980485435427) (lf 9076861042636729712710) (lf 11142112669538808283150)) (node (lf 8707854109071898132676) (lf 9372080975723843518480) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 62129722662989) (lf 9298167919530025418806) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 9814001136676590682123) (lf 3277139) (lf 1107993268392067080) (lf 9814001136676590682123)) (node (lf 1098981675319574692) (lf 1008911880586788928) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 16443416773) (lf 9298113868637915480104) (lf 16443416773) (lf 16443416773)) (node (lf 68727597867123) (lf 1117004865827897420) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 3691175955) (lf 3391869) (lf 1153052356020912142) (lf 3691175955)) (node (lf 532541) (lf 1144031961552699459) (lf 532541) (lf 532541)) (node (lf 16980353229) (lf 9298077842039919706156) (lf 16980353229) (lf 16980353229)) (node (lf 9372058511608756486326) (lf 1130517865075179532) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 100616656707719) (lf 783718705078321192) (lf 9076861023945032040484) (lf 100616656707719)) (node (lf 8412670172895966150788) (lf 6715425569931664982032) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443547813) (lf 954858786031042606) (lf 16443547813) (lf 16443547813)) (node (lf 141304224751809) (lf 1044926383417786406) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 1204363) (lf 3440943) (lf 1130538762373087342) (lf 1204363)) (node (lf 11745468585) (lf 878307492533633076) (lf 1153056760107286632) (lf 11745468585)) (node (lf 1504246260973486094) (lf 7822203205952626606120) (lf 1504246260973486094) (lf 1504246260973486094)) (node (lf 1067481769849749676) (lf 8265060184905422045248) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 918813498284261508) (lf 3375457) (lf 140753461166088) (lf 918813498284261508)) (node (lf 135801968418983) (lf 1144019869408149568) (lf 135801968418983) (lf 135801968418983)) (node (lf 15101255881) (lf 7822203208151649861676) (lf 15101255881) (lf 15101255881)) (node (lf 139104664576181) (lf 1135024762163953750) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 19193643030) (lf 756694357259911184) (lf 1071947978161569814) (lf 19193643030)) (node (lf 4362592303) (lf 136352529055856) (lf 4362592303) (lf 4362592303)) (node (lf 15101305041) (lf 1116987273641852972) (lf 15101305041) (lf 15101305041)) (node (lf 16712130793) (lf 1044920335231418382) (lf 16712130793) (lf 16712130793))) (node (node (lf 57728185999399) (lf 92369916395560) (lf 9076861025044543668262) (lf 57728185999399)) (node (lf 57729796874311) (lf 8264961079325340647440) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638257831) (lf 9298276001523035996206) (lf 15638257831) (lf 15638257831)) (node (lf 3318163) (lf 138004279394360) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074117765) (lf 3473723) (lf 3758260232) (lf 11074117765)) (node (lf 1466419) (lf 1135006073083625524) (lf 1466419) (lf 1466419)) (node (lf 62128917192781) (lf 7896026211044618059816) (lf 62128917192781) (lf 62128917192781)) (node (lf 8523735087) (lf 1008911877164236864) (lf 8523735087) (lf 8523735087))) (node (node (lf 385039) (lf 3260777) (lf 9076861010750892507148) (lf 385039)) (node (lf 66524279119913) (lf 1008918473160097827) (lf 66524279119913) (lf 66524279119913)) (node (lf 1007709) (lf 9297969755648862617644) (lf 1007709) (lf 1007709)) (node (lf 66528440377431) (lf 16844488712) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 1351717) (lf 900799095143686160) (lf 1107994367903711254) (lf 1351717)) (node (lf 1441187619047702584) (lf 7822176171160722800656) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1876163) (lf 9371756733043346669614) (lf 1876163) (lf 1876163)) (node (lf 14020088513050675347516) (lf 138004547862548) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 90068884478223274941366282) (lf 900827139401121836) (lf 1107999865461932088) (lf 90068884478223274941366282)) (node (lf 15638012103) (lf 8265042144118633463824) (lf 15638012103) (lf 15638012103)) (node (lf 66528037642281) (lf 8265042163909842763828) (lf 66528037642281) (lf 66528037642281)) (node (lf 3195149) (lf 1130531062973005892) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13356032135) (lf 3342661) (lf 1044926379994693640) (lf 13356032135)) (node (lf 29140480991253) (lf 1116992774085738550) (lf 29140480991253) (lf 29140480991253)) (node (lf 5839167571) (lf 7822320299542938452008) (lf 5839167571) (lf 5839167571)) (node (lf 1657386792662171728) (lf 1008916275210747976) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 9731956877) (lf 3195253) (lf 936826793187803150) (lf 9731956877)) (node (lf 1548443) (lf 116561319690324) (lf 1548443) (lf 1548443)) (node (lf 1810525) (lf 8265006130714777223212) (lf 1810525) (lf 1810525)) (node (lf 140204444672231) (lf 138004547862536) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 8412526040113757855906) (lf 107212048302096) (lf 1062939679261130788) (lf 8412526040113757855906)) (node (lf 1614019) (lf 774698308261478416) (lf 1614019) (lf 1614019)) (node (lf 7047258181) (lf 864786793483468846) (lf 7047258181) (lf 7047258181)) (node (lf 141304358953183) (lf 138005219033110) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 11611234469) (lf 1135014320024813612) (lf 9002947964452679057476) (lf 11611234469)) (node (lf 59928551661581) (lf 9298113855443775946768) (lf 59928551661581) (lf 59928551661581)) (node (lf 9150634525732254580904) (lf 9371810780636921724982) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3440925) (lf 1130534361642156102) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 548871) (lf 3457321) (lf 1130538761970434152) (lf 548871)) (node (lf 11142328850567594819598) (lf 95665028186147) (lf 9076843033735778336848) (lf 11142328850567594819598)) (node (lf 8707854107422429315212) (lf 7379472340983537303592) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129722466349) (lf 1144014369366868022) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 3020005387) (lf 3539285) (lf 1098987168514752520) (lf 3020005387)) (node (lf 31339772796951) (lf 105564055928896) (lf 31339772796951) (lf 31339772796951)) (node (lf 65426780905495) (lf 9150593959243499175976) (lf 65426780905495) (lf 65426780905495)) (node (lf 68727329415221) (lf 8265105231896812109908) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 5838921751) (lf 3506557) (lf 1044943972181000212) (lf 5838921751)) (node (lf 8389107765) (lf 123158389456992) (lf 8389107765) (lf 8389107765)) (node (lf 139653010940118) (lf 9150539918246993887276) (lf 139653010940118) (lf 139653010940118)) (node (lf 66528440295481) (lf 1130534357749841932) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 127005875364007) (lf 864783491727163427) (lf 1044926379994841126) (lf 127005875364007)) (node (lf 5839052807) (lf 7822230214356251344912) (lf 5839052807) (lf 5839052807)) (node (lf 7986815079) (lf 8265105211006091182126) (lf 7986815079) (lf 7986815079)) (node (lf 1157564759124410560) (lf 1130534359494672422) (lf 1157564759124410560) (lf 1157564759124410560)))) (node (node (node (lf 7158066364012550996100) (lf 3391797) (lf 140753864188020) (lf 7158066364012550996100)) (node (lf 11745435793) (lf 954862087988478004) (lf 1153056760375722092) (lf 11745435793)) (node (lf 5436448841) (lf 9297942731852075089960) (lf 5436448841) (lf 5436448841)) (node (lf 1957999) (lf 9371864829330008408128) (lf 1957999) (lf 1957999))) (node (node (lf 918828891648401540) (lf 3490145) (lf 1152999579327774732) (lf 918828891648401540)) (node (lf 135252682399922) (lf 954873085252239432) (lf 135252682399922) (lf 135252682399922)) (node (lf 2040023) (lf 9150368781461153497132) (lf 2040023) (lf 2040023)) (node (lf 136905641205941) (lf 1135030259722092640) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1843345) (lf 878296495001272336) (lf 107756703383574) (lf 1843345)) (node (lf 516151) (lf 1135043456478969976) (lf 516151) (lf 516151)) (node (lf 17248821457) (lf 9372062976718496792620) (lf 17248821457) (lf 17248821457)) (node (lf 17249018089) (lf 1130534357884059662) (lf 17249018089) (lf 17249018089))) (node (node (lf 57727112224777) (lf 1144006675268616232) (lf 1153056755678101542) (lf 57727112224777)) (node (lf 44535120437257) (lf 9371765723749927010320) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577781959) (lf 7896026217641687826484) (lf 16577781959) (lf 16577781959)) (node (lf 3449251) (lf 138004682096696) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1006706695) (lf 3375425) (lf 108856348950536) (lf 1006706695)) (node (lf 7717969971) (lf 864791188510081078) (lf 7717969971) (lf 7717969971)) (node (lf 53331750363153) (lf 9297978760649094119464) (lf 53331750363153) (lf 53331750363153)) (node (lf 139654017663206) (lf 1116998268758130752) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 95667176464522) (lf 3195245) (lf 891790796242731022) (lf 95667176464522)) (node (lf 11511308769138242404392) (lf 112161125695564) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 2056413) (lf 7527091331768779194412) (lf 2056413) (lf 2056413)) (node (lf 66528440279127) (lf 137999849668616) (lf 66528440279127) (lf 66528440279127))) (node (node (lf 55528894308389) (lf 954852740864573456) (lf 1107999865461932054) (lf 55528894308389)) (node (lf 175926223028280) (lf 9150341744470226436112) (lf 175926223028280) (lf 175926223028280)) (node (lf 1892547) (lf 7822239238048180518958) (lf 1892547) (lf 1892547)) (node (lf 141304224719085) (lf 17181138964) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 15772016811) (lf 954857689941966892) (lf 1099008059235991608) (lf 15772016811)) (node (lf 15638077641) (lf 9371846788543219826704) (lf 15638077641) (lf 15638077641)) (node (lf 108807751488355205487820840) (lf 1008905280094470196) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3490065) (lf 1098986071620747332) (lf 3490065) (lf 3490065)))) (node (node (node (lf 22541129293829) (lf 3293511) (lf 108856349229064) (lf 22541129293829)) (node (lf 64325255864341) (lf 1144014369366499382) (lf 64325255864341) (lf 64325255864341)) (node (lf 16309215443) (lf 9150485872852442087464) (lf 16309215443) (lf 16309215443)) (node (lf 7986913395) (lf 1117002666804641864) (lf 7986913395) (lf 7986913395))) (node (node (lf 14026940559) (lf 3162487) (lf 7674728318260832927758) (lf 14026940559)) (node (lf 1564827) (lf 1135023667417153620) (lf 1564827) (lf 1564827)) (node (lf 794717) (lf 9371810775139363586092) (lf 794717) (lf 794717)) (node (lf 136905775440055) (lf 138005219033096) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1368103) (lf 1134986279256350736) (lf 1153029267752779812) (lf 1368103)) (node (lf 1613893) (lf 6641611572038928285712) (lf 1613893) (lf 1613893)) (node (lf 7315693605) (lf 7527172397661583638574) (lf 7315693605) (lf 7315693605)) (node (lf 9445881521099734106334) (lf 1044925283906158628) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 15906218149) (lf 810743601377476654) (lf 1153049061109858372) (lf 15906218149)) (node (lf 100344827939109294114947084) (lf 9150548910053085855760) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7315742763) (lf 9150485880549023481910) (lf 7315742763) (lf 7315742763)) (node (lf 3359007) (lf 140750776918086) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1138821) (lf 3326251) (lf 1130534364192292972) (lf 1138821)) (node (lf 12819226791) (lf 1135002774548742190) (lf 1153051260938453072) (lf 12819226791)) (node (lf 7449747527) (lf 8264916056523206393896) (lf 7449747527) (lf 7449747527)) (node (lf 110016382146554406048989228) (lf 7896107289032050409536) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 5167521805) (lf 3539287) (lf 1062963868517138440) (lf 5167521805)) (node (lf 65424633258023) (lf 1116998271643877440) (lf 65424633258023) (lf 65424633258023)) (node (lf 14430134471) (lf 1134999473396514856) (lf 14430134471) (lf 14430134471)) (node (lf 66528305913909) (lf 9371954912317672259668) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 4093812749) (lf 3408255) (lf 891802890870751254) (lf 4093812749)) (node (lf 12953559221) (lf 1135030262339436640) (lf 12953559221) (lf 12953559221)) (node (lf 23623114844) (lf 963864885774172204) (lf 23623114844) (lf 23623114844)) (node (lf 1693419988264583224) (lf 137998238924814) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 8486285992611741450374) (lf 918826688060915747) (lf 7674737338654227218470) (lf 8486285992611741450374)) (node (lf 963880284776317062) (lf 9150395787665754980368) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7449927751) (lf 9371909855430677545006) (lf 7449927751) (lf 7449927751)) (node (lf 3162371) (lf 140754334040102) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2483101701) (lf 3424567) (lf 936825693675814920) (lf 2483101701)) (node (lf 12953428113) (lf 963877534721294388) (lf 12953428113) (lf 12953428113)) (node (lf 6510223433) (lf 7527082322370501181480) (lf 6510223433) (lf 6510223433)) (node (lf 7584211047) (lf 9150539929242110165056) (lf 7584211047) (lf 7584211047))) (node (node (lf 1140973575) (lf 3195235) (lf 1153012773467504652) (lf 1140973575)) (node (lf 35737953558581) (lf 1008916280780783688) (lf 35737953558581) (lf 35737953558581)) (node (lf 1745097) (lf 7084360466799689891884) (lf 1745097) (lf 1745097)) (node (lf 139104664330421) (lf 9372081019704308629600) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 303139) (lf 878297594512916496) (lf 891820483057057814) (lf 303139)) (node (lf 1040447) (lf 1144050657881211000) (lf 1040447) (lf 1040447)) (node (lf 827427) (lf 7379508373079091216430) (lf 827427) (lf 827427)) (node (lf 1040507) (lf 137999849668628) (lf 1040507) (lf 1040507))) (node (node (lf 10920940896786378424328) (lf 878297596391964716) (lf 140750642249784) (lf 10920940896786378424328)) (node (lf 12101532526851584983048) (lf 7896071233846752313360) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 1908841) (lf 7527136372163099492404) (lf 1908841) (lf 1908841)) (node (lf 3383707) (lf 17181139000) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1543626759) (lf 3506497) (lf 90163711868936) (lf 1543626759)) (node (lf 16308936883) (lf 954863182198366262) (lf 16308936883) (lf 16308936883)) (node (lf 114912724066449) (lf 7822284270745919422504) (lf 114912724066449) (lf 114912724066449)) (node (lf 139654017630382) (lf 9372062987713613070400) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 9346855575561) (lf 3375473) (lf 7674584203072756809742) (lf 9346855575561)) (node (lf 516147) (lf 1135019269370642508) (lf 516147) (lf 516147)) (node (lf 2056415) (lf 819749697698054188) (lf 2056415) (lf 2056415)) (node (lf 69826975260727) (lf 138001863180296) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 88255274414894044026257412) (lf 963877532305375248) (lf 747687701855387684) (lf 88255274414894044026257412)) (node (lf 1581245) (lf 6641602564839673528336) (lf 1581245) (lf 1581245)) (node (lf 1925283) (lf 9150404811357684154414) (lf 1925283) (lf 1925283)) (node (lf 9445872513900345000124) (lf 138001863180310) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 59926403964941) (lf 1008900885470511148) (lf 140753863868472) (lf 59926403964941)) (node (lf 15772262603) (lf 918813496337596432) (lf 15772262603) (lf 15772262603)) (node (lf 136904835915977) (lf 7379562420672666271798) (lf 136904835915977) (lf 136904835915977)) (node (lf 3277077) (lf 140750642700356) (lf 3277077) (lf 3277077)))) (node (node (node (lf 79791760605864921497911300) (lf 3457353) (lf 130849266139144) (lf 79791760605864921497911300)) (node (lf 93091568025198314593337364) (lf 918839882200645667) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 64327135043605) (lf 7896125290236420390952) (lf 64327135043605) (lf 64327135043605)) (node (lf 111830139851395719213236274) (lf 8265096220299510841420) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1712273) (lf 3342711) (lf 8560226076996030562318) (lf 1712273)) (node (lf 2056371) (lf 1008923977362178134) (lf 2056371) (lf 2056371)) (node (lf 8389369933) (lf 9150485875051465343020) (lf 8389369933) (lf 8389369933)) (node (lf 140204310323415) (lf 698136016963354636) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 56628003266567) (lf 1143993478645309456) (lf 8707800041680603316260) (lf 56628003266567)) (node (lf 97926681079912863791333380) (lf 7527055287578597376016) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906709733) (lf 9371846805035894243374) (lf 15906709733) (lf 15906709733)) (node (lf 9408965512754617893054) (lf 140748495478820) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 8707709974640019669132) (lf 864786790262095907) (lf 8560226107782356140102) (lf 8707709974640019669132)) (node (lf 130306155323595) (lf 9150593946049359642640) (lf 130306155323595) (lf 130306155323595)) (node (lf 9224444023324234301610) (lf 8265060179407863906358) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3490079) (lf 1062963871671484496) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1138823) (lf 3457325) (lf 1130538762238869612) (lf 1138823)) (node (lf 16040452239) (lf 1144021519413788718) (lf 1153056758496673872) (lf 16040452239)) (node (lf 5033746447) (lf 6641611585233067819048) (lf 5033746447) (lf 5033746447)) (node (lf 139104127590573) (lf 9298059838636526469184) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 5167751181) (lf 3473755) (lf 140751447654408) (lf 5167751181)) (node (lf 93696104730989123407855654) (lf 1135012670153392192) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 15101255893) (lf 6715398563727063498796) (lf 15101255893) (lf 15101255893)) (node (lf 112434528969722038816768052) (lf 9150593984532266614870) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 156136825651212) (lf 3539327) (lf 891803990382395414) (lf 156136825651212)) (node (lf 16980091061) (lf 1144037461594194016) (lf 16980091061) (lf 16980091061)) (node (lf 15101321425) (lf 1008900882047959084) (lf 15101321425) (lf 15101321425)) (node (lf 136905775554793) (lf 1130511268139532302) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 31338833174565) (lf 1008898681950502947) (lf 9076734924254977064998) (lf 31338833174565)) (node (lf 1646665) (lf 7379517363785671557136) (lf 1646665) (lf 1646665)) (node (lf 6912794663) (lf 9371954891426951331886) (lf 6912794663) (lf 6912794663)) (node (lf 3227907) (lf 138001997414456) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4630618117) (lf 3277113) (lf 936826793187459080) (lf 4630618117)) (node (lf 95669055717520) (lf 1008913530995081268) (lf 95669055717520) (lf 95669055717520)) (node (lf 6510223377) (lf 7084369471799921393704) (lf 6510223377) (lf 6510223377)) (node (lf 7584210991) (lf 963875880890449984) (lf 7584210991) (lf 7584210991))) (node (node (lf 3154239499) (lf 3342691) (lf 8707800028486463782924) (lf 3154239499)) (node (lf 66524816023607) (lf 1135017070347386952) (lf 66524816023607) (lf 66524816023607)) (node (lf 2040009) (lf 7896017206044386557996) (lf 2040009) (lf 2040009)) (node (lf 9150688575524852891828) (lf 85221546491912) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 1351843) (lf 864780748316999696) (lf 1044943972181000214) (lf 1351843)) (node (lf 12819292335) (lf 6641584550441164013584) (lf 12819292335) (lf 12819292335)) (node (lf 106994141370981130044981282) (lf 8264952088618760306734) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2089211) (lf 138001997414420) (lf 2089211) (lf 2089211))) (node (node (lf 15637749925) (lf 819749701120606252) (lf 1044949469739221048) (lf 15637749925)) (node (lf 13490512069) (lf 9298023783451228373008) (lf 13490512069) (lf 13490512069)) (node (lf 62129454227529) (lf 9150449850652492824628) (lf 62129454227529) (lf 62129454227529)) (node (lf 3293449) (lf 1130512371275055172) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4764917767) (lf 3195205) (lf 140748494503944) (lf 4764917767)) (node (lf 1482805) (lf 1008906378532118582) (lf 1482805) (lf 1482805)) (node (lf 114912656949392) (lf 9150449844055423057960) (lf 114912656949392) (lf 114912656949392)) (node (lf 62129856913489) (lf 9150503904843137646664) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1224988445433233416) (lf 3506545) (lf 747675607227482126) (lf 1224988445433233416)) (node (lf 11585104751533025017898) (lf 1008922871206674467) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 1728667) (lf 7379562415175108132908) (lf 1728667) (lf 1728667)) (node (lf 113038991888536552793096246) (lf 138002668584968) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 125906229502117) (lf 1008913528579162128) (lf 1153012775078117412) (lf 125906229502117)) (node (lf 565315) (lf 7527046280379342618640) (lf 565315) (lf 565315)) (node (lf 8929278100447367282850) (lf 7527136368864564609070) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1720444884832141374) (lf 129752774836246) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 11068532865973856059428) (lf 107213927350316) (lf 9002902928456405270596) (lf 11068532865973856059428)) (node (lf 59928551710789) (lf 7896161305839299887120) (lf 59928551710789) (lf 59928551710789)) (node (lf 136904835670185) (lf 8265006136212335362102) (lf 136904835670185) (lf 136904835670185)) (node (lf 3293463) (lf 1044943975603830854) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1138699) (lf 3539277) (lf 936856480001851400) (lf 1138699)) (node (lf 103366241173668) (lf 954870336271843392) (lf 103366241173668) (lf 103366241173668)) (node (lf 102762974726246480931749908) (lf 9298077839840896450600) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16577880275) (lf 1008918474234003532) (lf 16577880275) (lf 16577880275))) (node (node (lf 3556941829) (lf 3539321) (lf 1153035863346249742) (lf 3556941829)) (node (lf 9224227824150015983770) (lf 1117010363385823299) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101305037) (lf 7896125292435443646508) (lf 15101305037) (lf 15101305037)) (node (lf 9372063017957968363702) (lf 137998104985612) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 88859811120682653817520134) (lf 774711497837576227) (lf 1153035864822644772) (lf 88859811120682653817520134)) (node (lf 8412670172896167502018) (lf 783705507516235792) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443613413) (lf 918829989012013102) (lf 16443613413) (lf 16443613413)) (node (lf 141304358969569) (lf 137999849816102) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 61026049810447) (lf 918841538044854318) (lf 9076734941847163109446) (lf 61026049810447)) (node (lf 114912724033677) (lf 1134986279256981520) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129722712109) (lf 963870383332311094) (lf 62129722712109) (lf 62129722712109)) (node (lf 3260709) (lf 1130538760359821392) (lf 3260709) (lf 3260709)))))) (node (node (node (node (node (lf 155653) (lf 3260711) (lf 1071984265065775208) (lf 155653)) (node (lf 11142328850567594852390) (lf 1008901984982138926) (lf 9076870049835984470086) (lf 11142328850567594852390)) (node (lf 8117504253868195217548) (lf 6641602578033813061672) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129722662957) (lf 9371954895824997842998) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 9597722763) (lf 3375445) (lf 140750642249736) (lf 9597722763)) (node (lf 134153036538020) (lf 1008911876090257472) (lf 134153036538020) (lf 134153036538020)) (node (lf 1098999269653364932) (lf 8265105207707556298792) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 66528306159701) (lf 1135019264605814860) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 5838659603) (lf 3416479) (lf 1153055654555844622) (lf 5838659603)) (node (lf 8389140541) (lf 123152819290147) (lf 8389140541) (lf 8389140541)) (node (lf 1135030266232471756) (lf 9371864818334892130348) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 2039929) (lf 1130531059214909452) (lf 2039929) (lf 2039929))) (node (node (lf 127005875314855) (lf 878297596123529256) (lf 1153051257985663012) (lf 127005875314855)) (node (lf 1630279) (lf 7084360451406527102992) (lf 1630279) (lf 1630279)) (node (lf 15369543845) (lf 9150539919346505515054) (lf 15369543845) (lf 15369543845)) (node (lf 141304224555201) (lf 1130531060959739942) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 1335435) (lf 3457327) (lf 140753461534830) (lf 1335435)) (node (lf 12953444525) (lf 900818886352986164) (lf 9076870070726705397868) (lf 12953444525)) (node (lf 1504262754050588686) (lf 8264925063722461151272) (lf 1504262754050588686) (lf 1504262754050588686)) (node (lf 1135037413930401964) (lf 918839884616663104) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 7527046280383705464964) (lf 3408225) (lf 140753998102536) (lf 7527046280383705464964)) (node (lf 135802505322663) (lf 1144019866924638272) (lf 135802505322663) (lf 135802505322663)) (node (lf 1843415) (lf 7895990184446622285868) (lf 1843415) (lf 1843415)) (node (lf 139104933028069) (lf 1144031961552912470) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 19193643022) (lf 878294295977984016) (lf 1098969576328445974) (lf 19193643022)) (node (lf 532543) (lf 138549404860528) (lf 532543) (lf 532543)) (node (lf 17248821457) (lf 1135001672419770412) (lf 17248821457) (lf 17248821457)) (node (lf 141303956283625) (lf 1130531059349127182) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 57727112241161) (lf 107213658914856) (lf 1153051258119880742) (lf 57727112241161)) (node (lf 44535120453641) (lf 819734304535265296) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577847527) (lf 9372062977818008420398) (lf 16577847527) (lf 16577847527)) (node (lf 3326211) (lf 129752774836280) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13221601413) (lf 3506491) (lf 91262015422472) (lf 13221601413)) (node (lf 3691421747) (lf 1135014320561684532) (lf 3691421747) (lf 3691421747)) (node (lf 53331750395921) (lf 8264961092519480180776) (lf 53331750395921) (lf 53331750395921)) (node (lf 110621361578709332567834670) (lf 9150593972437638709312) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 783705509597364358) (lf 3309929) (lf 1153051256375050252) (lf 783705509597364358)) (node (lf 66524816023593) (lf 1008918477656555596) (lf 66524816023593) (lf 66524816023593)) (node (lf 1558312547454173258) (lf 9371756731943835041836) (lf 1558312547454173258) (lf 1558312547454173258)) (node (lf 66528440377399) (lf 16844505096) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 29140078370853) (lf 900827137522073616) (lf 140750776483862) (lf 29140078370853)) (node (lf 1441187619047702584) (lf 7895963147455695224848) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1876131) (lf 7084369475098456277038) (lf 1876131) (lf 1876131)) (node (lf 14020088513050675216444) (lf 138004682096660) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 11745468587) (lf 918828892922937388) (lf 140751447654456) (lf 11745468587)) (node (lf 14027399365) (lf 900799097828081680) (lf 14027399365) (lf 14027399365)) (node (lf 62129453998121) (lf 8265060178308352278580) (lf 62129453998121) (lf 62129453998121)) (node (lf 3375377) (lf 1062957274601717828) (lf 3375377) (lf 3375377)))) (node (node (node (lf 22541129293831) (lf 3162439) (lf 1062940778772611080) (lf 22541129293831)) (node (lf 64324987412501) (lf 1135007172595253302) (lf 64324987412501) (lf 64324987412501)) (node (lf 7718215763) (lf 7896107275837910876200) (lf 7718215763) (lf 7718215763)) (node (lf 1657386792662138960) (lf 9150593976835685220424) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 9731956877) (lf 3228021) (lf 1044913185855307790) (lf 9731956877)) (node (lf 2056381) (lf 1117009266760155220) (lf 2056381) (lf 2056381)) (node (lf 6510321749) (lf 864785693971841068) (lf 6510321749) (lf 6510321749)) (node (lf 140204444672215) (lf 130852286480392) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 8412490009117514285188) (lf 1116982327450206224) (lf 1071946878650089508) (lf 8412490009117514285188)) (node (lf 1630403) (lf 9150359758868735950864) (lf 1630403) (lf 1630403)) (node (lf 7047258149) (lf 9150449847353957941294) (lf 7047258149) (lf 7047258149)) (node (lf 141304358887647) (lf 17181925398) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 11611234445) (lf 1144008874291871788) (lf 9076734940747651481668) (lf 11611234445)) (node (lf 100344827939109294114947140) (lf 9371900831738748370960) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1117020816129196200) (lf 7896107283534492270646) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3473693) (lf 1130537660177088582) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 548883) (lf 3162411) (lf 140753058881640) (lf 548883)) (node (lf 91277957943849737030778894) (lf 95668451278894) (lf 1153049061915164752) (lf 91277957943849737030778894)) (node (lf 8707854109071898083468) (lf 7527046293573482151976) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 68726792429613) (lf 9372080996614564446262) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 5167489035) (lf 3359063) (lf 1107994367903711240) (lf 5167489035)) (node (lf 31339772698647) (lf 105560633008192) (lf 31339772698647) (lf 31339772698647)) (node (lf 1540295949585891398) (lf 9298167911833444024360) (lf 1540295949585891398) (lf 1540295949585891398)) (node (lf 68727597867093) (lf 1008922872280514644) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10256777044238822162438) (lf 3539325) (lf 140751447654420) (lf 10256777044238822162438)) (node (lf 499757) (lf 1117015863829921888) (lf 499757) (lf 499757)) (node (lf 1843297) (lf 9298113870836938735660) (lf 1843297) (lf 1843297)) (node (lf 66528306077753) (lf 1130537656284774412) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 127005875298439) (lf 864783498371137576) (lf 1062940778772758566) (lf 127005875298439)) (node (lf 6912794631) (lf 7896017190651223769104) (lf 6912794631) (lf 6912794631)) (node (lf 7047274567) (lf 963865985285799982) (lf 7047274567) (lf 7047274567)) (node (lf 1157564759124213952) (lf 1130537658029604902) (lf 1157564759124213952) (lf 1157564759124213952)))) (node (node (node (lf 1089541) (lf 3424565) (lf 140754334679156) (lf 1089541)) (node (lf 12953444497) (lf 954862082686738484) (lf 1153056760509939822) (lf 12953444497)) (node (lf 6510223437) (lf 9371729708147047514152) (lf 6510223437) (lf 6510223437)) (node (lf 69826572574827) (lf 7896161332227578953792) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1171471) (lf 3514795) (lf 738667308461096972) (lf 1171471)) (node (lf 135252212596902) (lf 963880284506996808) (lf 135252212596902) (lf 135252212596902)) (node (lf 15101239497) (lf 9297942734051098345516) (lf 15101239497) (lf 15101239497)) (node (lf 136905641074869) (lf 1144037459111051360) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1843393) (lf 783705503086960656) (lf 108856349229078) (lf 1843393)) (node (lf 8523341879) (lf 1135043458626453624) (lf 8523341879) (lf 8523341879)) (node (lf 843877) (lf 9372080991117006307372) (lf 843877) (lf 843877)) (node (lf 1153058410315284712) (lf 140747891392526) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 57728185999369) (lf 1144006672785104936) (lf 891820483057057848) (lf 57728185999369)) (node (lf 57729259970569) (lf 7379562399781945344016) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577781927) (lf 8264961099116549947444) (lf 16577781927) (lf 16577781927)) (node (lf 3482023) (lf 134150821412920) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1543577607) (lf 3408193) (lf 114354578178056) (lf 1543577607)) (node (lf 92487031301390908245950482) (lf 878307492667850806) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 62127843385361) (lf 9371765736944066543656) (lf 62127843385361) (lf 62127843385361)) (node (lf 1144045712696983726) (lf 1135012667536048192) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 95667176464518) (lf 3244397) (lf 936826793187524622) (lf 95667176464518)) (node (lf 516157) (lf 112163273179212) (lf 516157) (lf 516157)) (node (lf 1810587) (lf 7822239236948668891180) (lf 1810587) (lf 1810587)) (node (lf 66528440279095) (lf 10402332680) (lf 66528440279095) (lf 66528440279095))) (node (node (lf 88253503491431971867082756) (lf 954842291477438480) (lf 140751447654422) (lf 88253503491431971867082756)) (node (lf 175926223011896) (lf 9297915697060171284496) (lf 175926223011896) (lf 175926223011896)) (node (lf 1892515) (lf 7896026214343152943150) (lf 1892515) (lf 1892515)) (node (lf 141304224719037) (lf 17181925396) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 8633859947400709554314) (lf 954870334929666092) (lf 1108015258624950328) (lf 8633859947400709554314)) (node (lf 1044949476249747652) (lf 7822338300747308433424) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 108807456308923179341512744) (lf 9150593965840568942644) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3522833) (lf 1130537660042870852) (lf 3522833) (lf 3522833)))) (node (node (node (lf 40134926016521) (lf 3342663) (lf 114354578456584) (lf 40134926016521)) (node (lf 64324987297813) (lf 900825483422728227) (lf 64324987297813) (lf 64324987297813)) (node (lf 8929188018558074372242) (lf 9298059825442386935848) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7852679219) (lf 1135017065582559304) (lf 7852679219) (lf 7852679219))) (node (node (lf 1187981) (lf 3211639) (lf 8781532962685419290638) (lf 1187981)) (node (lf 2056383) (lf 1144030862041055299) (lf 2056383) (lf 2056383)) (node (lf 6241820749) (lf 7527172396562072010796) (lf 6241820749) (lf 6241820749)) (node (lf 136905775308983) (lf 17181138952) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 30239724216359) (lf 1134996725959720976) (lf 7674737337554715590692) (lf 30239724216359)) (node (lf 46734412161093) (lf 6715398548333900709904) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852564549) (lf 8265042160611307880494) (lf 7852564549) (lf 7852564549)) (node (lf 9445881521099734106302) (lf 1062939682415673380) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 12684992653) (lf 819750793317302307) (lf 9076861041537218084932) (lf 12684992653)) (node (lf 100344827939107644646129676) (lf 9298122862643030704144) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16040960235) (lf 9298059833138968330294) (lf 16040960235) (lf 16040960235)) (node (lf 3408159) (lf 140754334302278) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1204357) (lf 3375405) (lf 1130537662727225452) (lf 1204357)) (node (lf 11745419407) (lf 1135014320159031342) (lf 9076870055333542608976) (lf 11745419407)) (node (lf 5436399631) (lf 9150359772062875484200) (lf 5436399631) (lf 5436399631)) (node (lf 139104127639757) (lf 8265042170506912530496) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 42334217707533) (lf 3359067) (lf 1071971067906097160) (lf 42334217707533)) (node (lf 65424633258007) (lf 1116998268757762112) (lf 65424633258007) (lf 65424633258007)) (node (lf 14967038151) (lf 1144006672785473576) (lf 14967038151) (lf 14967038151)) (node (lf 68727329300533) (lf 1117009263874408532) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 156134677839884) (lf 3441023) (lf 936838887815544854) (lf 156134677839884)) (node (lf 12953559213) (lf 1135030259721961539) (lf 12953559213) (lf 12953559213)) (node (lf 193520556802128) (lf 9150548925446248644652) (lf 193520556802128) (lf 193520556802128)) (node (lf 1693419988264484920) (lf 747682759824424974) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 8486322021408760414342) (lf 918826693899681832) (lf 8707800042780114944038) (lf 8486322021408760414342)) (node (lf 1035937878814244998) (lf 9297969740255699828752) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7449927719) (lf 1008901981559586862) (lf 7449927719) (lf 7449927719)) (node (lf 3187075) (lf 107760394469432) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630585349) (lf 3506487) (lf 140746883694600) (lf 4630585349)) (node (lf 12953395345) (lf 1008905279020367907) (lf 12953395345) (lf 12953395345)) (node (lf 7583965257) (lf 7822230227550390878248) (lf 7583965257) (lf 7583965257)) (node (lf 62129856897071) (lf 9298113881832055013440) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 3154255887) (lf 3228003) (lf 140746884055052) (lf 3154255887)) (node (lf 31339772813353) (lf 109964249923656) (lf 31339772813353) (lf 31339772813353)) (node (lf 2040021) (lf 7379508371979579588652) (lf 2040021) (lf 2040021)) (node (lf 134705544077493) (lf 1135043453861691504) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 319523) (lf 810727101253836816) (lf 936856480001851414) (lf 319523)) (node (lf 12953575607) (lf 1144052854756982908) (lf 12953575607) (lf 12953575607)) (node (lf 843843) (lf 7527082325669036064814) (lf 843843) (lf 843843)) (node (lf 1007731) (lf 10402332692) (lf 1007731) (lf 1007731))) (node (node (lf 11342766245) (lf 810742494416699427) (lf 936857579513495608) (lf 11342766245)) (node (lf 12101532530700077023240) (lf 8265006115321614434320) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 66528037642343) (lf 7896071253637961613364) (lf 66528037642343) (lf 66528037642343)) (node (lf 3178761) (lf 17180876856) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2617368583) (lf 3522881) (lf 936838887815544840) (lf 2617368583)) (node (lf 12282388627) (lf 954870335600754742) (lf 12282388627) (lf 12282388627)) (node (lf 123709085556881) (lf 7896071247040891846696) (lf 123709085556881) (lf 123709085556881)) (node (lf 1144045712696983726) (lf 9372081002112122585152) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 44531361898509) (lf 3408241) (lf 8560027918612425900046) (lf 44531361898509)) (node (lf 516139) (lf 1144026468625399884) (lf 516139) (lf 516139)) (node (lf 1826971) (lf 9150404810258172526636) (lf 1826971) (lf 1826971)) (node (lf 69826975162455) (lf 138001997414408) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 99517413531813) (lf 1008885487810928656) (lf 7674593222366639472676) (lf 99517413531813)) (node (lf 17248559293) (lf 6715389541134645952528) (lf 17248559293) (lf 17248559293)) (node (lf 1990851) (lf 9297978763947629002798) (lf 1990851) (lf 1990851)) (node (lf 9445872513899808129212) (lf 138001997414422) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 33538124849165) (lf 1008900880973979692) (lf 140753998102584) (lf 33538124849165)) (node (lf 13758980235) (lf 9150503874056812068880) (lf 13758980235) (lf 13758980235)) (node (lf 136904835915945) (lf 7527136373262611120182) (lf 136904835915945) (lf 136904835915945)) (node (lf 3326229) (lf 140754334285892) (lf 3326229) (lf 3326229)))) (node (node (node (lf 9740205152082650513412) (lf 3391821) (lf 135247849521160) (lf 9740205152082650513412)) (node (lf 93091568025198314593222676) (lf 918839888039215168) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 12544308438262509879364) (lf 8265060171711282511912) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16577896691) (lf 954875278705459276) (lf 16577896691) (lf 16577896691))) (node (node (lf 1543675923) (lf 3408249) (lf 8707800029585975410702) (lf 1543675923)) (node (lf 1400987) (lf 117658683834454) (lf 1400987) (lf 1400987)) (node (lf 761933) (lf 9298059827641410191404) (lf 761933) (lf 761933)) (node (lf 140204310323383) (lf 137998104690700) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 88858040197222780681601030) (lf 1144003925214478352) (lf 8781587017975575740452) (lf 88858040197222780681601030)) (node (lf 97926681115941660810297348) (lf 7822203192758487072784) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443580645) (lf 7822338317239982850094) (lf 16443580645) (lf 16443580645)) (node (lf 141304359002361) (lf 140748495216676) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 1433647) (lf 864786796906020910) (lf 8707800060372300988486) (lf 1433647)) (node (lf 130305886871749) (lf 9298167898639304491024) (lf 130305886871749) (lf 130305886871749)) (node (lf 1941613) (lf 918834387058524214) (lf 1941613) (lf 1941613)) (node (lf 3522847) (lf 1130533262801600592) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1204359) (lf 3506477) (lf 140753327317100) (lf 1204359)) (node (lf 131403384971431) (lf 878301994975412276) (lf 9076861061328427384936) (lf 131403384971431)) (node (lf 7449698319) (lf 6715398561528040243240) (lf 7449698319) (lf 7449698319)) (node (lf 139104127393965) (lf 9371846814931498893376) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 81000834017446539126980612) (lf 3490139) (lf 1108013059601661960) (lf 81000834017446539126980612)) (node (lf 93696104730989123407855638) (lf 1135012667535679552) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14430150857) (lf 7084333445201925619756) (lf 14430150857) (lf 14430150857)) (node (lf 139104933028083) (lf 9298167937122211463254) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 4228046863) (lf 107215269134371) (lf 936839987327189014) (lf 4228046863)) (node (lf 16980091053) (lf 1144037459110920259) (lf 16980091053) (lf 16980091053)) (node (lf 15101305041) (lf 9150593961442522431532) (lf 15101305041) (lf 15101305041)) (node (lf 16712130805) (lf 1130512367651176462) (lf 16712130805) (lf 16712130805))) (node (node (lf 22542605918217) (lf 1008898686447255592) (lf 1153035864956862502) (lf 22542605918217)) (node (lf 44535120453701) (lf 7527091316375616405520) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040927463) (lf 1116988373153480750) (lf 16040927463) (lf 16040927463)) (node (lf 3260675) (lf 114359611818040) (lf 3260675) (lf 3260675)))) (node (node (node (lf 2483200005) (lf 3309881) (lf 1044913185854963720) (lf 2483200005)) (node (lf 105564794618000) (lf 98966986162228) (lf 105564794618000) (lf 105564794618000)) (node (lf 7583965201) (lf 7379517376979811090472) (lf 7583965201) (lf 7583965201)) (node (lf 69826438324271) (lf 9150548936441364922432) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 122891) (lf 3178857) (lf 9002947933666353479692) (lf 122891)) (node (lf 66524279136297) (lf 1144024269602144328) (lf 66524279136297) (lf 66524279136297)) (node (lf 1117015867253227720) (lf 8264952087519248678956) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 9298262528114529304756) (lf 137998104625160) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1368227) (lf 864770297789153296) (lf 1062958370958917654) (lf 1368227)) (node (lf 17114325175) (lf 6715371526736136437776) (lf 17114325175) (lf 17114325175)) (node (lf 1892581) (lf 810743597954924590) (lf 1892581) (lf 1892581)) (node (lf 2056435) (lf 138002668584980) (lf 2056435) (lf 2056435))) (node (node (lf 127554691580068) (lf 864785690750451747) (lf 1062963868517138488) (lf 127554691580068)) (node (lf 128106595147973) (lf 9371810759746200797200) (lf 128106595147973) (lf 128106595147973)) (node (lf 66527500738633) (lf 9298023803242437673012) (lf 66527500738633) (lf 66527500738633)) (node (lf 3326217) (lf 936856485035114564) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4765048839) (lf 3227973) (lf 91263223513096) (lf 4765048839)) (node (lf 31339638579237) (lf 1008913531129298998) (lf 31339638579237) (lf 31339638579237)) (node (lf 123159329734800) (lf 9298023796645367906344) (lf 123159329734800) (lf 123159329734800)) (node (lf 62129722695761) (lf 8265096218100487585864) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1225023080250851340) (lf 3539313) (lf 7674593210272011567118) (lf 1225023080250851340)) (node (lf 1564861) (lf 1008922875703066708) (lf 1564861) (lf 1564861)) (node (lf 2056395) (lf 7527136367765052981292) (lf 2056395) (lf 2056395)) (node (lf 113039213249465437307715638) (lf 127553751547912) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 125905692565637) (lf 79172353679376) (lf 891802890870915108) (lf 125905692565637)) (node (lf 581699) (lf 7822194185559232315408) (lf 581699) (lf 581699)) (node (lf 1876069) (lf 7822284274044454305838) (lf 1876069) (lf 1876069)) (node (lf 1720444884832075838) (lf 138004547862550) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 11068532857727317475340) (lf 1116987276527599660) (lf 1153030369411907652) (lf 11068532857727317475340)) (node (lf 59928820162629) (lf 8265096187314162008080) (lf 59928820162629) (lf 59928820162629)) (node (lf 1117020816129425608) (lf 864791191529979958) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3326231) (lf 1130531063107223622) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1006739467) (lf 3359055) (lf 1044942872669356040) (lf 1006739467)) (node (lf 1098981675319574692) (lf 963875879145439267) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 16443416787) (lf 9371864816135868874792) (lf 16443416787) (lf 16443416787)) (node (lf 16577880243) (lf 9150593979034708475980) (lf 16577880243) (lf 16577880243))) (node (node (lf 5704425477) (lf 3187075) (lf 9076842997451894620174) (lf 5704425477)) (node (lf 1548349) (lf 1135024764781297750) (lf 1548349) (lf 1548349)) (node (lf 16980386013) (lf 8265060173910305767468) (lf 16980386013) (lf 16980386013)) (node (lf 9372063017957968232630) (lf 1130511268005314572) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 88859811120685952352403462) (lf 774711505823563816) (lf 8707908128071660404772) (lf 88859811120685952352403462)) (node (lf 7822338331541218279556) (lf 9150368766067990708240) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906676933) (lf 9150503890549486485550) (lf 15906676933) (lf 15906676933)) (node (lf 141304358969537) (lf 1130511269750145062) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 34637770711055) (lf 954858784151683107) (lf 1153035867104346182) (lf 34637770711055)) (node (lf 130306155323533) (lf 1143993478645940240) (lf 130306155323533) (lf 130306155323533)) (node (lf 68726792478797) (lf 9298122883533751631926) (lf 68726792478797) (lf 68726792478797)) (node (lf 3309861) (lf 140751448268880) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 548869) (lf 3309863) (lf 1130534363923857512) (lf 548869)) (node (lf 11142328842320922066958) (lf 1008901980485607470) (lf 1153056757825585222) (lf 11142328842320922066958)) (node (lf 8707800064226900869260) (lf 6715389554328785485864) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 68727060930637) (lf 1116992771199991862) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1155085) (lf 3391829) (lf 936857579513495560) (lf 1155085)) (node (lf 1499191) (lf 1008913531800387648) (lf 1499191) (lf 1499191)) (node (lf 1761367) (lf 9150548923247225389096) (lf 1761367) (lf 1761367)) (node (lf 66528306159669) (lf 1144026463994773580) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 3691175943) (lf 3441021) (lf 936838887815544852) (lf 3691175943)) (node (lf 4094074925) (lf 123156241973344) (lf 4094074925) (lf 4094074925)) (node (lf 17114603743) (lf 8265096202707324796972) (lf 17114603743) (lf 17114603743)) (node (lf 66528440393833) (lf 1062934733606715404) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 127004935774343) (lf 810740302842593320) (lf 1153052357497307172) (lf 127004935774343)) (node (lf 5839069255) (lf 7379508356586416799760) (lf 5839069255) (lf 5839069255)) (node (lf 1892455) (lf 9298113871936450363438) (lf 1892455) (lf 1892455)) (node (lf 141303956119745) (lf 1062940781927301158) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 1597579) (lf 3506479) (lf 140754334629998) (lf 1597579)) (node (lf 11745468561) (lf 900827139937992756) (lf 9076897092324469669996) (lf 11745468561)) (node (lf 1504262754050555918) (lf 783718701655769128) (lf 1504262754050555918) (lf 1504262754050555918)) (node (lf 9298226494919463764140) (lf 9150503900445091135552) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 918828891648401546) (lf 3440993) (lf 6051171644292049518604) (lf 918828891648401546)) (node (lf 104465887019174) (lf 1144021520621748288) (lf 104465887019174) (lf 104465887019174)) (node (lf 16711868617) (lf 8264925065921484406828) (lf 16711868617) (lf 16711868617)) (node (lf 139104933028053) (lf 9372081014206750490710) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 157234323701774) (lf 774698303698001936) (lf 1107976775717404694) (lf 157234323701774)) (node (lf 8523358271) (lf 138551552344176) (lf 8523358271) (lf 8523358271)) (node (lf 1843409) (lf 1144008871808729132) (lf 1843409) (lf 1843409)) (node (lf 17249018101) (lf 1062934733740933134) (lf 17249018101) (lf 17249018101))) (node (node (lf 31338833158153) (lf 1134999476013858856) (lf 1153052357631524902) (lf 31338833158153)) (node (lf 57729259986953) (lf 9150404794865009737744) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911047) (lf 9372080992216517935150) (lf 16040911047) (lf 16040911047)) (node (lf 3350935) (lf 138004547862584) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221798021) (lf 3522875) (lf 3758276616) (lf 13221798021)) (node (lf 7717953587) (lf 1144013269854871604) (lf 7717953587) (lf 7717953587)) (node (lf 62127843418129) (lf 819747498674798632) (lf 62127843418129) (lf 62127843418129)) (node (lf 140203773485231) (lf 9298167925027583557696) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 79174434898054) (lf 3342697) (lf 747675606019391502) (lf 79174434898054)) (node (lf 11511056563710617616424) (lf 1008918473160097859) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 1827037) (lf 7084369473998944649260) (lf 1827037) (lf 1827037)) (node (lf 69827109511255) (lf 90170355646472) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 24741763391493) (lf 918813493921341456) (lf 1044949469739221014) (lf 24741763391493)) (node (lf 1441187619047702584) (lf 8264898028930557345808) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1925351) (lf 7379517380278345973806) (lf 1925351) (lf 1925351)) (node (lf 14020088513050138345532) (lf 138005084798996) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 15772000427) (lf 918841537910636588) (lf 1071984262045827128) (lf 15772000427)) (node (lf 128107132035269) (lf 9150485859658302554128) (lf 128107132035269) (lf 128107132035269)) (node (lf 66527500509225) (lf 8265096207105371308084) (lf 66527500509225) (lf 66527500509225)) (node (lf 3408145) (lf 1130533261996294212) (lf 3408145) (lf 3408145)))) (node (node (node (lf 40133315338247) (lf 3211591) (lf 140748628738056) (lf 40133315338247)) (node (lf 31339638464533) (lf 1135014320695902262) (lf 31339638464533) (lf 31339638464533)) (node (lf 102158438002440724053245970) (lf 8265042157312772997160) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1657386792527921232) (lf 9298167929425630068808) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 114908697059469) (lf 3309941) (lf 1098956382189060110) (lf 114908697059469)) (node (lf 1564851) (lf 1117009263874179139) (lf 1564851) (lf 1564851)) (node (lf 6510321741) (lf 9150449846254446313516) (lf 6510321741) (lf 6510321741)) (node (lf 140204444672183) (lf 138004682096648) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 8412526037914533249156) (lf 1116971880478695440) (lf 140748494667812) (lf 8412526037914533249156)) (node (lf 1663171) (lf 9297933711458680799248) (lf 1663171) (lf 1663171)) (node (lf 7852630117) (lf 9298023799943902789678) (lf 7852630117) (lf 7852630117)) (node (lf 140204310388959) (lf 747687708499165220) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 12684992677) (lf 1144008871808360492) (lf 1153035866970128452) (lf 12684992677)) (node (lf 100344237589254090412032012) (lf 8265105194513416765456) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1117020815994978472) (lf 8265042165009354391606) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3490077) (lf 1130538759688732742) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244331) (lf 140754334580840) (lf 77978150488493595035746308)) (node (lf 11745452199) (lf 107214061568046) (lf 9003074071839315427408) (lf 11745452199)) (node (lf 7449747531) (lf 7822194198753371848744) (lf 7449747531) (lf 7449747531)) (node (lf 68726792233005) (lf 7527172407557188288576) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1140957189) (lf 3424599) (lf 140750776483848) (lf 1140957189)) (node (lf 65424767508519) (lf 107215269527616) (lf 65424767508519) (lf 65424767508519)) (node (lf 1540278906820018198) (lf 9371954888128416448552) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 68727597867061) (lf 9150593983432754987092) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1269907) (lf 3359103) (lf 1108015258624950292) (lf 1269907)) (node (lf 8389107757) (lf 1117015860944044099) (lf 8389107757) (lf 8389107757)) (node (lf 193520556802128) (lf 9371900847131911159852) (lf 193520556802128) (lf 193520556802128)) (node (lf 1693419988264583272) (lf 140747891376140) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 6715398561535624495238) (lf 900812289282998307) (lf 140748628885542) (lf 6715398561535624495238)) (node (lf 98531217821732469624815622) (lf 8264952072126085890064) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047274535) (lf 9150548926545760272430) (lf 7047274535) (lf 7047274535)) (node (lf 1157564758855778496) (lf 1130538757541249062) (lf 1157564758855778496) (lf 1157564758855778496)))) (node (node (node (lf 872488965) (lf 3522869) (lf 140753998143606) (lf 872488965)) (node (lf 12953428137) (lf 954870335466537012) (lf 1153056760912593012) (lf 12953428137)) (node (lf 7583965261) (lf 7084360464600666636328) (lf 7583965261) (lf 7583965261)) (node (lf 7584211051) (lf 8265096213702441074752) (lf 7584211051) (lf 7584211051))) (node (node (lf 1140973579) (lf 3539297) (lf 7674584201973245181964) (lf 1140973579)) (node (lf 135252682399910) (lf 1008916274136809507) (lf 135252682399910) (lf 135252682399910)) (node (lf 16711950549) (lf 9371729710346070769708) (lf 16711950549) (lf 16711950549)) (node (lf 139104664461525) (lf 9298276029010826690656) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 15101075601) (lf 783715955024183312) (lf 114354578456598) (lf 15101075601)) (node (lf 516143) (lf 1144050655733727352) (lf 516143) (lf 516143)) (node (lf 942181) (lf 6715425586424339398702) (lf 942181) (lf 942181)) (node (lf 2056315) (lf 140754333843470) (lf 2056315) (lf 2056315))) (node (node (lf 10920724715757726105608) (lf 1144021519011135528) (lf 936856480001851448) (lf 10920724715757726105608)) (node (lf 57729796874249) (lf 7527136352371890192400) (lf 57729796874249) (lf 57729796874249)) (node (lf 15503777959) (lf 9150404814656219037748) (lf 15503777959) (lf 15503777959)) (node (lf 3514795) (lf 138005084799032) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2617319431) (lf 3440961) (lf 127550328324104) (lf 2617319431)) (node (lf 12282405043) (lf 900819985864613942) (lf 12282405043) (lf 12282405043)) (node (lf 62128917192721) (lf 7379562412976084877352) (lf 62128917192721) (lf 62128917192721)) (node (lf 131407344877742) (lf 1144019866925006912) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 95667109314694) (lf 3162479) (lf 140747017994254) (lf 95667109314694)) (node (lf 499755) (lf 1117004870861127756) (lf 499755) (lf 499755)) (node (lf 1827027) (lf 7896026213243641315372) (lf 1827027) (lf 1827027)) (node (lf 66528440148023) (lf 8254849032) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 88255274378863047984037892) (lf 954870333050617872) (lf 140753058463766) (lf 88255274378863047984037892)) (node (lf 1581247) (lf 9371702673355143708688) (lf 1581247) (lf 1581247)) (node (lf 1990891) (lf 8264961095818015064110) (lf 1990891) (lf 1990891)) (node (lf 9445872513900345131228) (lf 137999849668630) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1417261) (lf 963864884028997667) (lf 140753326932024) (lf 1417261)) (node (lf 1663051) (lf 7896125277042280857616) (lf 1663051) (lf 1663051)) (node (lf 108807751456828358694338600) (lf 9298167918430513791028) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3178773) (lf 1130538759554515012) (lf 3178773) (lf 3178773)))) (node (node (node (lf 9740061023700435124228) (lf 3375433) (lf 127550328602632) (lf 9740061023700435124228)) (node (lf 93089501971846011145191444) (lf 900825483422752832) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1744981) (lf 9371846801737359360040) (lf 1744981) (lf 1744981)) (node (lf 7986896979) (lf 9298276015816687157320) (lf 7986896979) (lf 7986896979))) (node (node (lf 14026940557) (lf 3252619) (lf 1153029266276384782) (lf 14026940557)) (node (lf 1466539) (lf 1008923970718318627) (lf 1466539) (lf 1466539)) (node (lf 8389369941) (lf 8265042159511796252716) (lf 8389369941) (lf 8389369941)) (node (lf 140204310421719) (lf 17180876808) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 56628540153895) (lf 1134986279256612880) (lf 8560181053094384680996) (lf 56628540153895)) (node (lf 55531042086981) (lf 7084333429808762830864) (lf 55531042086981) (lf 55531042086981)) (node (lf 7852564517) (lf 900815590502498350) (lf 7852564517) (lf 7852564517)) (node (lf 9445881521099733975230) (lf 1130533259848810532) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 15906218125) (lf 819750800632234030) (lf 1153052359644790852) (lf 15906218125)) (node (lf 100344827939109294114897932) (lf 9371909838938003128336) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15906726059) (lf 9371846809433940754486) (lf 15906726059) (lf 15906726059)) (node (lf 3440927) (lf 1044949473161969744) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1335429) (lf 3391789) (lf 1108015261108060268) (lf 1335429)) (node (lf 16040452263) (lf 1144009973803499566) (lf 1153052360450097232) (lf 16040452263)) (node (lf 7449747471) (lf 9297933724652820332584) (lf 7449747471) (lf 7449747471)) (node (lf 139104127639725) (lf 900825486107148352) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 3020005381) (lf 3391835) (lf 1098992666072973320) (lf 3020005381)) (node (lf 65424633159703) (lf 1116999922857476160) (lf 65424633159703) (lf 65424633159703)) (node (lf 16577650887) (lf 9298275998224501112872) (lf 16577650887) (lf 16577650887)) (node (lf 68727329169461) (lf 9372062998708729348180) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 156136825323532) (lf 3473791) (lf 91263223513110) (lf 156136825323532)) (node (lf 16980123837) (lf 1135030264486920288) (lf 16980123837) (lf 16980123837)) (node (lf 23623114832) (lf 9298122878036193493036) (lf 23623114832) (lf 23623114832)) (node (lf 1693419988130267192) (lf 1130494775464869902) (lf 1693419988130267192) (lf 1693419988130267192))) (node (node (lf 8486322024707295297670) (lf 918841537642201128) (lf 8781587019075087368230) (lf 8486322024707295297670)) (node (lf 8486466154191170060422) (lf 9371756716550672252944) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7986798663) (lf 9150593962542034059310) (lf 7986798663) (lf 7986798663)) (node (lf 3195139) (lf 138001863180344) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1409392645) (lf 3178809) (lf 738668406630367240) (lf 1409392645)) (node (lf 864786797510852752) (lf 1008905283517022260) (lf 864786797510852752) (lf 864786797510852752)) (node (lf 5436416017) (lf 8264952085320225423400) (lf 5436416017) (lf 5436416017)) (node (lf 8523751535) (lf 9371900858127027437632) (lf 8523751535) (lf 8523751535))) (node (node (lf 139279) (lf 3260771) (lf 1153029266142167052) (lf 139279)) (node (lf 66524279136309) (lf 1117002666804314179) (lf 66524279136309) (lf 66524279136309)) (node (lf 1843401) (lf 7527082324569524437036) (lf 1843401) (lf 1843401)) (node (lf 9298276040563618513108) (lf 1144050653250650224) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 352291) (lf 810737552788455440) (lf 1044942872669356054) (lf 352291)) (node (lf 12953575599) (lf 6346436645261274316816) (lf 12953575599) (lf 12953575599)) (node (lf 876611) (lf 7822230230848925761582) (lf 876611) (lf 876611)) (node (lf 1007723) (lf 16844783636) (lf 1007723) (lf 1007723))) (node (node (lf 128104447402149) (lf 810742501865848876) (lf 1044943972181000248) (lf 128104447402149)) (node (lf 12101532530700077006856) (lf 864770300809052176) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 62129454243881) (lf 8265006135112823734324) (lf 62129454243881) (lf 62129454243881)) (node (lf 3211529) (lf 17181925432) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4764852231) (lf 3547567) (lf 1044925280483049480) (lf 4764852231)) (node (lf 16308953267) (lf 963870386754863158) (lf 16308953267) (lf 16308953267)) (node (lf 123159329734856) (lf 8265006128515753967656) (lf 123159329734856) (lf 123159329734856)) (node (lf 62129856946281) (lf 8265060189303468556360) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 44531361898505) (lf 3457393) (lf 8781388847497343172622) (lf 44531361898505)) (node (lf 1007679) (lf 963886874261880899) (lf 1007679) (lf 1007679)) (node (lf 1728715) (lf 9297978762848117375020) (lf 1728715) (lf 1728715)) (node (lf 69826975031351) (lf 114359611817992) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 125906229469349) (lf 1008895936393117712) (lf 8560036937906308562980) (lf 125906229469349)) (node (lf 2105537) (lf 7084324422609508073488) (lf 2105537) (lf 2105537)) (node (lf 1990819) (lf 9371765740242601426990) (lf 1990819) (lf 1990819)) (node (lf 9335178535360133824700) (lf 138002668584982) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 59926403915789) (lf 1008913530458210348) (lf 7674737355146901635140) (lf 59926403915789)) (node (lf 1053954476615417994) (lf 9298077826646756917264) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 136904835899561) (lf 7822284278442500816950) (lf 136904835899561) (lf 136904835899561)) (node (lf 3211543) (lf 936857584546742342) (lf 3211543) (lf 3211543)))) (node (node (node (lf 9740205152083120300038) (lf 3457357) (lf 17180327944) (lf 9740205152083120300038)) (node (lf 134702322573477) (lf 918841539252813888) (lf 134702322573477) (lf 134702322573477)) (node (lf 12544200348022960848916) (lf 918826690477129768) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16443662547) (lf 8265105227498765598796) (lf 16443662547) (lf 16443662547))) (node (node (lf 3556941843) (lf 3424633) (lf 8781587005880947834894) (lf 3556941843)) (node (lf 2056363) (lf 117660831318102) (lf 2056363) (lf 2056363)) (node (lf 1024093) (lf 9371846803936382615596) (lf 1024093) (lf 1024093)) (node (lf 140204310192311) (lf 137998104707084) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 88859811120685952419553314) (lf 1143993478645571600) (lf 9002947946860493013028) (lf 88859811120685952419553314)) (node (lf 97926681115943859833552900) (lf 7895990169053459496976) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638241477) (lf 7896125293534955274286) (lf 15638241477) (lf 15638241477)) (node (lf 141304359002337) (lf 140754334023716) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 25841409253391) (lf 878307492130979886) (lf 8781587036667273412678) (lf 25841409253391)) (node (lf 121510062301381) (lf 9371954874934276915216) (lf 121510062301381) (lf 121510062301381)) (node (lf 68727060930667) (lf 8265096208204882935862) (lf 68727060930667) (lf 68727060930667)) (node (lf 3178789) (lf 1130534362313244752) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1335431) (lf 3359023) (lf 140754334613612) (lf 1335431)) (node (lf 131403384938639) (lf 864790088797028387) (lf 1153052362060709992) (lf 131403384938639)) (node (lf 7449665551) (lf 7084333443002902364200) (lf 7449665551) (lf 7449665551)) (node (lf 1135037413930598604) (lf 7822338327135587500096) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 112711552868493) (lf 3539291) (lf 140753058463752) (lf 112711552868493)) (node (lf 93696104703966975552176150) (lf 1135014321366990912) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 16711868629) (lf 7379481350381815316524) (lf 16711868629) (lf 16711868629)) (node (lf 136905641320629) (lf 9371954913417183887446) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 157234323701774) (lf 116561319460899) (lf 1044926379994693654) (lf 157234323701774)) (node (lf 1564735) (lf 1144037463741677664) (lf 1564735) (lf 1564735)) (node (lf 17248821469) (lf 9298167914032467279916) (lf 17248821469) (lf 17248821469)) (node (lf 141303956300009) (lf 936833944174329870) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 57727112241189) (lf 1008898681950724136) (lf 8707908129171172032550) (lf 57727112241189)) (node (lf 57729259987013) (lf 7822239221555506102288) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577798375) (lf 1135002771931398190) (lf 16577798375) (lf 16577798375)) (node (lf 3285391) (lf 138002668585016) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630683653) (lf 3359035) (lf 1071934784021839880) (lf 4630683653)) (node (lf 105564794585232) (lf 107214464221236) (lf 105564794585232) (lf 105564794585232)) (node (lf 53331750395977) (lf 7527091329569755938856) (lf 53331750395977) (lf 53331750395977)) (node (lf 7449960495) (lf 9298122889031309770816) (lf 7449960495) (lf 7449960495))) (node (node (lf 3154239495) (lf 3211625) (lf 1153035863212032012) (lf 3154239495)) (node (lf 35737953542185) (lf 954875284275494988) (lf 35737953542185) (lf 35737953542185)) (node (lf 761939) (lf 810742498443296812) (lf 761939) (lf 761939)) (node (lf 2023543) (lf 85221680726024) (lf 2023543) (lf 2023543))) (node (node (lf 1400995) (lf 878307490117713936) (lf 1071965570347876374) (lf 1400995)) (node (lf 17114325167) (lf 7379454313390888255504) (lf 17114325167) (lf 17114325167)) (node (lf 1925349) (lf 9150395804158429397038) (lf 1925349) (lf 1925349)) (node (lf 2056427) (lf 138004279394324) (lf 2056427) (lf 2056427))) (node (node (lf 1400875) (lf 864785697394393132) (lf 1071971067906097208) (lf 1400875)) (node (lf 14027399367) (lf 7527172381168909221904) (lf 14027399367) (lf 14027399367)) (node (lf 57731139051561) (lf 9371810779537410097204) (lf 57731139051561) (lf 57731139051561)) (node (lf 3358987) (lf 1130517868833275972) (lf 3358987) (lf 3358987)))) (node (node (node (lf 11208351879) (lf 3260741) (lf 891803990382395400) (lf 11208351879)) (node (lf 31339638579221) (lf 100066497790006) (lf 31339638579221) (lf 31339638579221)) (node (lf 123159329702032) (lf 9371810772940340330536) (lf 123159329702032) (lf 123159329702032)) (node (lf 13577312605488510992464) (lf 954873079682203720) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1225023080250851336) (lf 3391859) (lf 8781397854696597929998) (lf 1225023080250851336)) (node (lf 1548467) (lf 1008922871206674499) (lf 1548467) (lf 1548467)) (node (lf 1663131) (lf 7822284272944942678060) (lf 1663131) (lf 1663131)) (node (lf 140204444672243) (lf 138004279394312) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 125906229436549) (lf 89619862257680) (lf 936838887815708708) (lf 125906229436549)) (node (lf 614467) (lf 7895981161854204739600) (lf 614467) (lf 614467)) (node (lf 7315726437) (lf 7896071250339426730030) (lf 7315726437) (lf 7315726437)) (node (lf 14093884496544902529086) (lf 138004682096662) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 11068532865973856059404) (lf 1116999921515298860) (lf 8560226106682844512324) (lf 11068532865973856059404)) (node (lf 44535388872717) (lf 954842293356625936) (lf 44535388872717) (lf 44535388872717)) (node (lf 1117020816129425576) (lf 9150449851752004452406) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3375389) (lf 1062958374113345606) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2885787659) (lf 3457359) (lf 1071964470836232200) (lf 2885787659)) (node (lf 134153036538034) (lf 963875879145463872) (lf 134153036538034) (lf 134153036538034)) (node (lf 14832804037) (lf 8265096200508301541416) (lf 14832804037) (lf 14832804037)) (node (lf 9224480056519836713138) (lf 9298167931624653324364) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5704687637) (lf 3219847) (lf 1153049057485979662) (lf 5704687637)) (node (lf 4362575925) (lf 1135024766928781398) (lf 4362575925) (lf 4362575925)) (node (lf 14832804045) (lf 918828889500385324) (lf 14832804045) (lf 14832804045)) (node (lf 9150697582724241866934) (lf 1130512367516958732) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 100617059377319) (lf 878296496611885096) (lf 1153049058962374692) (lf 100617059377319)) (node (lf 8412634141899923931268) (lf 9297942718657935556624) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906676901) (lf 9371864819434403758126) (lf 15906676901) (lf 15906676901)) (node (lf 141304358772929) (lf 1130512369261789222) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 61027123585063) (lf 954870335063883822) (lf 9076843028238220197958) (lf 61027123585063)) (node (lf 130306960629957) (lf 9298275985030361579536) (lf 130306960629957) (lf 130306960629957)) (node (lf 68726792478765) (lf 1008906379606097974) (lf 68726792478765) (lf 68726792478765)) (node (lf 3326245) (lf 140754334384208) (lf 3326245) (lf 3326245)))))) (node (node (node (node (node (lf 286727) (lf 3326247) (lf 1130537662458789992) (lf 286727)) (node (lf 11142328850567594852366) (lf 1008913530592428078) (lf 8707908152260916215888) (lf 11142328850567594852366)) (node (lf 8707854109071898132620) (lf 7084324435803647606824) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 68727060930605) (lf 1135007169977909302) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1140957195) (lf 3424597) (lf 1044943972181000200) (lf 1140957195)) (node (lf 31339772796967) (lf 105560632983587) (lf 31339772796967) (lf 31339772796967)) (node (lf 65426781003799) (lf 1008898683024703528) (lf 65426781003799) (lf 65426781003799)) (node (lf 68727329415253) (lf 9372062994310682837068) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 5838659591) (lf 3473789) (lf 140748494503956) (lf 5838659591)) (node (lf 499765) (lf 123152819290179) (lf 499765) (lf 499765)) (node (lf 17114587351) (lf 954857686519414828) (lf 17114587351) (lf 17114587351)) (node (lf 66528440393785) (lf 1130533258238197772) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 100617059360903) (lf 878300894658461736) (lf 936839987327336486) (lf 100617059360903)) (node (lf 6912925767) (lf 7527082309176361648144) (lf 6912925767) (lf 6912925767)) (node (lf 7449944167) (lf 9371900848231422787630) (lf 7449944167) (lf 7449944167)) (node (lf 1157564759124410592) (lf 1130533259983028262) (lf 1157564759124410592) (lf 1157564759124410592)))) (node (node (node (lf 1597587) (lf 3277107) (lf 1130538762775740532) (lf 1597587)) (node (lf 12953444521) (lf 918841538447507508) (lf 1153055660864077932) (lf 12953444521)) (node (lf 1712209) (lf 9150368779262130241576) (lf 1712209) (lf 1712209)) (node (lf 1135037413527748780) (lf 9298077853035035983936) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 918828891447050372) (lf 3473761) (lf 8559928838321111941132) (lf 918828891447050372)) (node (lf 1107989974220161190) (lf 918844288233209928) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1761481) (lf 783720900679024684) (lf 1761481) (lf 1761481)) (node (lf 139104933028021) (lf 1117015860944175200) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1581201) (lf 774708755769425936) (lf 140748628738070) (lf 1581201)) (node (lf 4228309039) (lf 139648916504688) (lf 4228309039) (lf 4228309039)) (node (lf 2105569) (lf 9298276000423524368428) (lf 2105569) (lf 2105569)) (node (lf 16712114409) (lf 1130533258372415502) (lf 16712114409) (lf 16712114409))) (node (node (lf 57728185999397) (lf 1135014319756378152) (lf 1153055656166457382) (lf 57728185999397)) (node (lf 57729796874309) (lf 9297978747454954586128) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911015) (lf 7084369478396991160372) (lf 16040911015) (lf 16040911015)) (node (lf 3416479) (lf 130852286480440) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1105927) (lf 3350935) (lf 107756703105032) (lf 1105927)) (node (lf 3691405331) (lf 864791188308672547) (lf 3691405331) (lf 3691405331)) (node (lf 62128917192777) (lf 9150404808059149271080) (lf 62128917192777) (lf 62128917192777)) (node (lf 140203773452463) (lf 9371954901322555981888) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 783705509597364358) (lf 3178861) (lf 882783596853772302) (lf 783705509597364358)) (node (lf 11511308765289750364200) (lf 1008918479804039244) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 1810635) (lf 7379517379178834346028) (lf 1810635) (lf 1810635)) (node (lf 69827109511223) (lf 91269867290632) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 29139809902597) (lf 918841536031588368) (lf 1098992666072973334) (lf 29139809902597)) (node (lf 175926223028284) (lf 756683909751963664) (lf 175926223028284) (lf 175926223028284)) (node (lf 1990887) (lf 7527091332868290822190) (lf 1990887) (lf 1990887)) (node (lf 114852565098911132447113276) (lf 138005219033108) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 11745452171) (lf 954857684640038947) (lf 140753058463800) (lf 11745452171)) (node (lf 15638012101) (lf 9298059812248247402512) (lf 15638012101) (lf 15638012101)) (node (lf 108807751488355205487820872) (lf 8265105214304626065460) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3457297) (lf 1130534361507938372) (lf 3457297) (lf 3457297)))) (node (node (node (lf 40134925950983) (lf 3260743) (lf 107756703383560) (lf 40134925950983)) (node (lf 64325255864357) (lf 1144014371850010678) (lf 64325255864357) (lf 64325255864357)) (node (lf 16309199059) (lf 900812291967615016) (lf 16309199059) (lf 16309199059)) (node (lf 1990771) (lf 9371954905720602493000) (lf 1990771) (lf 1990771))) (node (node (lf 1187983) (lf 3342709) (lf 140747018272782) (lf 1187983)) (node (lf 1564843) (lf 1135023665269669972) (lf 1564843) (lf 1564843)) (node (lf 8389402717) (lf 9298023798844391161900) (lf 8389402717) (lf 8389402717)) (node (lf 136905775440087) (lf 138005084798984) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 8412526040113556504708) (lf 1116999919636250640) (lf 7674728330355460833316) (lf 8412526040113556504708)) (node (lf 1728707) (lf 9371720687753653223440) (lf 1728707) (lf 1728707)) (node (lf 7315693637) (lf 9371810776238875213870) (lf 7315693637) (lf 7315693637)) (node (lf 140204310388927) (lf 90170355810340) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 11611185293) (lf 1144021519279570988) (lf 9076843027138708570180) (lf 11611185293)) (node (lf 100344827885064449117683724) (lf 963849492611383312) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7449976939) (lf 900819988549009462) (lf 7449976939) (lf 7449976939)) (node (lf 3522845) (lf 140750777180230) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1106053) (lf 3309867) (lf 1071986464089030764) (lf 1106053)) (node (lf 16040452267) (lf 1116999921649516590) (lf 9076861048134287851600) (lf 16040452267)) (node (lf 5436432399) (lf 7895981175048344272936) (lf 5436432399) (lf 5436432399)) (node (lf 110016824881924623630630988) (lf 7822320312737077985344) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 3020038157) (lf 3490135) (lf 1044949469739221000) (lf 3020038157)) (node (lf 65424767508503) (lf 1116998268757737507) (lf 65424767508503) (lf 65424767508503)) (node (lf 1540295949585891350) (lf 1116985074618597416) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 66528306044981) (lf 9298167936022699835476) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 1269899) (lf 3383707) (lf 140753326931988) (lf 1269899)) (node (lf 1024061) (lf 1117015865977405536) (lf 1024061) (lf 1024061)) (node (lf 193520556802128) (lf 8265105209906579554348) (lf 193520556802128) (lf 193520556802128)) (node (lf 13872496543863466164280) (lf 140754333827084) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 8486322024707362447522) (lf 900827139132686376) (lf 7674728331454972461094) (lf 8486322024707362447522)) (node (lf 1035945575462789314) (lf 810727105280507920) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7986864231) (lf 9298122879135705120814) (lf 7986864231) (lf 7986864231)) (node (lf 1157563659344150720) (lf 140748629696550) (lf 1157563659344150720) (lf 1157563659344150720)))) (node (node (node (lf 1409359877) (lf 3359031) (lf 140754334695542) (lf 1409359877)) (node (lf 11611218065) (lf 963869282075697204) (lf 11611218065) (lf 11611218065)) (node (lf 5436448785) (lf 7379508369780556333096) (lf 5436448785) (lf 5436448785)) (node (lf 69826572574823) (lf 954868681635692608) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1140973575) (lf 3162467) (lf 1153011673955860492) (lf 1140973575)) (node (lf 1107989974220161190) (lf 1008916274136809539) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1843413) (lf 6715425585324827770924) (lf 1843413) (lf 1843413)) (node (lf 139104664461493) (lf 9372063005305799114848) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 15033958544) (lf 783705504496336912) (lf 17180327958) (lf 15033958544)) (node (lf 8523341871) (lf 1144050653250650179) (lf 8523341871) (lf 8523341871)) (node (lf 827459) (lf 7084360467899201519662) (lf 827459) (lf 827459)) (node (lf 1024123) (lf 16844505108) (lf 1024123) (lf 1024123))) (node (node (lf 10920940896786378440740) (lf 783720896249823267) (lf 1044942872669356088) (lf 10920940896786378440740)) (node (lf 12101532530700077023300) (lf 7822284257551779889168) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 9076870068535266164902) (lf 7379562419573154644020) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3547567) (lf 138005219033144) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4764803079) (lf 3473729) (lf 747687700647411720) (lf 4764803079)) (node (lf 12148170899) (lf 900827140072210486) (lf 12148170899) (lf 12148170899)) (node (lf 123709085556937) (lf 7527136365566029725736) (lf 123709085556937) (lf 123709085556937)) (node (lf 139654017663150) (lf 9298276011418640646208) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 1187857) (lf 3285391) (lf 738668407972724750) (lf 1187857)) (node (lf 1007677) (lf 1135019267223158860) (lf 1007677) (lf 1007677)) (node (lf 1827019) (lf 8264961094718503436332) (lf 1827019) (lf 1827019)) (node (lf 69826975260759) (lf 16844783624) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 88255274414891845003001860) (lf 963849490866135056) (lf 1108015258624950294) (lf 88255274414891845003001860)) (node (lf 17248559295) (lf 6420241635954756255760) (lf 17248559295) (lf 17248559295)) (node (lf 1925315) (lf 819750797209681966) (lf 1925315) (lf 1925315)) (node (lf 9445872513900345131196) (lf 16844783638) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 24741897609229) (lf 1008900880973791267) (lf 140753461166136) (lf 24741897609229)) (node (lf 630859) (lf 8265060158517142978576) (lf 630859) (lf 630859)) (node (lf 108807751488355205487591464) (lf 9371954894725486215220) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3195157) (lf 140750642962500) (lf 3195157) (lf 3195157)))) (node (node (node (lf 9740205138888510980100) (lf 3424585) (lf 129749620293640) (lf 9740205138888510980100)) (node (lf 93091568025198314593337380) (lf 900827140743299136) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 46734814781461) (lf 7822338313941447966760) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986896947) (lf 9372062992111659581512) (lf 7986896947) (lf 7986896947))) (node (node (lf 14026940557) (lf 3277175) (lf 7674737325460087685134) (lf 14026940557)) (node (lf 1466523) (lf 1008923970718318659) (lf 1466523) (lf 1466523)) (node (lf 761941) (lf 900814490990870572) (lf 761941) (lf 761941)) (node (lf 140204310421687) (lf 17181925384) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 30239724199943) (lf 1135014318145765392) (lf 8560226089090658467876) (lf 30239724199943)) (node (lf 46734412128261) (lf 7379481334988652527632) (lf 46734412128261) (lf 46734412128261)) (node (lf 6778560549) (lf 9150485876150976970798) (lf 6778560549) (lf 6778560549)) (node (lf 9445881521099197104318) (lf 1130534359360454692) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 130303739076749) (lf 878301994572759086) (lf 1153055658179723332) (lf 130303739076749)) (node (lf 114912724082885) (lf 1008885488885170192) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040943787) (lf 7822338321638029361206) (lf 16040943787) (lf 16040943787)) (node (lf 3473695) (lf 1130531063778312272) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1597573) (lf 3440941) (lf 1108015258960576620) (lf 1597573)) (node (lf 12819226767) (lf 1144009971319988270) (lf 1153055658985029712) (lf 12819226767)) (node (lf 7449698375) (lf 9371720700947792756776) (lf 7449698375) (lf 7449698375)) (node (lf 139104127590605) (lf 9150485886046581620800) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 5167489029) (lf 3440987) (lf 1107999865461932040) (lf 5167489029)) (node (lf 93694038668630720082395158) (lf 1135012667535654947) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1108007568553951430) (lf 6641611587432091074604) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 112434676557187077582389300) (lf 1008923971792142422) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 156136825651220) (lf 3506559) (lf 882796790993436694) (lf 156136825651220)) (node (lf 12685058221) (lf 1144037459110920227) (lf 12685058221) (lf 12685058221)) (node (lf 1843423) (lf 9371909854331165917228) (lf 1843423) (lf 1843423)) (node (lf 141303956300021) (lf 85221681070094) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 1384489) (lf 954870334661230632) (lf 9002947947960004640806) (lf 1384489)) (node (lf 1035945575395639430) (lf 7084369458605781860368) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7986798631) (lf 9298167915131978907694) (lf 7986798631) (lf 7986798631)) (node (lf 3219847) (lf 108859906113592) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2483134469) (lf 3211577) (lf 78069083783176) (lf 2483134469)) (node (lf 105564794618024) (lf 1008905279020490804) (lf 105564794618024) (lf 105564794618024)) (node (lf 7584096337) (lf 810740299420041256) (lf 7584096337) (lf 7584096337)) (node (lf 69826572574767) (lf 8265105220901695832128) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 3154255887) (lf 3309923) (lf 7674737324360576057356) (lf 3154255887)) (node (lf 35737953558569) (lf 1117002671837872200) (lf 35737953558569) (lf 35737953558569)) (node (lf 2040033) (lf 7822230229749414133804) (lf 2040033) (lf 2040033)) (node (lf 9298276040563618513076) (lf 129752774959212) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 417827) (lf 819744752043212816) (lf 936857579513495574) (lf 417827)) (node (lf 17114341567) (lf 6420223621556246741008) (lf 17114341567) (lf 17114341567)) (node (lf 942147) (lf 7896017207143898185774) (lf 942147) (lf 942147)) (node (lf 2072827) (lf 138001863180308) (lf 2072827) (lf 2072827))) (node (node (lf 15637749927) (lf 819749693805658147) (lf 140750776483896) (lf 15637749927)) (node (lf 114912455614661) (lf 9150449830861283524624) (lf 114912455614661) (lf 114912455614661)) (node (lf 66528037642341) (lf 864790092018352180) (lf 66528037642341) (lf 66528037642341)) (node (lf 3260681) (lf 891820488761327684) (lf 3260681) (lf 3260681)))) (node (node (node (lf 2617434119) (lf 3178821) (lf 1062939679260966920) (lf 2617434119)) (node (lf 8929043885775664726162) (lf 963870381587324982) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1008921229187940496) (lf 864783494948585512) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 62129856946257) (lf 918844282663174216) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 44531361882121) (lf 3482023) (lf 1153011674090078222) (lf 44531361882121)) (node (lf 417835) (lf 963886881576763476) (lf 417835) (lf 417835)) (node (lf 2056403) (lf 9371765739143089799212) (lf 2056403) (lf 2056403)) (node (lf 113039213253971786519593014) (lf 114357464334344) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 99517413499013) (lf 1008885487811190800) (lf 8707610890496253411364) (lf 99517413499013)) (node (lf 1597507) (lf 7379472327789397770256) (lf 1597507) (lf 1597507)) (node (lf 1597603) (lf 7379562416274619760686) (lf 1597603) (lf 1597603)) (node (lf 2089087) (lf 138004279394326) (lf 2089087) (lf 2089087))) (node (node (lf 11068316684945203691532) (lf 94568939651116) (lf 8560181070686570725444) (lf 11068316684945203691532)) (node (lf 1679437) (lf 9371864802941729341456) (lf 1679437) (lf 1679437)) (node (lf 128108474212521) (lf 7896071254737473241142) (lf 128108474212521) (lf 128108474212521)) (node (lf 3277079) (lf 1130517868967493702) (lf 3277079) (lf 3277079)))) (node (node (node (lf 9740205152083120300036) (lf 3490125) (lf 891820483057057800) (lf 9740205152083120300036)) (node (lf 134702859460773) (lf 954868679756505152) (lf 134702859460773) (lf 134702859460773)) (node (lf 12544308438262509879316) (lf 9150503887250951602216) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16443662515) (lf 963882477960216652) (lf 16443662515) (lf 16443662515))) (node (node (lf 5704425491) (lf 3449251) (lf 9076734911060837531662) (lf 5704425491)) (node (lf 2056347) (lf 1117010366271782998) (lf 2056347) (lf 2056347)) (node (lf 15101305045) (lf 7822338316140471222316) (lf 15101305045) (lf 15101305045)) (node (lf 9372063017957968363734) (lf 85221546852364) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 88859811084653856798556166) (lf 1144021517400522768) (lf 9076734923155465437220) (lf 88859811084653856798556166)) (node (lf 117111747322053) (lf 8264925050528321617936) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638241445) (lf 8265060175009817395246) (lf 15638241445) (lf 15638241445)) (node (lf 141304359002305) (lf 91269867438118) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 61026049810471) (lf 900827139535339566) (lf 9002947965552190685254) (lf 61026049810471)) (node (lf 130306155323589) (lf 1116971880479064080) (lf 130306155323589) (lf 130306155323589)) (node (lf 62129722712141) (lf 8265105215404137693238) (lf 62129722712141) (lf 62129722712141)) (node (lf 3195173) (lf 1130537660848177232) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1597575) (lf 3408175) (lf 1130537662861443182) (lf 1597575)) (node (lf 8781505959233624260750) (lf 864790088998453300) (lf 1153055660595642472) (lf 8781505959233624260750)) (node (lf 1504262754050588742) (lf 7379481348182792060968) (lf 1504262754050588742) (lf 1504262754050588742)) (node (lf 1135037413930598572) (lf 7896125303430559924288) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 774698310208405636) (lf 3318163) (lf 1108015258624950280) (lf 774698310208405636)) (node (lf 93696104730989123407757334) (lf 1144019866924613667) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1761493) (lf 7527055302971760164908) (lf 1761493) (lf 1761493)) (node (lf 139104664576213) (lf 1117010363386036310) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 19193315342) (lf 123158389325859) (lf 1062940778772611094) (lf 19193315342)) (node (lf 4362592311) (lf 136350381572208) (lf 4362592311) (lf 4362592311)) (node (lf 1843421) (lf 9371954890327439704108) (lf 1843421) (lf 1843421)) (node (lf 17249018103) (lf 1130517865209397262) (lf 17249018103) (lf 17249018103))) (node (node (lf 31338833174537) (lf 1008913530189774888) (lf 1153049059096592422) (lf 31338833174537)) (node (lf 40136939708425) (lf 7896026197850478526480) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257863) (lf 1144009971320356910) (lf 15638257863) (lf 15638257863)) (node (lf 3293443) (lf 127553751547960) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630814725) (lf 3391803) (lf 140747017928712) (lf 4630814725)) (node (lf 105564660367504) (lf 1116991674574110772) (lf 105564660367504) (lf 105564660367504)) (node (lf 62127843418185) (lf 7822239234749645635624) (lf 62127843418185) (lf 62127843418185)) (node (lf 69826438291503) (lf 9371909865326282195008) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 122887) (lf 3228009) (lf 1153049057351761932) (lf 122887)) (node (lf 66524816023605) (lf 963882483530252364) (lf 66524816023605) (lf 66524816023605)) (node (lf 761931) (lf 9150395803058917769260) (lf 761931) (lf 761931)) (node (lf 69827109511283) (lf 137998238859272) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 1466531) (lf 900799095143424016) (lf 1098987168514752534) (lf 1466531)) (node (lf 1581121) (lf 7527028265980833103888) (lf 1581121) (lf 1581121)) (node (lf 1990885) (lf 9297969756748374245422) (lf 1990885) (lf 1990885)) (node (lf 2072701) (lf 129752774836244) (lf 2072701) (lf 2072701))) (node (node (lf 3154485291) (lf 878307491996762156) (lf 1098992666072973368) (lf 3154485291)) (node (lf 128107132035271) (lf 7822320286348798918672) (lf 128107132035271) (lf 128107132035271)) (node (lf 66528037642313) (lf 7896107282434980642868) (lf 66528037642313) (lf 66528037642313)) (node (lf 3178765) (lf 1044942876092203076) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13355835527) (lf 3293509) (lf 936839987327189000) (lf 13355835527)) (node (lf 64325255864371) (lf 107214598438966) (lf 64325255864371) (lf 64325255864371)) (node (lf 1008921229187940496) (lf 7527172394363048755240) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1657386792662171752) (lf 8265105225299742343240) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1225023080250834952) (lf 3178869) (lf 1153012773601722382) (lf 1225023080250834952)) (node (lf 1548459) (lf 1008922877850550356) (lf 1548459) (lf 1548459)) (node (lf 9224371956932425629850) (lf 7896071249239915102252) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 136905775538359) (lf 129752774836232) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 6641602578041397330052) (lf 79172353941520) (lf 1044925280483213348) (lf 6641602578041397330052)) (node (lf 680003) (lf 8264916043329066860560) (lf 680003) (lf 680003)) (node (lf 7852597349) (lf 8265006131814288850990) (lf 7852597349) (lf 7852597349)) (node (lf 141304358953199) (lf 138005084798998) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 11068532865973856010252) (lf 1135001675037114412) (lf 8707800059272789360708) (lf 11068532865973856010252)) (node (lf 59928820162573) (lf 9150539902853831098384) (lf 59928820162573) (lf 59928820162573)) (node (lf 1049465172316979368) (lf 9298023804341949300790) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3391773) (lf 1130533262130511942) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2885804043) (lf 3490127) (lf 1098986069003108360) (lf 2885804043)) (node (lf 134152566751396) (lf 963877535526600768) (lf 134152566751396) (lf 134152566751396)) (node (lf 16443482325) (lf 954855487496159272) (lf 16443482325) (lf 16443482325)) (node (lf 2007157) (lf 9371954907919625748556) (lf 2007157) (lf 2007157))) (node (node (lf 10182981059645083369476) (lf 3375485) (lf 9076861011850404134926) (lf 10182981059645083369476)) (node (lf 4362575917) (lf 1144031964036055126) (lf 4362575917) (lf 4362575917)) (node (lf 16980353237) (lf 9150503889449974857772) (lf 16980353237) (lf 16980353237)) (node (lf 9372063017957162926262) (lf 936833944040112140) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 127005338443943) (lf 783718697226534947) (lf 9003074047650059616292) (lf 127005338443943)) (node (lf 8412670170696942895236) (lf 9371729694952907980816) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443547845) (lf 8265096203806836424750) (lf 16443547845) (lf 16443547845)) (node (lf 141304224751841) (lf 1130517866820010022) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 61026049777679) (lf 963865983540641827) (lf 1153049061244076102) (lf 61026049777679)) (node (lf 130305886822541) (lf 9372062961325334003728) (lf 130305886822541) (lf 130305886822541)) (node (lf 68727060930661) (lf 9150593966940080570422) (lf 68727060930661) (lf 68727060930661)) (node (lf 3162407) (lf 1062977065811017832) (lf 3162407) (lf 3162407)))))))
set_option maxRecDepth 524288 in
private def p36477 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44f4327912b000e1c2430740078096032c0278047009a446402490c904264b3489c813b00ca44f42d381910c9e001c2c4860fa2821d7c8a140658096032c02780d7226e0194067879d2256183c41cc52508b9183e381804b009e011c02691190092432410992cd22721c2c89f91430a4a0f0c1aa878f22621cfc3a4913b07c2179c32a860e8f3b012c065804f008e013488c80492192084c96691390b0e033c00381952285085e19d876a832b0d5411e40078096032c0278047009a446402490c904264b3489c819500c601940678007000206cc888912b0ac6173445e88c10f2e1e743fb8839029a0b240e6833f0475032e06b804b009a011c1b180cb223616b41cb84a710f9032e02692f90096011c02490c5019e032c6f4804d25f2012c02490c5042e1c0c026804b008e49ec88e911525f61c2c3849123224a12542d492a89bd3013497c804b008e012486280cf0196013497c804b0092431410b8de925f7011c1b182ad0b5212541cb4de9808e06540328363077a0e442548de8a5f3011c97bc5ad077a21f297ac3bf0bc54bc624a8394a5db14a409752e78a1604ba966c13b0b4206dc0c8452d8db214b42e651218ae6177288fc24d054d445e1818346906f4adc41b50c7839a08ea457c2ff24851dc639c87708c870cfc09743d3919e20e20cac28501ae018c032804b009a013c0248047000e00041e98643226e43248989119042604ec0ca818d0a7615142c285ab0b4206cc8a09139222244ac2b187090b9a22f43cb87f7029a07340ea92f12275190e142804b009a0124023864322364b9c9664643850a033c025804d0092011c4579117218a0edc43e85a50b52448489292ed223e032c026804b008e49ec88e806300ca07cc3218709222922be0258049008e16b496688af218d4bce1b08139008a00a2978c3f70c41148629083f508ad4bbe2bd83fd06f14bb61fb8458a5d723f43e748e5862204ba3d0c7a111c9233695b88bc915f0edc43e47938b0601141be46438b1e0024003855d0caa179c2e688bb0f2622bc46685390da2190a3fec89f10bd0f4e1e9828500c60194025804d009e011c9759119027606540c685ab0b4e16840d99141227a44e488887fd22554bae14283d3019e012c0268049008e4b3406490c4a56f23f43fb47fd8e121ff2954c6730df949ee1df859f10f91ff62c38561000e000495485cd012623140a687a58f4a1ff2108c211041a0be21e9c3d301ae012c026804925cd0f4e1e980cf08b20124027804d009649ea3f4d2b70fd14ba61b18390a5cf432c109911aa4f749ec1de9118a4f7084c1de90c887a7023c1e9487d86c60e4a1e9c87d01ae021497384f906d2018c03280cf00960124023927b08060f4c06290caa4f7033c227927b044231341809256a4f73364180927aa5cf21f496b52dd86c64b7243ec06301ae0ca40478049009604ac97347ab8f5621f421052d5a5aa1fa2973c223044e304408e92e589d21ec2971c42125c34aec3f747b18f621fa2930d26110f94b7e2f58648a18f084c86352dd8b5a0e4a96dc13b03294b6634587a7120249aa96bc0cf025d4b5648788a0a5a70d8c1cb52d1a572144a967c3630b5a0e5a966c13b0b5a0652965c7790ef61dcc72252a98b0e4aa23e8c7d101fd4ab62b092ac90f7243c43d52c3919e1f42307c0090002159c1b892c30c1d232e47688ca905b3aa430d8d188f5f1ebc41652c98e6e1d4a963c8fd10b14b162d68192a587232c476885aa5832284445c90f11154afe94188a2a57b109495dc7ab10f9205648188148f631ec44508512a573496445152b7921e23fa447c8ab111d4ad63d4888c9067223c4558832a567140420452b18be61992957c82b11ee1f82956c5670cc94aae45187df8f4e1f7c08b476b8e721daa954c009000215841b885cd254f216447e88bca54b1a341848742a54717ac30f48d191a21982950c82b11ee241294fc59d0bb5179629d86f88bc7178c29d85e4a53b151c2a68648a53714ec29e8648a53348ec484490d8b461be2468c90d121e234294bd2770c0e241c33088d58f56235293bc30b24ed4a5692388fea5130c1c9445293855e4a46176821ea51f04f409f82f8a4871cc431a9242a51b1cdc18d861b0ea94a2e2e08662a4d71cbc93552898e5e13d43468742a50f1eac3e380daa50b212c941c9030fbd1f2693683428f5b1eb43e4480b8f26202c0e05281909620a64818828a4ff0d941b384dea4fb1184247527ba4e62d5a92dd25b0cc949e630381dca4ef13d43038744a4eb09349385273816a495a938c1c3062e0be2937c4f5022d49b692c884aa48b1cbc18686070cc2234446987b10f4e21ec48092450e8949ae27a8742a4d31fd4328c8fb0ffd193e32785450ca1493605a924c8193032400c80caa4cf21241a1526592320d0c429c7af10a5498e3c988af0a71498646b8914a4bf081c48a882391ae208a40ec90f10394976330874524b7234c92cc90312014936398924ca4af0c8c92ac34724a7048c928c849249f243c3f4524d8c6a0cc43ad924b8246492648b87f191561fc2923c90f1219491625f8422a4870c943ad9241868e48fe486890f109148f61808347011e214408c923b8f5a1f9291cc08f023248de06d92358fbe240c3e2434b886e144a1a4c34b05960d22919c4e90602045a918c323024148be2f882f309bd) (ReplayFast.packedGroup 6 0x5e2333d3870ccd01d6099807490c7218c47d87b3009e4ea29d8c28b22254ebe2f38610a757021c00646678cce4eac9d153ad81e6042a9d5c667032e4e341e085e2a71b168409d819703224e348b553918096444a9c2c59f06c64e12333c667272245aa966c21325994e862a4854b0051199e027866722ee4e048a9911326eb0d6c14a935927124dd44345381a71a4b32458c04f00e5199e9d5859d270215c41519153009a199c9bb804d00e5199e3da87bb0f7223f4423889f116221ac4028666a727216447e87b500e54e069c093aaa71f15d49d0538580664e4a9c0d377271e454c026917100e61ee49c0889f050a4e129c7d38f275745ac978c3630b3a0f04978538f827616740db938ea7534ddc03946dd8dba1562151c1b70bb90a8615082a305f1217e3a486b710be096419f82c4a74f0eec2ef5309908e23c242fc74926121ad20c9c13b03251e863d0885e91d323ec47453a58b3e0eec2ba85e0a747454c0cf915ca643020c07180c680ef04cc02680758b2e4c82000c075000201da9d0c3bb0bb54e7e1ac803306e54e762f5864ca70b20149c446678b3204cc0bb81f306b616749c2854d0cce14e431e864d22e54e6e33987490d691c762cb871d22ed4e66099817902e6164c0f991730ebe193a9cbd2830fd54e560e482f8a727459c1dd8392a723167c1b183c107254e3e0c8938da6fe084c9c5d173083a43429c4c1330b3205e29c3c72922f14e0e099828b02f24e0c3ff53818b3a4e029c2c35b026616640bc838d050a121437e53818b3204cc1ad87b50f761ee447e8847113e22c44358805071a05dc24281f327021bf29c1c8fb0f6601d29c0c54d0cce193429c85e722e54dfe10a92cc8e3b1c748bc537d84b20b1a0f5d05303d61d2e0d5915c83d707ac3a58399074a45ac030915322264dcc8ba910526f645729afd35f100d4dee145870b04d220d49a75373801e007c2bf848106fd1d2e8b880470e9601848a991130b1a441401780730f761ee4423889f118a20142e685cb0e0619548b9937322f11d2e0f5937722d645c4023874aa6f31ecc039474ba2ba162c03993570f761c0c384870b108e45e48bb9175118a15fc24086730b961ad435c86550e9645cc13c824d26494dde017910483d745c49bb915c83c707ac0f182f8a6ef459c82983ab0066011c9bb87030e121c2c8bc917722ea149c339937900c2017c24a85a922a6434437b858d0ebe4d440ff9172a6f3414c0d59167075600cc2d8916b0796162c03983590f6a1eec47e884710b221ac1b9838d08da121425d537783560eac023937722d601848a9911302661634145936f262205e29bbc1ab075600cc9ab5375913e20129b9c13302f24d840bb828522ee07cc2d1875f264a1534325437183da028c1eb83ff22ce00cc1b85371801e00642ae91710ac207b48b383ff01454dbe2ae85cca6db4c1445d536b84d203fa9b4c6f90c8a15629b3d32321a14d962c481ab0db20b1c333936384b21ae296ec06125b9219e9ac88670215000e025810b000601ca9b0c295269d4d7e42388c50b914d761cc83b90b9a15848b3535b806200b48564867a692219a9acc59509120e329abd339009e4d564618073055b227c3dc42ab85560b9415653538ae61c9c2f0403b826200ea9a7c133269d173e099828d034205e498885cea6a304cc0cf8177262a01ca9a7c58d00ae05e29a6c363071d4d2e09980f3051605e408588032693233c3eb428380be0e4a13fc28305ba09fa9a3c73106621d649a2d24902414b1603092c4a68712541c75341878a15d42ed533f8992131419d876ca67b1b9410b533b827201040af4627864644f2311c6270a7a188a40cc8d710314ce62c585cca66f06fc10353358b06059a999c083013d4cc633986b6a173024c85c532f86720a92996c43b016e18e487a532b908e23120a6c57b254500de098803703aa0532994c08301451bfe33986b88df71bec2a386fea6170b6498588fea64f2464422c2d910aa2112418c8f710614c962d1875f0df1119e233867c91c323f4470532381060312990c28d02f14c7e00e8558a63b0d6c02d838ca637093417c531989de11ca98bc13b0b4e156298ac6510f654c4e03887f78fee23f43da53118ca222ea987c473120a221e47b8886a4bb1cbc92e46798ab21cec33c84dea61b166c2ee530b921e20f2984c4ab0f1d240619083428f4f24043d388f5914614423d4c7a911e94c1e1ac8370a60b23ec4315303899613742015301826205323a0c72f0e814bfe2cd85da8ceb1cec33a4b3d87562cf297ec3590ac20e9c1b846758cea137a01dc2650ac600ec0a74835858e1ffc47d8834a5f71ac43a840a9879e13941f240a5814a0044054513da27a144297cc7390a0e1bd43b652a9865a030409151178642445a8a1c6ad0d3e15628a0c30d0c1a1d1289fc513227b0d1c898c8a9115621423a9c739066e14143be876d0b460c5427d87530bd644521f6c50522610f9e1f384bf07d944ee271850ca2731cdc27f86a50ea944c639c877d224b0cdc3b75123891e4ad43f6511d8a021d4a88ac7370ea21d4c33985790ab144463da8797801a1e5c3ca50c98e721b743b684cd0cf94316289875b1bd3491c450479d867a1dc2307c57506f1032e2bb81b50bbd01962b1814c800f012c026804f0092011c06590c92232084c966913900ca)) (q (ReplayFast.packedGroup 6 0xd8430740cb8b42032a33ec73b0cf9072e09e81ca8ed31ce43b4476d8e721db23b7c7390edd064609d8190831f04ec0c743d586ca0f520b3c13902cd059609c816482c304e40b041638272058a0c6c13b03190dee1b0837a87030d841c045f18e7a17c23a8c7370ea11d3e39b874e8e9b1cdc3a6439586c60e5212bc13f04ad11ae1b3846a82bf04e40af47558e6e1d528aec30f24d50df61b0837c86f30d841bc515380ba4b32889c33b25f11e4e1b08792a20b140494650d187f20df21bfc0290a9206420bcc58d02660dfc0bc50538caa171a1c8c363090a0e42642c5a510f923c619c92748fcb1f9416c88ab1085201e423880690bf068442f48978b464e2a446d3110b95218e2d185eb0ab11f6e0d0937a891f130c446848e8e970684384807506ff4c442e641eb86fe414c3a59053272207aa3ecc5a926851c76030887c83d745748299105005e07ac1cc837f0756459c1d2916b10c6444c0798897090a12548bb8589051e1c7408587db0fb2211c44f88f110761b6433491750afe45e43929364912f07ac1cc837f20a60e948b5915d220a0eac8b39113112e0d842d883950b0a16a42d691770556454c0dd828f0fae4d2c9848487096e12cc6218c3f09c6143c631c473118b228c442c9031109218e1b0837f0e161c248ba917726e612542d483948a5b00cc0394397a50a0d020f5d05306fe07ac1cb8485092a45dc889915d0e120a3c9b585890a59216609981ff02ed0dce1ac8372872f0e5c9c89052872f45741cb93a920a50e5e8299391072d1ee60998178872f1ee444f88050f76211c46281eb06c60dfc889885910be454c03085ad072e0e548bb858926b9217e099858d27190e5e1cb81ea90b31ee444f883b100a1eec42388c506c60dfc381870b0e1245d48bb91790b5219cc9c3939b050a45cc9a7858722a601841ca83b922ce15842e5865522e215e442f437186320be20f5d16b22ba0dc48a9911320a6013c1bf858b06b64d4c9c1938500564d6c067880111fa21640f580b526cd0dc6829804f06fe162c1ad886322264dc48ae837f06e245dc3848489190a12e46314371a6e24574829804f06e2211c3dd93a886e316ac09d837f0b1623141b8819100ba434420e917327364dbc9ce9170a7370dfc381870b22ea45e4339938b8ebe1bda9b8d053009e0dfc2c5835b26e2218e242886307194df60688070a6e3414c027937d27510dc61098215271507ae067905306fe00649b8837103d54e1e1bf87030e161bf43399174a6fb414c8ae911306fe16c40dd804f06b61eec3dc8847113e21ac462883b26b245dc2d593872672156c2af856122ea459c38d867309021bf435c828526f94e1e1bf85b10376414c027835b22261eec423886b26b245dc2d5915d0e061c2c8ba91790ce61bdc37e875f02fa4e1c8b953998af24e6a9c3c41d21a24dde07380c88a5b2314478852ca6d7211c3dd87db00054cae0178072872f16a41b18396a61345741b1837f2226225c1ca85a90b5a45dc1558709051e311a44bc37f00c24dcc8a9937b22e90e5e0308396911b223447b8896a59f0184967516fa54e4ce2856c7bb2656172a473d32b0f75232698a806c8fff201c29c884711710e3e1b1838e8727015c9a5437fa2de4e1c1bf438f87320e4a1bfc7ff22a64574829804d22de23242b9917506fe45dc3eb910486ff0e3c8b7837f0b3e0d8c1cc934291930dfc8b7859f071e0e642ed4835833e01342cb870726111ffe8b7837f0b3e0d8c1c7839900c20e4a3ebc2690e0e14c23e7c8fd11910dfe1bf938722dd1e562b584710d3114c60cf828d106a01d21bfd05322d61f5c8a9911322de0e3c1cf91670aea0d848ae819f26ee016c099835b07324e1440087ff11fa23ec3ca87cf0f6614c4036837f0086441485680f3275520f64038699108e239a3ebd16f0b420e3c1cc81b70bc215d48b3839f20a51f4e487883d05b11f463eb88cf0f6d1c7614784810a6245d43e986690e0e211c47886d88a6311b4240910522ea03cc9b5438fa2de14c43e8806122a6414c8898047003e45749cc871d0516067c099859f02f21ffc40188fb119e1ecc3eb8073000600cc242916707760e3a9ccd15322ba067c889828b2762165c8bb938f22ce00cc03987b9113e20149cc9178a71f167c9c753b1833e0a2c099859f02f21ffc47d87b300e600cc9c791668fa314c43e8916ea747083c17c4dbf8a8a1772433c6730ded21762a6864c8fa3414c8b591131b7e45740239377078e12e425384b122ce4ec49bb915d06b6011c2d0910501e61f448bb8489051e219a3e8d10522ba4ecc9d1885d22ea233c13484710fa14ece88293a322ea15ac2388372a74715cc33986b90d6a1bf4126831904f136fe889905322d64e8c8ae804726ee36fc9d8d15326a7067c0399315270936fe8ae85a126a645d4882827f04d2178c39084a922ee12246df53a3832e444c829915d008e4ddc03987b9113e20149c281b722a54e1614593888a6314c482952c582764b12984c0750cd21b6498488068dd71bac155538186c20dfa333c53d0c9914c68b7915d270e4e043338531033e4e8a298d1130cce4e049c2804b00e61ee444f88050a624e8e8a9859f0ab60a8a298c5310a564e361458178a7034e049d1938d270345ac8ae93770cce14c429593b12702454a9d8c04f00e61ee444f88052762) (q (ReplayFast.packedGroup 6 0x4c1c2b592290e4648929eec57724464f749ef920f0bbe4f861dd841124014f7e1e285dea7bb4f6493d92230b3e168490091a10822483c1e293c8a7b30e6496653cd87a217c29dfc24d05514bd61ee80e7167d4b0e07482388197427c9e680cb005600c49df918081974b0c9e680ef27b649ec911909f019646842c992f50f6601cc1cc93912402167c14185df21fe15dc0ff918127b205da97ad2230b26472c93d93ce8197472c96193cd27b649ec911909f0b42454c87f93dd00e61edc1e9841d24020efc97a92c50196177c3818285230215cc163826724494f762d083992722178c06585df24021c0c8c0855b0ae64b14912828504ce053c41bc837058d4f6e84f804d009246848a990fe8ff31fe407f53cda44606dc8d08593213e01340dc918123964b0c077927b279a4f6684f8031100a0ab49d2c073073220e29c8d09f27220e7c02191eaa58749ec911909f241e4e940dc81b72302472c8d080310b264f641cc83a923d6010c2ba9381221a11b48a780f304ca4edc07f92c310054f6691193a527ab06dc8d08593213e01340dc91810062472c93d93d4a18f431c0a553d783e623ba9d2d20f274a46848a990ff2446107490083c125994e9691193a5082a43fa9d2d2230b26427c02691cb24f64e949e493cb24020eec8f5803327ab01cc3d993cf8ca24f369db914ea797104491153c982d2472c8a782ab051630ea9d2d09f07320ea41d191eb2402010c2ba9381274a017c24e8902a78f15d48f553c38b26013406a93c183fe01c498a8176a59b4b34914527ba4464f049e1921b001e427c9e3915321fe107493d9200a7874f3484f53c1a446427c9e090c127924f3c9e191810732427c8e5819f019646829e1d3c3213d4e9684f93a525ea47ac1d4920ea793427c01693cb24024f2487f804901a201bc3da87c1279e427c068807b27aa46040cd91a100c249ee20a927b241d4f562cf909f005a065c2bb8163039a026c1eb93d323d60f7490783bf0bbd4f4e1dd837ca793427c9e993c924354f4e02f8197213e068c8d0821327a316b40c853cba13e107487f93cb279f486c9e6c1ab23954f2e84f93c9a2a64f1e8d093c5833e472a9e0d09f278246049e1c1a523954e4684f839907460e7c9c853c1a396065c84f81ab24364efe0f3939aa77b1e449ddc7bf01354ee601e8265029d4ede02b828b0f714ed62c08164a7671ca491448cd807e0e740a788cd26714ec6126833905514eae29d887ca7530274202539b8aee058a9ccc56123d54e4690791eb0aea22d29c6c5a10aee064c0c8816511e2058a9c5c58302c94e26993875ca70f160c0b1538583ce058a9c1c35524514dee1c9914e8ff34b0c3fc537587f2117a9b8c219018d4dae10c9320a5b70e641dc83bd23d6483c32c9274881716340d18176880b1014263840a912f1d7c44b516f8ac245bc91c421d843a169c96d5141843a450293cd27924714da61aa812ea6cf1a6c2ac5365914214429aec7e702314d6e288881111454d661268278a6af16ac0c848c18db22254460535384aa119a9a8c1c90ab14d3e2cd85710bb94d2e1ed92fca6870cec17c53358aba196c2e3531180ae217a984c4f908014bee2af870b0b9948e601c9238a5f30b7415252ef8ad60dca966c7290bc54a962ce871910cd173e38485cea53b4d24006529386724a4a94bc3dd260d4a363938482a4f34a9c93a5277a4ea158401e88bd258e0dca93ac5610b9549ae2d28394a4730f7497e522f8baa1c8439391798cfa15628bbd29b25fd225e94e8896a2eb08548a0c5a703214346961800c921f16b41ca49038b3e0e5247ec0b90f2d23ee274851091ef168c9b445cf8b1a173a477c04d26a123b61d2935691bb067c9c148d78e5e4a5a467c30b24711d2e2c6874a8a63013429848b98e7a48ba45bc30d24f122d61b090d0906b0a3441a47d7809a1f5a151c571054522ce02d937491570d6c9ac48a980b64e12032c13100c9227e3979140913b1cdc97d47538ea60fb2054c42b0151065607881948e8f1cbc3a34151826205420a5c1310295053e098814e86eb0d641ba417b826605ea0b9c13302e50e361ad838c82ef04cc0bb4175826605d23aec7310eb91d66398875891371cbc93b48998e5e4a923a1c72f0e851d1639787448eb71cc43ad48558e2e4e623f9c8550fe51f9e42a87e68f9721543e548279156209a43fc8ab115121de455887e908f22ac43b479b908e1e6a3d1c8470f451eee42387ba8f3f227c3cf4869913e21a243ac8d710e921c646b88709013235c40447c791ae1f1a437c8f710dd20ae47b882a8ce3240c338481192062042406c903101921ce4818872907f243c41f4081921e0202417c90f105d119646784648497233c1254895919e23ba3dec8ed0f791f0647e87c08f2323ec3c8467191ba19c229cc8b90a71224e45b8538910322d429c4843916614e2261c89d0985210644c84c2907f224c26148279136130a408c89509851196440846485b3210c16c480f90820b62406c83f05b1092e413824a8383203c0e047bd901a07023cdc811038102063de8080801b1e6c00647998f3200323c8c79100191e7e3cf800c8f471e8c00651738a9a187a8b8c5a5269945ae02d938885070d8c141456982724cd2233c73b08cd00de2b48036a23b1cdc88e403b834e00ea892c7392249459e1b092ee8c1f) (ReplayFast.packedGroup 6 0x1f040e681e7218201ec04d83d707ba47ac3c9841307724802088d0190a5e14ac886909f239614f48d0819f005e04cc87f8049202e124403988ef0f6a1ecc0f981f503f64adc328823d04761ee40e68287029646040f38153218201ec0688797022203d43e98b83215b21241a3414b84ca052a248d10d2032156c84f91cb0a7a46840cf802f21fe032c1cc84912436166c93d85df0f6a1ecc0dc92b70ca24604914826503e6431a248c3990ab615842b1855f23d646042489224a033443484f91cb0a7a46840cf802f21fe0124856920f2446486c961806d00e603441d590c123d6149480c52c38a7a4684911921b213e472c87f80490f66194442fc85f229d488e856920f221a427c8e5853d2342067c01790ff24f61ed43d992b70ca2488c0f99228a4f7427c02493a4a45314f48d0909f033e43fc0249228a15b42b490d909f221a00bc29e91a12396067c87f804901aa01b43d986510f6a4adc91181f3245305cc145914ea44708f411d81b9039a4c048c050ada13e4434017853d2342472c0cf90ff0092035403682ad11861ecc32887b5256e163401d83ad08161ee48c085cd03e608f411d82b50572054c5c1501987864dd223ec58308f9405633b82568e471c8c91443818b0601141c047f990960d1229ec53d019608542d38667019608542d381970322003c0c78197213e032c80c9015239606948c0816302ca07940f0824d05f20cec327453d819608542d390ff0a7a486c9bf81b7001e01840c792010e3a1fe43db83d3215a4c34381864d0c9e17bc19d91cb050a0aa416482dd049a0cfc0b28237047a07c40778413241d42b633380ca8e3b427c1cc839f278e177a29ec0cb0b4e43fc84f853d0ff20e641d2871d24011fe684f804906f643043fc9181006201ca3fcd09f0366079c02081630b0614b48f5453d819608542d39019202a1fe48c081b30322063c007864f0c9a0cec29e85ef02c605940f2931a8ff31ed495b8521a396124e01d910c882f153429e86b88197032c8a743d584264b0a1bdc02d00924df2072c0070001032e1bd909f01ca4304016927b009601cc1ea9181213e012c1bd80e52182488c065921b0b0e49ec3da82ad258e230c20b920f08220fd491c92010ab6157c8f59225008a4b6c24093808923120423ec0452701105e3d98651213e012c1bd80e5218249ec911841721fe10749e092012342124497b44178f6a4b1c07485250196486c22e841707864e6220bc37b213e0394860802d08f90f5684f804b06f60394860802d2446032c90d927b0ac60fd490783d5240248a420b87b5258e107487f80e90a4611f622d845d07ae0f0c98391ea882f49ec1bd909f01ca4304025802d00e50fd6016858701ae1964856807087ab0ef41ea83ef819e20e21eac3bd213e012c1bd80e5218200b493d80710f66194424892290a460dec07290c124f6488c84f887d08ba16b407491a1278243fa1bdc0cb2436453c1bd91810ac60f521bdd09f229e012c07290c10732032c90d83ad241e0e9490083ab23d60dec016927b203240543c983ef07ea105c03692e90f66194424843d581ca43041cc80cb2436427c1d6920f074a48041d591eb06f600b493d804b00da427c065921b075647ac1d29201075a483c1cc80e5218200b493d9019202a1ed43d992b70ca2053c248849308fa105c1f7887d0a7615141be801107a911f61fa847d06f215fc886826b24491246065921b2446427c030805f0921124e84f80cb24360e94900839925d112468d0939321fd105e249849109bd0dee84f9019202a033c06890ff00be1494974852108ae124c24883ef09bd0396065921b24f6427c0728399075a0e941d5920f240247ac02183f9082e1e4c1bd855b0afe46042369225006244348a7826b01e61fe40a740e5a13e039402490ff009a4684023821326410396065921b01ca46042b1933324f6427c03987b5256e053c8e5826522190396999927b213e039487f804900e603949c690fe81cb0394900805f01c24c8a9e5d09f0096453a9c6d09f00920104065921b24461ecc156865111864e348d0939383fe102a20bc3b7116903969118417083a104487f80e5241d105e20b8043008247ac8c0910d24f6427c0279393055a4caa9c9c0cb2436158493d87fb2772472a20bd223082e107487f538da446032c90d858724f6079c0d981630ab616048e585cd0e164892999d09f259b00bc8864417a13e105c018918103ce4cca20bc083082e47ac9e5920f07f2028220bd09f009e49ec9c980cb2436158484f804f010a488c2c3927b202e01cc3d99305071a105c20892cca6f7427c860802d00d922d602188b4a59b0dcc98384eb08c20fa443a884092074a5c8f548c9836a4e322b6c2670ad91c8e2b987230bb5032e93d9223213e4f6c06590c1005a4b340db91cb2342164c9ea890321fe03440ff88c902ed240e1cc93df2402017c481848526f644329efc399213e0e8c90780e910714f5691193d525994f662b79306a783164c01680d1278115b62b6814ea59b4f6496653dd81e220e29ecd3d923024f741cc909f0196430401693db24f6488c06b80710f6a4b1c94b93e123d54a5e2b79296a7b3488c9ec859f2402104490783c925994f662bb85df27b24f761e4920ea7b34f748f593d90aee427c06590c1005a4f6c93d80d707ba01c43da92c70bba)))) (q (q (ReplayFast.packedGroup 6 0xe7c8f853eb87520e9c84e53e9a3ca420c1d691e8904f1cbc41353e78b02059a9f2c33d27c71b8c283876ca7c3118441f53df82fa0aaa413c8270e894f6e37a82a8a7ab1af43b653cf867a1dba9b5c68d061a181c3a08905120e20ac40c936aa7970d0c91fd23f0eb14dfe27d937ea4bf190492f875ca79305040eb53c78b56063a9e2c14327830b042e0915ea7730c5496453b380ba06329d3c1bf0182081a9d2c63727330cc43ad5391905609ba9c6c507224909ce1828143058209ca9c1c57d02c54dfe3c192c8a6fb13c43a25375a6ea081a9bdc57d02c14de6372876ca6eb1fc4412536b828607649b1c2d704dd4d0635e8712a66706fc47f8907103a206446a820303b2067432f5323920e206497b532182c216042be8754a5ef06fc0ee489f89e2227a3fdc6950ff50fa61e783e8a5df1dfc96dc6a70ea14b360c3932ea5871e7c44952a18cfe457293dc90b0f814716142816b0576462488691c4a4530c2434a8742a1ff13ec18d85050eea0cec964876d0ede185487f453d86621b1429e87c0a44b0cc484f5223857a0d0a90dc15304f1483e126827ca403133c20351eb86d2100a413c82712111ebe13887af1111472e35e82aaa3430d0c205d26d0e890f8e30283cf0e8a102c1f15181879e0f8a8a7c5c10e25450625184af1c22383c88cc1090d9a49f23fdc3090ff61d0a092c32902121b34092829b106320c43f6510d8b4e063a391c6c70eb21c8c38750ff8b464452863d2470eb543063f3888891f3214c47c509f8c6a1d6a82ec6c50eb141262e08664a08719fc13e5017879e108a468c63711a21d6a481d2e10845223e198924b0eb1217e2d4934c90bb498420f48378c821d6a3cdc79b0a71207e36386d51d3d1fee95082708fef13b434587428f831a2c8ae47238f52244a23dc47b09bd1c7636a87588bb30cac36387588a7b4a543ac452b8f522412290c8750fc5124e44789168817211c48443ef8b0205821dfc6bd055108762bb816084171f1c3f741d383a6082c02d80592085082e0e9905d00ae41220e9c04b009a013c88c41118aea4e9a065c56d04ce20da000d3b90fee000203cd1cb0222074c99980cb04164f2c03c859b0a56427c03987b5256e15b439192248223074c99980cb0222082c42e9201279601e42cd852b213e4e441cf83a323d6483c9a08727239648942b687fb055a0fbc9bd41d381960444105885d240201e42cd909f03a60e7c1d191eb241e4ecc9a041d380f2074c8c091cb01960444105885d240206d48d09333279614ac24987b30ca20872105c079078e082a1c7c59902ed0dc635c86b5049a0dc210ec8a9229d082e03c81d30bb2175c1cc80cb0b3614ac088909f23d600cc10c81b9239646042b7864d0a9a082c3da92c7256e0dcc2b6814f08da4d8c912420ba796124a03cc1d3213e0efc8c08079009a082a03cc3bf230201e4900921b01961694088805f071e427c886802f09261ecc32881d30366472c42f91a080f3427c966909f24360e941df918103a6124c3d9865100f2102c105c1b3234101e684f921b074a124c3d9914f0ca214ac08880cb00f20a1410591a11152472a105c05d043901e684f921b074a124c3d993050b16453c328838d0f6a0d6c2958111019618a48b591a100ba07cc05592a902060cb406687ef00f2208c3cb81350415124e2958073213d0efe90d852b022202ac0658629213e405c01885212402013c1d2849300ba468403980658ac600c43da87b3256e1944032814f08160c140df83be8927486c29092010a7a430484f852b074a00c48e580e50f6a4adc249453d82224dac06545218222032c02f852126d64302290c0cb0b4a044402f838f213e00c429585210ff60ab407245218a42486a072c0e500e50efe2c6804d0816207c3dc41d38a56044405580cb0c52427c80b853d234201343e0918100621c74863805f21fe01c43da87b3256e19448a0932121820efc90d858d0ac6019420587b9029e074c0e7881f84860c9c40f480f9046203a1dfc0cb0222431c8a0805f2642430438e909f0a7a4684026852b0f82460401890ff00e21ed4963885d077e0eec481920ea283032c10c8110a1ff032c08882190222033c06450c78e3a427c3e091810062032c088853d2342013429593792402032c088853d2342166429593cf2395207e406881f040d4066282876c8e3b0444065909f0732217490083a50e3a486a42ec05f19091c76065859b0e391f06065909f0f8221741cc8c8524020e9490d859b0aee177a42ec7c10196217490085a5190a2e0e25392d291fb11c497747c18222017c900909f0f82486c1d2885c916b160c1e188b490bb032c088853d234216648a7909f009a14ac8e582ab279222a414588dd100a0ab425a8073188600cc21c91eb0786483a3e0c0cb022214f48d0805f2402453c007852b0aee059412c91cb11520a2c40183d3058e1c0c986452b8222032c0cb853d0a56468229ec05d228114ae9e2909e8923151c42e41118a7a468484f90ff0092443401791cb033e0444067806d0296453a0fdc04102c5052e3d986510f6a04cc9db828b01e614cc47e817282234e0c886909f239614f48d0819f005e43fc02490190a56044490780d500da1ed43d992b70ca205dc0f9823b039a07ec0a5918083f7427c886802f0a7a46848e5819f21fe012406a806d0f6a) (ReplayFast.packedGroup 6 0x450425b8e169ecb024406d87c31eb3493c0914f3f866e4b9a792c61b22391b76048811887fb1b8436e43f387e60ff426f429f8af250aa14ec29f05a20a7239ac7330e6a498a790c0310ac623b278bc55d20a53c162f58ee38b4a192276dc7491dab148c3c3485589a60ba43b788550ee13b2e2c487050b99034e08780cf0186034a446c88d02ed3b1e14581789d7b1a943a84dbf9f6e3f541ce8fba91bb04340878981130600a245cc01f263d188e2b0930687ef0edc1fb460fa5a21d121fbc3f70f2507be02081ee893b0114024421d843a00021fac05d07e90fee0f683fb01490f5679f8ecb11723b6a10ec19709ba0b8426582ef07aa183c2be804903d201040228161080609f446e8623093a087246ec14b0e4e36fa311c8dd1db63b1c0d08eca843b13741ea84cb0c1e065c02480450082100c0079175043a188c76a8ebd1f3606ac7f64ed59f4e06ac8014ebd882a3c840d58f168c473b5475e84151dc508760f4857d043a188a307c1971d8a183c76588b91db615c42d094310bb9183e0cb8ec50c1e3c942b885a10bba1ca47d8460f832e3b140d2860f0ae216842ee87291ee13b167ac8ec51d8e06647654381821e0e0275bc0eb08051e867828eb71db51e563d087949dbf169c10a939c87ab03c41ea8525025e0d5477544d9897211721eac19709b215f402481e9001e05840cb823f05c20bbc13e8f6511ba0f548ba8edf06aa3ec276fc1ab1e42400c292845d077a10747ec48dd91ba3b7a7b2c3c90e4e178a26cc1971e7e0f2426c8f599eb206940cf8f649eb33ddc0cd8f669e7f183c792cf9f03523d9a307c1ab0c1d3c167828f8103363da2782c1a303523d9276fcf9f03463dda75bcec7033a3b1246ec1ab033e3e0245cc1a703563b12307cedb034a3da21bdc37b1fd913662d0943e87eb043c10980c2870307b404f41ef8afa07bc0b1437b9f7e3f620a5c5710c41044617084cb0c4618842bc875080cb168c326404983d24e0a000c0011fe203c4292812f06aa406a000cfa300020d840328f05008613641c08f851dbe0fd40888f25009203541bd8f6b00623d6479f814b00d913667ee811108263c921c0c10d021e04ec030802880030dec7b58fc30ade0e040678edf07520fd479f80011f450fd61bd84d91ed50e062138fc302223c941bd8f6b00ca3c141c081cd1dbe03541d4804907ea13660d28fa287eb15bc01f9313260104461bd8f6b00ca3c14213810f01c60e040e683f500be04440618fc303e60864109803f0ade403c7c285931dbe066c026926926010fd60328f0501c60fd410c80c887eb3f74208900e82230194782804306c2109c071838106f63dac086810f00be030c01493a10432084c110900f1f0a04447ff819d0cb226821c0c4dd0996043c052809f008610021bdc0651e0a010408781e701d6027a032c37b1e4a01941c0849d1f0901960328edf084e13742658085080e0e641d487931f850e0676f931500ca3b7c06b837b1e4a109c26e84cb010a101c086810f07023ffc1fa92f303724bd47e143f5809a05a402f88dc87033b7c06b802d009a01c43da92c700ca109c26e84cb010a101c91c8fc30f260df6258838080cb3b7c01680d706f63adc7b5837d1ffe0eb40d4856309b23e1402683f500ca01c226cc37b1e4a127610991a086fb3dac8a98fc306fa0bcc04282e103e249aa1bec57506c23b7c21384dd0996021420384d305de13641cc83a3093a0df43078fdd1172003c00a859f25e212048bc526b9dbe035c1bd8f25084e13742658085080e0f1c073943aa2a73b7c01680d706f63c941d4929710c2454c3dd8f85009a066c038437b9dbe0dec20a900e86f73e8c9358085093a4e3c0cb81b3036e0dec7b58fff0f6a4adc01d8f3ea71f085477884131fb949ae7c2926b262b067c7d1526b810a1054807849d06f64c54a23449d884e1374265840707320e8c1d683a91fba3ffc7e1857527a6183c007926b093a4e3aa23c07b00923e147ac8133005a0dec3da94470f7214cc3cb80f31e7d511e1458fa2a88b12d4251934ca7a315740d185caa343043c02e80cc9e3b06740f54eff89ea0c3c3a24ef180c24f4275cc4f52341034e7788eb901a2034c76a4eb99d72035477f4ef19d7a3bc406b8f1ca8870c04a20c32324cf4aa4927926691bb3e147ac8fdd1f463fc42cc83a311b9434686880fea87f15c42ef4fb787420e9c7db543d8ee61d427dfc39b1f7d50ee5de809916ad50e634d867ca86f100c3105435a2620d2a10ec2e105de16840da85dd043a1a9c13e5269a4d205daa19c59b0c9150c63948eeaa85f1ed403640e5805a0392a16c04f071950ae2f59316a85317ac3b754278af60f0c1fb837ca84b069403953a1821a043c9d054238ae20f242ed5421809e035c037541f96ae0244675541d809601b2a0dc5730e4e176aa0cc3e107564c1a9d6c04b2759505e24a82a8a82b0c8c1a2489d89fe0c6444e541381320462a06c42b09ca026408c85212819504639884e91021503e1b083650801503627283e8a8171a843578558a81317646f48510a80f1b0c3418710a80b151c29d86b8a80713a49f75401a57e14429ffc43927fb13a49fdd3ef27f34afc28953f7816a10e49728122a7eb145406d93f38f9622b29f8c12303bf4b5428841db83be0b340ed53ef8616023c08c53ed88ba1012847d1dd211e)) (q (ReplayFast.packedGroup 6 0x3c549f180cf246a364c6a68d890652042409087ef0f8e032405a843b21ce4e2486f5235819e48d40599504a46b033c0b58dfd016651ec3f787c70192548487351a99ed248d406c4f1589523c52893c331225e048414687f1122e3fb278ad52d2a5254bc893918d051e46a483281ab0e42467a789cf151e260be2866d2d72a320d54a9293e3188602d40678c8302120324866552f82d654a2a96cd4d1b123664a95c3310e3a04249a255299bfa380ca93c32d29fd54966118c871886323419394feaa470cbc82e552188764e260cf80dc83eb0c9c14681f52711547e2548e36a91b463483281a522b149a6a469268aa3b1d647ee8910aa37093437282a6aa3308b496b548781664f6431b94870fdd545e05983292a2b4f64a89c7ef104618e4104551181924362a81c333054952a6a808e4506aa540472282231b2e0cb475494ff1d6252a405995030666093418b947b0fde208ca8681690412080431481bd0ede543e26982f8aa1b0934152550b8fe24e1aa83ceb129fe3aa2a81ce010652540ca808e450446365c75494ff1d620cdc1aa94a52a0e542688693c70ed5541e6cb80b3019e541606490deaa0754041168e44aa030cfc96b54ff8c6e4f649249398a9fb13c41ef8744a9f741640ce909ca94b529470054f986061d0aa7bc6f50ee14dd631b9374a9eb4f6465254f3a48e3fb2a78c6dd27de33eaa77c6a729db0c6490747df8fbe212aa75c4dd0be153a6355827ea9cf1f747dd526b862e49ac13c54e581a241d2a71c6a729c30c6413e54df8ee61b9499f8750a9bb0cec37282a8a9b717cc0ee542984fe09f42be82e528521882a6cc6a902aa09faa6bc76b0a0e1bf2a69c43b29a553562228e74a9a74e1c05a9286a9a31184a67c1091f4d53361668200a99718a410454c98d7a1dc2a63c0b521cd5316a348848a987493c9ec546fa8de1b72a60cd931cf251eca5fd3970db952f6a3d8d94a97751ec61154b9a4fe4452a5bd397270d52d60428118a967333c7dd8df4a96334647dd8e8aa95f35fc0b58df4a95b09047ec54ab8876036aa54c7390e6e3ac2a53c2b91fe30c047f854a5991605ac6cb54a3a49e52861919386a93f4a5c755549d860649caa4dd2971bf952661b583e6a5e73044676806b016a4bcaa3ad4751091525e1df8feca92b075ca49c14104fd52463a292991ed148062629200a8cf519c6c9548f8e7a071417c548d862e0564354827a85230a44101548b860642b2a44c67f04fd521e4118208a90b02cc6c9548390960d1a943d2870fdd52069788ca4a8ff4bc4667547d886a0e1421052f3886a082a961c10924e30d0431ed2510241182e12087d2881b04341279270848f466c8a5828b238505be059832d25e6048a040c0b7064e06fc186872f09ea023c46792f10fba1f8c40e87d30f8e20641008207048e092406c81dd03ae164c0b7863d081a182c0188081258551ee059832d024551e694c915ca8ef20643f15475a49e4e1aa38d47528e23222a3ac2c3056e37faa39c6b504f951c615c8c42a8df4a141a35255816a4952856d24f215951b605a88cea8d7054c13f5469a49e4aa2333c53b0ccd519e94b8ca4a8cb09347ee54639d4e4a5c68d41758ca205d2179c2ed05be0bcc9a8546188760372a2fc2ed05be09f2979d2f30fd55176128867c8f2b1e5447e545b91aa213aa2cc9d113aa1562a2bcb0516121562a2ac60719f5514e128869d21910f0e20483c3080d51463a29363a6c6242aa27ca5b056e267aa26c57304fd512e954832d26e9512692c8746a88f0c34278860d0e8a242491d8ffea6ff1bcc9bf543f867a1ce437986ef26a34a3c9a882f885330904176829902d2087aa18c0412735504e0de81f0a81b22e42ac8025018d4f6e12882f8a7b302cc09153d38dba39c29e8c0b31b294e8629f853b0df94e769358280a7274aa4611538f885e39ea78ecf1d23254e1e05a8122a70b191c2ac537f8dde15629bec4cd0ee14dc61918122a6d719149e6536390a60d1a7c0c7f31f014c7e0209384a62b04240905313849a3f5297ac60526f94bce94192f189ea4fba94bc89b09ea4a649f752798ab249a40c482a6a4d70bb40f852698dbe1ba42ac4847908e206a468c32f11a11c8e1958722a18b1cc48624edb8e4a3b6a91cc58d27a12336185940c8adf15bc466516f874245ba78bc3a724f13b2e2c38f169b7f157c765437b9b7e0dea914c33b27b54686160936aa2f303a49b84733809a4e4a232c35f08c919c63998670849704dc12541c1826a0702405c13510151ef609a87bca2a70c2c7ff471d86561c727bbc3191eed3da61878f6887f703bc1fd438f807e4f6202dc05b071d4506276922891fb00f447e47d986c61f62151c5a1054522ae02c88aaa24701149c350d1862a4dfa487c061121d15a6022856890c70cdc89288630ed9414e9128de90695406e27284410a25403e9b181d69fff13cca094ff189e60d1494294129fdb0cc43ac4fdda4b2410c8ae4fd986321ac413e4fd582fa4cba26ac4d509053f0e282833b0ed93efe17f83409f7713bc9f74fb7a49e491c090828f0eb11b7627986dc9f4f448c0904291a48e1d7414887d28417048c10580dc9f4701ec01a90d09f3f14447c2cde90eb13e061e784eb09853dde353874e9ed70c0c3fb4f6989ea046279fc3371e7e384c19e8d5725521fb495a833b1ba2) (q (ReplayFast.packedGroup 6 0x357c670830d25e2023c0df87e310325252881c35500ba4af4a3387ed2abe033c02e823928ce346c059827f03724ddc87391030e1643f295ec3110fda0174a8383370ef6558425c92bd2abf06fca66955ea57b4f8c68c8d0f19da02cc954844b0fde18e41c292bcaa0f0174a839467a8ce365aab0c7ed00ba483caa2555f811e557618588132929556e0df830b0e622034aacc7eb27b11fb63f692d6aaab49b48ae554d89fa1002aa3c5bf0cc9530e193832f1c051fb6aa387ed2a9a530c3bb81bf0d620c440598f592aa9555e31c944aaaab204c3ee830b011e4f4c0ee95538be64472aa8d4690fb9530e3f6954d0d62017419694c30fba3eeca5895271d214f4e1858fbb27a555363f686b11afe023c7dd87e30f8e364ca55c0b5295553c619893868fdb1abc35086b10d4e1cdc188805d13aa27446528d1b1a0a02cc19684ef1a32549c68f833702461fac3f787ed2506208c95a94f109a6141c68791190c72512c66781bd06e153c63bb83370ede218c314911d040e0b34a785549a476245aaa3c67f00ba551caa4805d0cfe551c059954d1d524184aa7d4cd2a9d48a61269228aa9f1f0ca55554d8cfe51e2aa4c05d1a3a0cb4aa45111a22201caa83c05d065a541c0b78d1f2a97549c68c5479a8f24bc2aa4d4c3254323fc95055479b2e32946c9948109ea0c3c30394858fce52128d4c08f235141860478d1ca0b7023c68f504fa0b6413c0d39060aa8b365c6a694812a870ca4a5b55419c0251fc3ee8f59865a3d62a9fc08f2a7b1f8c40c81daaa773804a3f8e032a731f7419794c2850f166c14355138d9a532e2308fa6a983111446854bd8d4e09fa9c9c329041522fe46588be9f0312e4709405da5ae08b402e4f658a92153c324405d844601720f6d5211919078e75782bb1c05047604890b280bb017418b81e30eee3c9408e81ec9def493c9c9411d83c60cdc02e8777062e3c94a96811d2a7e54c477b889d019e0cb40598f651f0252f42e080c908b610ec87854bd9cf654f4a5e4f81a2263a2c73c94c11d2e0b3ca3d84611f013d9602e8777062e3c946fe8f651be13bde0678d931b2a35dc2e08445019202d422d90f0823b01740f18777066e0a14a84805d2a5a0c5c79280cf1dee54c4a9c80b302d60474a898ea6823b05ac08e82bb0b82462208ec0b3065239ec08e84450122042406d8e990f86141c40e94cb0edd54e618b8f25019e364c6ca8d7705761704222845b237154b618b86af0c321d3a77bd53f00b9078e1aa805d062e3c940f181ed984602d46438c7301220cb4a9d812283c7017418b8f2503da0d340f1832d016654fc77b8eab1eca39faa66d24f28f53bde059832d27b21fac3f792830f8e208c91a94ff049a017418b8f25113a1cdc73c80910dba0364166820104f209f40cf815903c2079c3508ef706e1078e02e83171e4a1cdc6a68d931aee54fc12680911b2a1704a8681e324d3168493441e3a17e402c0f150a78b4217720f6c355050a549414294cd031e4ecc0c685a10032003c02e83171e4a033c0f6953f014236647558e7f1d5e024405985c1214d53360f68d9900ba0a14a9f952c83db017418b8f25065207b405993d902d61fac3f794872506208c73c94cd0db907b602e83171e4a364c6bb80912a7e54e42e082bb0e4642cc33f81ed0e9d54fe3538f7703d209faa9ec0912a771114943553986523a9c6ca816b290d3d962228f64aa6f024408a5535861e1b72a99c90b0e8554a6187926e80bb017496b47998f7a1e6202ec34d00b94d1619893452731017602e92d6a8c302d4a304df79bfe1b146fb405d84460172a90d24d190d54761ce9084a9f7491c9cc54e58656427aa48c30f09ea5242a5dd4791ed152164858746a4d3177481dc31724d115be0d3856e850f16743b841f5850e07d281bcc89191a40d6363888e9e2b53ec83243d59196184202ed51925ae3c5409d94e5049a52ec1aa82a90b56064400f805d07a91c6681a9037034e40ea1eac24d062e0f5438c85dd24d305642b9827a8e330f54126831724d21c64a47827b03ce4f46a8e8f2a87ab093418b83d5291e49a4a8794af05f252149e881e10b8242748e381a522f949a6126926887ab0f540f394af2a3b3bac0688f0caa1f3ed480681ab1ddd52ee1268169062e308c64380b5065a549c646873906aa52ec3f788230412080431481bd2a1e4492a72d5191e2a4b5c0c7910d278e4ecc2d094e52712541605a94aea9cb54941aa876aa95f40fc87e81ab21cd52a6a7290b29e2b543478a51a782d6463278ad5211e2a5464a549389295e35346fe8dff0b8254a4a82919f0bc654c42b991a709621a2c6fa55058b8235341968317270e0c3c39787eb0fde49647ee88d50f8209046fa880d096207dc6f2844b0cc552be18b951d2a0a364c6ca82bb0b8246348e385e32a6215cc8e884b10d1652baa98c5dd261a16743b555138576544208ec3272a260472a82c16b019e463415d93d12a095476a968d931b32365419886c705761704a8e91d3238e0944a97c59d0df154b6a978327231a0aec75394ff1d5d49ee187926f0fce49eaa64c62929915486a5495191e2a310c6118327062e4e249c98c8719120c3c39787eb0fde49647ee88d50f82090463e880d0962178c632844b0b7e467c0fb8662a7130d5496b5235aa523532866c46b09bd3c5696b8355219a) (ReplayFast.packedGroup 6 0x35dc159811ca06b13d418794851ed13ede6cb94a51d62521c7544df78046005405048f78876346246dc8db1bee380a46dc8db1d5e1b3474e48db8d8e1b5474c4855a9e621223f6c325213d1f2e17f81d887f719149c242ed8b4e1922092c31f0d8e48fc1a4405d80ba4b5a06cc43b085e39e202ec7ed066a40d418c873701b21ddc44e822700ba09343e593b90ea21abc1fd85f309a6087442a876d1336267c322937e80bb40d418c80d90eee017446d813f04820bb412888f7024a1d442628501285104963f682270fda40d43bb88f70d4e1abc7db805d024a191ca05945728b2296c81bc08f2ae904963f690350eee227419a805d224a5604283821f0156049481b8dfd1bea10ec27788cea06f01740929035113a55c43f59283011e078eaba94b0824b333c68d81e3024a343a7dbc3350a9e151432294d710c523de3f690350eee0cd418c805d1eee1d3c9dc911d0d5e1314ab491250eda191432388f728ae55d452d48db8fda40d418c80d90eee1cdc3e58751206a1cdc18c87ed066a03643bb82270f964ee42f9889d0d4e1a8435788db05f2083c892876b0a0e1af413c8141206a227402e8fb7206e023c0ed5037a06a227402e88131036493c91d957129653ede6678d051a1e0ca4a6848db8be6134c10e88550eda266c4cf88f68f970cd426284cb2746449206cc7ed044e0362391c025002e027a06cc05d0fda40d418c833501b21f2c126872304fa1a8435787491f6e184c81b808f11b540de3f68335206a0c6402e824d04fa1d2439b87cb1e1a0fea819c33102413edeab486211e1a4e52782c3552239236ea2c81892a191f2e12681fa8e4740d406c87ed06aa0c6412683350e6e4ee426583fb8422543206cc35501b10a8e18c86b109fe1d520f1cccf18220aec68d40d980ba03647558e0320b655d206cd0350632524c06c81e30a021d4433f911d0e7e0174391808f206a524c18c80d903c6447415190b30fda0fec0f791c322ca035487392f3206d0a8e02e90350e7e524c18c80d903c614043a8867f223a1c8c44e87cb11b606ac0cf90bf054642c246dcc4318fa0cac7db94e68f97524c81a831901b2078c88e861703de54840d5819f034a5234853917c83c7017406780a52ad21f2c64681e321651f2e02e80cf014a55a4859805d2ad2033c0529035113a1f2c46d80ab01b64e3c21d958f1bf9236e067845b217a035485440d981b23aac9c98e0281b3524c81a83190e7e01749e98501223a1d4433f8723011e036481947cb8f861f1494194b307ff0cc47db40d980ba40d444e949301b202ac9e98319223a17cc30b87ed066a0fec1ff81fb05da564410f86291e0a4d3c1e5958301be1f143e5928311b61984a585591a58a429c1e595832131036606c87c32b1b493c416c33102451c8e4168ccf1822346c2e082bb0e454f4e02e9493019e0294ab4958d206a22749e987e30f8e02d406c558f8576321aac6cccf1822346c15d90b2a927017481a878106321a9c3a885012ad209f412684e11eee17ccac6949303b6206c91d93eeab1b017468c9575199d135627e84d50811560e21d9582a95f491c2ec5479a52e321a9e4ce9720874a5c6875035a5ae410c75490350622017468e824d20c20c2c05a843b01b61f0c3e2924f102a4e1c13c82d327914a860d09064a087033c09787ed044e0d5481a831106720934ac692a1295e4a5c8219478a95f01740678c11016a49e4a618011001e54c406294aea54301743f683392542527aac6c7ed0672093413e958d0cfe1fb419c824d00ba527ca4b88ff22b95636a8d958b842a4cf2ac4c60d1cf1526e18f8340a5e7066c109918ca06b4b5c3f6805d06aa0cd411392f32aee526c02e8ccf1a36304468c82bb0b82471c81a9543aa6251362bb944ca5e70174abb92f32937550ca4d52f380ba333c19484b925e5561e66793931a315616aa1956ca93f527c68f5393816a10ec9c9454d8a9a151437e5583886a39820aec15d04fd56069e7876b0a0e55fe2d586fcaafb49943ad557b91aa197aabcc5070ee10a5e4188296a4974e64198924aa4f309e4a6181628d5315f430f469d849a1aa434e9278a72b1cf49ca55779c0241847549575816a10ec9439570aae7151430f5543aa864bc2950c24d292e4a8413e460b8652182aab8c329270d55be1958fed052604829edc73b27b540d605a9034a8f351e4754556d9a3e493468c556b982251e46455037a06e310a81acd1f1a3640d4667543d86321a9ca1e5569811e024467d55678be61d3aab1c6730bca1ad2ab0c2ff068d19d613e94c30cea1ad2561cac3158e00a20fdd4c303f609e2aaec8ff0e85525e9239496a6f30cec9bc54c384f2160413e54c1aaae37f29bac1bf2aad440e059937527b11d7648b875c8fdb4b5c88183190fda558ca6087772ac20c2c04781bf2aba09f4120824d29861f4c39884c11d564fbc3f1881925ee17cc30487550a0239faab0d4c12ac6017468c91030eee549c68f54c180ba558c88183190fda22743a787510be6131428095611a3233eca6094291a3d558e88195630eee55966cc924d1b25558e02e8ca5011e440c18c87ed113a1d3c6bf85f31f761f8c40c949303b55586185808f037e4f4caafd47703b9541e0b482a6a92b15f49514291865e20741485103aa02440a95ec325068d20de1978836a2071fb402e91031c8a))))) (q (q (q (ReplayFast.packedGroup 6 0x44ba35dcd19197618bc85490f71a3518be372933d042a0aaa12ec00703e6097402e956d011e1aec0a185e884bb18bc12e81a51f6e347cac687bc8c5f13d431792f10fce242c2f492972282226474584b328c518be05680af061e1cbc02e8d191976274c4e78d1f0f7a43ec3178331292e18ac937824101ea03e43cc87d29f6f4bc47db87dd0c0e493c4168eaa84bb097492787bca1f71ef4a7d949ea15332ec1608d1a8f7b0c3c02e87dd11fe4bc4937915d04d232ea3cdcdcf05823aba12ec82d2352347a104c331296d01fe1aa800700ba01fc6e68d971d5202cca938eb128f61fbc3e3882328c20974160819f1d5a0814040c629267901fe003833306aa1ef403f879b06aa02049bb94c6840b082416982048f371ef46c9879b2152365487bc68d0b8247448e385732a6142a66c980cf26ee02d421d84d921c11e6e8898d891b261ef41608d950dca4cf43149377016a1e6c85884b31afd1e6e21d87dd0fc6493c43d87c7023e1094a308489070a06ac87d90f7079235aa03fc35500fe5594059825da6ee439a03fc00706660d543de80cf0472073404083090e5e28045028d931b3201fc198808d010e0974317c33109ea0c2439787dd0fce491ca4b890b273209043a287430c5e18ac3e985ff0d121e6a3dec05d1a723724059832d215251ec3f78823255e372c372933d0c520824349c169055517a602e8cbb252e372212fc49f1d21097693780f504ba09a48ae88ff249e491c3e98123273202bc315879880ff36641988a0514020c3c27a872f1ed252ec3ee87e70d121a4c12f924f248e242c3e981231fda4e643a285e900fe1ef42c78842a55f4aa421d86390fde235494552818be6101291acd1b29ea1fa444c411da1620472869c1a521a546de9448c88800f033c0978351000d44be0eb912785a64e1a872d26f22ca4366135915ca1630c1c27780fd022d1fee27a80fd0ff5416ea9a929925e940de1949314800f033c0978355000d006e9e3910d0ee1001e00d8c8b000e4b5c1119015a8f23042003d0370036308c645805d186a001c80a8c890d1a474280ac05d186a0c2480a50378036308c645805d186a0c2462182b519124056a3d87eb250649bc07e84b318f9006e067801b025d20c62598e2c864f12cc745401b8036088c19395768d7742cc99d9164864f006c19a8223000e1aec41883272b0a4744346946327c64f24084912e9f6f023ca9e92f0864f017419346bb8d7620c602e8dab1bfa333ca3f8607028654fa35dc05d05660c9e65d90371b91006e067801b025d0a6e0d491c6846b01149c5401b80361aea08ec4b31a09006e003801b00ba36ac6a6811d046a1a543468df5096637fa11acd4d01664ddc872411d80ba36ac040c30928f61fac010d28324b249bc134915c8037008400d80810d2a1a341a680cf023a542411a816b016a544211acd7f096636520c7c109053620c4090411daaca05ac8c6818f27660472040c34d00ba34e40b580cf016642a4a8495108043001c8e8801b80ba0acc69c832702d602cca8a8dc8800f19fc00d956b003619fc0038ccf1c02023c81a86071bf9001e02e801b07de001c010406986824a0413740078cfe020415980070fca3472003c67f010207cc18482b3048608d427a83090e5e090c4e989cf1a32561c19493872aea001c03487eb010e4a0c92c880d24de1d1c07a85f50f311f960a19164846b050c82d92f0810301746e68dc91976023c30390348043006c0678081004208d2040c05d186a30446118c8b1886090c0df830d25e20c9c39787e48043006c1a68081004254249bb9545016a43640b595408043006c040801b00ba3edc0109015048642c468e8d971d620cb4aad50b1848619fc8d38309194a52040a1905ba7221f8280ac05d1b9a34e40b78cba81030174aa280b52a820acc6e68a33146e020465d4fb7aa76353200dc0cf003604ba789d1b721ce10748e7480f8ae61ada010c18f0a8e14ec01042d9860609c6aaa83408037088c00d40d3a55e09c200dc34d0cfe017400d80d3186a308c64580b506123d6427a955c81a706f433f80d32a120b6435dd0b11b2d0b660de82d90d7602cca6046bba6ee05ac05990de85b31cbc02e8d391a9a0c2412183292a160b62069c05d1f6e48d4069832d02d61cbc05990a904020c24121880e81a71cbc69c8d990612090c195930b22b9006e1a6867f00ba034c82d81f10be6006c61a8c8b061213d43a38ef711fd006e2bc85f300ba087400d873905f219dc010c6b709661aea00dc05d019e3edc91a801b031a3c4c0b580b321520acc7bc90d905f2030c0109014a15301746e795271b913c4e33f8d391b320acc8ae918d11fe449c14a94f2803748d402e801b202a0be48548f1302d64ecca4650a99a720acc7da505b8cfe0174042905b186a4bcc645505b81a60214854905b21633804a5295171d51416e82d9509010a19fc02e90b11b564bce18484f51ed21f9ca9950b182d65232854cd4d2aea364a82dc0850cfe52ec7db4f13a46a017400d90151e26063c08ec5a12a09034e02e80cf03ce4ed402281e90022004c007818d01864054069811d0e720be426584dd08110476a92805d246a3c4c69c82b31f6a4f4417c40d3831a033c08e873905f2116c069411d823a54927dbcd971d620cbc7db411d80ba48d408e8f1382d602cc789411d9a72) (ReplayFast.packedGroup 6 0x50c3f1c0b521491ba600386bb062a1bcc3748d1913aa274405a8fb70a02447430991148dd3001c37980cf023a065c11c805d066e1aec18a86e90ede19143f18dc9147228d485547e3800e0cdc374876f0c8a1bcc37286bb062a1ce440b811d028601740cb882b019e023c3f182c116162c3c855d115087602d427088ce8fc73d9c855928f014a1404a5c46e98d7613149dc83150ea215e40038739066e134c947805d0dd2372451c937f087602d430988cf09e6370a374c30b011e001c19b811d032e1b9435d84c527720c543a885792a6217cc39c84d3251e01744158143102e076c40d923b0dba4f04374479b8582457a374c6e5161e39ec309937e8d77033c883812e831f0ca40c740db8d5609f2003c05d29b61aec6e78c8d000e391c17e8323057a51d2003c6bb1d5601746e78307000e1ba47928e7f088a1b7404887e30f8e02d406d46e9800e0c5435d94db191a01746e78d1f1056050c8b286e90f35001e35d94db000e323235dc05d28ee4b5c92686baa20f536c03f46bb8d76441c7928e79060e1b743ee924f0446403c6c95107a9b6001c643500f865e4f627ffcc870286346235dc6bb00ba51da35dcfff29b6033c11f94db2ada047402e814300fe0c5441591650582493475343058482525a12dc305039e099c12d86ba9fff536c067823f2ada1ba6a6d811d00ba050c03f83151d7a20ac3749165056637d407e91068dd304740a1805d062a20ac0678239011e1ba2415c3ef26f61d3a374c31506661cdc7b890af251e029439186e8902f0c5408e8ea71a320c1c04782c10286205c73c8fff0fc61f8440c882b201e076c33f9566902f047468c81430582023c1838b09160a0c5419a8501223a184c3a885f30cfe076c40b881b105648ec13794b10482450c0c482a4a9ef19fc13746e9862a1ba42f494f583120aaaa79c24301a5539e18a8ebca9b7065c08e54d79a720ac46a646798b5219e2a68d25925e908063f587ef101a208c120950704015156a2a8e7d1a3a18247545455a9a21814a2a54d1ab123462621cc43206e320aa66c30124e53c9618d8f24823b047496b54c79bfa40dc74b54bfa97e4e1aa60c31b0d361d42a5dd251293549be18d82f8a1b343649374ef789fa102477b8406a96f15f430e40d3860e034c85840c38046007406154b38b66198aa4fc67f0d7a1c4277bc37708b9047608e82231ded518eab88dfe9def518c08e831300ba527c3bb8f25045a30d4639830709e6024408c8ef70fb9527ea4f807ea94b4a24a6688fea93f08b408e505b861e416aa49c32328eb51d41a25463a8c604740679385844604ba9b3d3671b6a4e146d55367a9264e149b354939c860ad46ec548784aa0a9aa42c3252af952061809242a8ff0e148d954798a9615443245477a49a3722830c67720c1518ea318c8d1846549c643538b85fa4e2aa37c301068d519e85693d8a8c7546408e54298be619fc3a353d3860251ba9e4c6a5220901a612182b100d14ece94190b0a53342c494c91408f7b4a0c3de483192224a0c8588830917f22fc30853a38042212a75ec4ff1d794e461e7842f084544be9c8912f1b31034e07e80d2a723190431a8d92a71f16fc389411d823a4b5a9c5c32503bb0afc1a2411d823a0774608411d823a4b5a9c2c2b10572372a9b3c2bf1bfd4c5621d841e9eb3493c923882d273202ac7ac530b80ba55d46e452f3873211723d6c5010f593d66314821e8dd31ba42f441ed8be64aba08ec11d1eb21ddc0ee81eca55f19fc3aa41dd844e07728dbc6730df13d660ee811d044e023c1858c871eb20b4c05a843b119e036c27087c527722054a6d4f5983ba089c8db8c8691ef17cc9dc41dd83ba04747ac8d1f019e23dc881c777025d23de08e81dd194a02cc68c8fb7019e23dc0974fb780ba32ec183956919f61b74222923691ef346431c8315223a17cc95487ef11aa23dc3304f59aa9632920eec0cf03ba04ba3d6c6170d461d32347c33b29ed17a6280911d0ea2184c30b936683bb023c185811d062a01740ee8dc91a7202cc0df868f1b9e1ddc7ac85e910264bda347c32d220509860c182aa83bb09846c9808f0616047418a868f0eee46dc1698fb703ba206c3d694aaa36f023ca69468f84c2364c04791b71b311a16342868f0a7148d6198924f248e048482e8fed0d8e042a8dbc33129a546a62cf8558a25f18e47554261837e0cb41309558a24f42c468250fb85ba0aa287bc6a50e990986047928304c213049f750a9a5ee51dc7ff506189fe1ae27dbc5f30c1244746bb45e98be6182488e8dc284c30c2c9418815101a044c13081d6823b033c097811d20c23edc2f45015896239927dbcea91f6e089c6cb4fb78166553a45bc33b0dca05be3bd876c823b033c321816f0bd23384113816f194a0cb402e8cbb09ea48d4a7a811d0fd509763f592a882df54042f492f10fc620643ee924f011e05bc12e8e4082df05bc11394668f7b212c95e411da5060472010c30f00411e661908fbe8e8303d407c87a28d77211448587408bd3033c097807f800e322c03f901484bb449c45b407f80ba30d41118c2328f61fac9419259216231f425991b6800f0d5403f805d000e37347548307044634748308143016a10ec06d87c30f8a493c40a912e800f01fc003833300ba088c12e86bb0bd2050c97887e310321f74927808f061e)) (q (ReplayFast.packedGroup 6 0xe9497d8f630e2e3d7a0fbc7390df612e439c86fb0e061cdcae181f71dca40141d282c91bd648fc6f641f78e721bec0ff81f703fa497cae08decab871ce437d8d452b831c7c80683a51ddd56fe7f595bd9fa60e7c77755bb9dd23f941cf8fcc9e5f3b247be839f1ef522ce7bc8f4f1f3222cc7d74dfb8e761ce42ce87210df136a67a387db204d20f6ad8883d1e9a3df47988f8b051e12241348da8907b1c241468dfb1ebe3cbc7a9855f04d219a441e916a9bf71c249888803112a37ec2448fe30fb63ce26fdc28d0e6e0e4c6fd8da90db21a247a255b99f6a1c2481755b78e3e3faaadac71f201956ce39e873b02720d842c18558ab63162c2c68f7cab5f3f6c7e0839f1db956b62b0855f1f9556ae22086050c1d56a6ad48bf90c1a2f42ad4c6090c0e2f5299cc561073a4ce2446c58d0b991d762c6888c859b0cbc95486410fe21d72103c321068e0b3410355a78c6e4312ad2c44d0166567aad1c323227d4dd60609374ab430c34303860eab3f139c9cb505586724152977c31909f64bbaacec85110fe23eaacdc2b9293505be19b816ea6ab00cc0d5858b26aa49d2accc28522d55236a46819f03324162a18c1e728614c762cc931ca47f0c9491f92bca31713f42044fff9ffe37228b0c90f054941be2898de91fd9418e8318bc3087a2f42831c4490886395a82bd16120ae41bc0cc9062a2c345840d2819f22ad45868b0819b2315565e223844d177956560f5921704ce470a8d1d1cd230606648d1559381e203ac2025591862a1d3aac7c31702a64e7295cc4f50a1a4ae48ae528191464a0c92c8f691dfe0214940558d8b820aec38a440b8606181c2059560ab131e049dc55878d4e54ca330c66111aa229aa73c78129cd561619e876aab07167c9a653cb864a4f2a871c2fd057e438a9e6c613279955f630b86ad0ea955ee198905caaef0bf40ee556d8182240aab5c77722254c9e39881bf264e4e92aabc0c12aad204e18381168e331c64409553789e654da790c1a91e4154861809520902f0c6c40b536b83924daaab4c03103d5209e1818826a38b07cc8e2522f8ba648ba307c4e70c1d55561809554aacf0ca41988d54a18f431c2885565861a1d0aaaec30b02315486185952086ff04ec1bf555b99d250246625559a2a63312aaac3970231010e2ba8042aa9f0ee425d554b890209f2aa2c0b3272555061988f9e80330064007809ea4a7494c289553f8b5a1562a9ed067073a41a2a9dc30b022d54ce18c87549f0b3e1428950c7a18e2282a92c325218954861878ce68087010c9c0551986020462a8bc4e509c635ca95ec303257954562be8624aa2313942718bca8aff0cc49f843798f260de42bf827eaa1715cc2bb827aaa0f15d49c055058d8e1b5471d5501a4a25582a7dc31928161d5233ad0cd0ce953e62808400a19b093c17882512199536e12681df86760a9208fc1df023d52e61918346a9632dac81b8b74a953139c2728bd488f711fc23d5477910a11caa3ace2522a63392377c33b0dde521a9a1c2db04f1494e96a8120a2ab077c09051518646494a82ad37f0ee1414639c824d2685413e9ff8b969037206c82a9051033a06a48275055903606ac0d0904ea0a341440d191509037415440d8199034a413a82ad15f22aa067c82a54739aba40dc6a15463a4da0d229ecc5470a761ad29b1c30326c653e23e4cf6b06061f229e0c323272f144c96a8122a7270cb49f8530b8586334a6b4c449088635a2951c32327e14a5613e867324cb530ca39518990fe1452883c5530a921bf287bd0b1272e40da873d153250a5582871c32524ca417235cc5530a821ae286dc4ff21ed434e04c86092a7a454a854c0990c1242a2855d0371b8d2456abd891491ef132c47b821ca14b182404c81da81a71a440694fb7a52a1d12585c5710af21caa3f1c57125451ade2c086b68dff030ca0641e3a952439a08ed3b502ca15f43a740d98022003c062407f8aee54c2003c7e303c6001c06780d903ca07a4097811d032e017419b807f27721d3c26284ff0b021bfc3b640d9819e036409749d1857a0b04721481ba312066c83647198e3206ac8694813a19e438c0d487188fc7033c09781e30626001c19b811d032e017439c807f0fc6205c06c81e903c205949dc874f0026132c34d825705f103660f1811d032e01fc1118f25019e204c05a937708b603640f581a52071204e9bb8812902f1864351874e9027033c05a845b01b243823f1cf25000e088c06786e5267a4cfc9dc80b526ee116c06c8edf03d243840f5819921b5078e0f192d68dd3023c19194d28d77141c9e74677866e0c54a9885730ae21d3a0f1c007023a065c33b805d066e1aec18a81e31a3232ec66780b5060e0acc121957127263edc3f58501223a185c94188290ea242c433f8d0504de3af40d49531238d078e08e8677000e033c0cb823910260cdc374876f0432047433b88130286017435d8315032e20ac067808f03c6140405287e2902701746d5808f26151ba626281e3823a050c35d93b9062a1d442bc85f30cee01740cb882b000e0cdc04781db1026206c927923b21621ba40f18ebd2a624f04a3141e383c637d2374d5711bf919de00380cf023a065c11c805d0d760c5441583370e721ba410b876d267e191c10a86450432134c9dc8751054e4a3c2bc867728b20fec3918a39011e) (q (ReplayFast.packedGroup 6 0x96461f93b50d2a401a017c73b0e7200ba45ad2c5282e243a459c04b03f921a6019934a907b1cf439d83632a7d000e0d9800290731cec39c85ab0ded20d62d484950ded1f6e2b083ab273d1c5e2ae855f20263fdc1fb8fe28e034a9c44646b7832e01b21e9c73d0e760d8c8d440e38082079c0719328876f1cf426d82f709a213247e68fb906c619e21c9c70926be01da163d5b307f20b1c7be8fdf009a157432a8fe10b463f943a5839908fa120479c87d71fc50b1ead9858306c21cf426d82f709a2132409c86790b4a0b1c810865500f10b1ead985a5058e40447c4855d009a1d2c1cc847d09023d0c3eb901e858f0da432a86590dce3fcc1db847d09023d043eb901281cb1cdc39c87031da9011639c8f648007065c17582f1054a06e40018ecf1ef23e84026858d058e3ebc1e980451f2a03942b0873b0e7249d42e6870307f224341c98fa481cb230c15681fc808b3b3c0dc8fa107a6065c39e84db05ee1344264813906c2160cad986790b463e647d4804511860ab420880e51f3a22d477c4045ab66168c7d484d102720d84264873d09b60bdc2c186791f32011476781b91f420f4c2c681970e761cdc38b8fad0e02054c0f486b71f4a1c0c9b747178b1a157c20885cb1f3a1954a138fa48e0315a4171873705e21c6c240929487a70eac1d28f951f3216a4ad942c780063b3c7bc804d1e9e06e47d0819705c60bc49b08805055a0b1c1e9839907563e542b485cfaa9611f21e9d32b1e690b1e0dc80031f423de40cb8f4f26c2194445d8801258e163476781e903ce3e9477c82c71f2a0f4c1cc83a508fa3e6424085af1f5a3ea438282c887a715747bc8f4f26c2194445d86bd0b1a22cc2e585af072719547d442c7805a1574a0c41f787c24c1a001c1b9032e000c0fb82c71f063d5c026859700ee201415687011f8200cc03983992b5e0f4c12c83910b9e4f9c0b390070a7620d4242934c8723003c79e839107250f4e03b880307a60a3439b87390a620b14381833f0f124032380c19703723e0c03b8805055a1cec39b85830b9e15a412c85310e061c1c80384810d69173e0dc8f83009a065c0f38221045e3c0c016806d01a2032479142c7800607dc17882eb054a1c2416383f90e023d347c3828f0aba19542e78e0507320eac7bd84b308f91c061fc87090b1207dc0cb804d00ee201432882ad11760b2429882590e0207f47e2470187f2065c2b481e7045e3c1c0728399075a20e47f946e79efe3dec7be83f71f0d0b1e00181f705e20bac1528197058d173e38485cf0d5301343a545cf9e9a0a3c70284b91bcd0b1e384858907f20b1c7c38f4d1f12157435485cd11764c1445585ce8d530e942e7c5af1ef90b1e1fc87090b12013403a865111760b1c7ae8f5b26de0e942d78f5287f31cf439b83f8858f013403a86511176201415687090b1214c412c82c70e9601cc072936f0ab600ac0b381e903ce3c1a163c7090a6209640268075100a0ab40fe8399074a0b1c2d78fc708fa12047a187db203d16be39e87391dc50b1e35e84d109ae125c7dc847d08da120441e41f783723b747648ec30b1a1c240fb85af0a5a3b942d28ed309120b1a2d7c19726c2194445d80570e1216342e785c9073215842af8ed11dce120423e452d8e7a1cdc32a8ee107f307a435441f7832e4d8432888bb0b1a1cf439d8739027256cc76885612672172476983630ab215f477086550c923b92001c1b905e20bac15281970e761ce400181f7005e3ba20fbc73b0e7207dc7c6802f8b5200ba0fbc04d02f216a48048f612622201415681fd1f9a07dc1cc847d090236a20fec3ab0a5905e602683630e7a1cec39c81392b6615642ad858102f207f40178f61204e1c2c76341fd8e761ce40fe41798e761ce40bc81fd805e40220bcc73b0e720eac7e6802f892a1c02001c1b905e20bac15281970e761ce401795b3000656ec79795af0e0256c424282c701070e941d58fb88007074c39d873903fa000c76e8ec91dd23b4414586f90ac21c0c0bc400383fa000c04141fd8e761ce47ab8f611ea63d44ad887010df21214381838d26da4ce2001c28b000622a49888fda80071cec39c8803100a4d24156800300e6121401987011f99020e39d87391f063df47c68f7b0df21584019870311d900be0e981b905e20bac15281970e7216140418f831d923df47c683a5005e1ecc156930511860e3497d84851f161c6c37d402f874a01cc0178f308107074c0dc81970106168c8048ee91ec23f941d29311100a0ab40fbc073005e3d1a041c58503a606e417882eb054a065c39c85af03ee0a2c7618f571ea63d741d2841d1e221b9c37d81fd1176230c32882ad00b6104431c8f5501d21c5c7a8804501ca3bd404181e707f2028a38bc3a526a91b9e7a983a50a76161439d8737090a1b9c1c6886510d24b1c46192fb1ebe1ad4240846d1ea215849cf41f78b0a06e40cb87b9100a21a40fb84850e2e3d4c1c98f388e2f065c1c682c7074a3d5c1c98f3c858f065c76183931d8107de0cb85850f72194445d880307a614ec0dc873d0e6e1ce437d87032b6e07dc0f982210c3e0b1c38b8edd1dca3b84164c55d0caa1722163c585032e0b1c76e936f1dc10b1e29d858511de0b2416341f7832e16143dc880307a606e40fb4717832e0e9416395af04b215a2164c2590056059a0fecec31eae) (ReplayFast.packedGroup 6 0xf2c208859b1e85016600182e309921cdc17884d70afa1604a618f411e8a120c1ed8c6f18f21a54618402b80b213ac01580830a560b1c7778fb50abe162c97d88bd1176230c9639305091d0b1e29582c72a1d123e7e982ad0e5a123a295c4eb00b2157c01580830e5a148c2dd87030e3e3f342958ee9267222f445d88c3258e4c14156848e8b771cdc39c87868a573ebc0d58ee880b300ac16390092b6a00ac16390091f8213ac39d82eb0e720bc4295853b0afa1bdc37c9001090a3d5c1528edd00b216548024059806601642b580830b220e34432886b258e1eec983806f07ae0f840678f030b73079c052452b80560b1c80484eb1f423f0433f80030e7a1cec17184c905e2135c09c827d09063cf40b2826908e2005c61985591dba16ac0cf8f8289d700ac16384eb1f42401c804852b0b723e0c0cf8edc8b731cdc2c0873b0d3114ae27582c7200e1cdc2c0802b20121c6c2dc900100063f0426d84c9263e3c0c20483e118ee31e4386852b22b916e639c8edb201913ae39c84eb0ac215742dc44eb8056020c39685bb117a22ec46192c7260a0ab42e68fad1f961844773848f8b1600cc9cf88b3285a4c1c23083cf09d6123a2e6c02b01061b9c2e68f371da2013c99545cd8b02020c39d87370b9a1ad423683730fb600f476045cd8e4a1c6c81745bb8b16020c39d87370b76160437385cd0e06127435a846d1fa63d2c01e837310c21eec777804f03f91b9e2c0858b0056020c39d87370d563ebc7ca8f350e3600f435a846d06e6215c98286e710723d3c242805907191b9e7bc81a31d9d1aae0d581a11d92160439d87371dd21a6638d86b5093e20e22ddc0831f5a16ec308c1ab1dcd16ee2e68703093a40aa29acc6b18c21a54617402b8a6a00aa2cac73d0e720bb2072c5610aba16ea015c0e5058e40348128fd307f2407439c929b0106000c015931f1e1e0f84311869910ad00ae001802b0072058c0f38f0e81cb184429a80e50caa0fe480e40e5858e184429a80030b2a0394a878c8e8b2b1c0c30885350b2a020c7e985610b8e22ec34cd30511563d8a32ccfa503563b82308c2c7201a14d639c87370a69173e392849c81cb1af407295b88b930bc413e458387f2400229ac5230a630d543c5449d8e6e1ce476a42c787920b1a03bc19f00ed0b1e078849d0a4a117a06dc5d10ab1020e1cc808301b61e4c1638531076e56f2298c53107460e7c7de45319db20e6c76842c78732036c3c982c701063b4c7dc83a91fae14b67f583b78a460eda24ec00309b613241fc94310811036e04182c70732036c23e83f70a4a56fc1dbc7370e720eda1fbc00309b6132420181ef08010ede394878681b7020c1cc80030bc6020c00184c909ae036c11a928c81b70b8c17880da8107020c163839900060b8c17895af0b9e08d2041c2c70732000c041823508fa0edc041c0831da60e7476842c78a5a14c44868399075a14d41fb82c70356068c24e92dd1ef5127609c8583107a3de21fbc2c908fa000c11a83b785c60bc4aa542c98e061cec39c82c9106a3f32164c7091f290b1e1b1838300061cf426d82f709a2132409c83b72246160c11a95b30f2611f40e6883d0cf209642c285a507ae11b432c82c72042120480f86690d32237c32893611eb90b1ead985850272160c41e838300060fdc2e482c9093a0b1c7d243f78f260f5c0019123039a22f445d87cf0ca20fdc2f386550c210fde00183f7093a3fca1fbc4d106c604e4264873d09b60bdc2c1867907ee01e49b08f5a8cb31b9c7c485e70caa22fc16443b780060edc7e586ab1ef64b14030890f050a321424284951f8e3f342c386590cd22302355c58d009a16bc7e38659117619443dc8285005e3d4414a8fcc8cb30b242ddc3f91f890ede1b1838300061cf426d82f709a20bac26482f10272160441e8679076e0a9c7ca8f7b051a311c3928fd28a6b24341c183990e72157429a8fbd0b7356b47e28edb1fa514d623e84810e2d14b648683d30732000c76e8ed1046a11f429685bd0abe16e42dd8ee70d56323a296c90d1da256cc2d28ee509a20d8c09c84c90e7a136c17b85830cf23ba41cc847d08da1e4c1eb8003046a096489181cd07a63b746f385350a6e14b476c865909023b9c382869911c6232c3088da88a5b379c4868ed12b66169477284d106c604e4264873d09b60bdc2c186791dd220f476483990b0a000c1e98edd0e72312c46387cf0a5a194445e8c3f00121ee42e486c71355379e09c890d1da2160c41e8ec92b66169477284d106c6132439e84db05ee19e477483d31dba04cc1cc847d08da56cc2c28003046a09642408ee70e0a19a434c88df24c6179c6d4c49d1dc1312ead985a51dca1e4c1eb8003224607341e98edd07ee3b8429693ae921b14c41d58139121a20f4764873b0e7a0d8c2ac85a51dca134426484db05ee19e4774800305d60bc476182af052a14b46228c3f83423b3a486c53107560e64476c5810afa14ec2b0835905d60bc414193ab008e01847618ec91dc23b9c75f858d0b5e3b942f381ff100e3ba4152802e900f04cc33482950a72201c0bd453187a614c476e43d3827215dc1e9453187320e467d080030e760bac39b873905e23d5c45a8f83054a067c1458c4b005e40242cb83910a621c0c38386c5200e31042c0849f0d6914c60cf87370006312462385310966)))) (q (q (ReplayFast.packedGroup 6 0x1aac77340db9da201642ae808300064b1c0fb8ebb01b64c7a077c05900563ee476980330b0e19542ae80831f3206ac93a88bd258e07dc3118efd01cb0f5c07785b881b70ef44764059805601641fc8fde80b30f4c2c1873d0e723b8c041800305d60bc41fc80e51f8a40441ac8059077a036c80981ef00f212548b0802e83df1ce4636898d0b0e36fc33488bb24c618ac63340db87f2173c80e405987f21962022c8b31eb500e61fb80390dce3fca01cc0451f7a00ac7eb83d31fde158404180591fee00e406d8ff503de3b2a06dcf9d00563f5c1e98fef00b23fdc01c80451f7a1584041873d0e72169406d864b03ce08547808f7f0e0207da0f7c8bd258e07dc1b9405980563f5c1e98fef06c63ef439e84db0e760bdc26884c90272160441e86790ab216142d28ff50caa3fe47bf85611f3a06841c98ed8808b3ef40158fd707a63fbc2b083f70106000c39b813900b23c040f78ff307c207dc96388bd008a3fdc2c082ed107a31e46058f7f0c0e48e476c40459f7a15840fb92c7117a0f841ac80391f3a3b2c7fa85a50706036c02243838e6e036c63c41ef8e7a1cdca8a405980563f5c1e98fef000601040b185811fee00e429d81ef1fe63ef42b0835907ee020c39b82ed008a31ac25c8c94808b1cec39c8ffd008a3fe424a871f0ded01166df86690b1222ec0228c0b12f217ec93140458bfa18344c8926280731c2c7ce402b8056011401c805905da3fba1b9c1e71e010bb67ce80db83563b6202cc02b07ee15dc29a85770072016401583f70106000c39e873b02723fcc06d8ff50b22179c17685590b3a16847fc8f7f06e650c478043738266159c1ad873907c207dc42b930524c64c7433486c10d9e3fdc3938e8685db00e40158ff301b63fd42f380590ace15dc1fb808300061ce400b939b039a4c7c78083e103ee2b4c42d863507a9036e39e859b0e72192201cc73d0e7200e4a19803900b2036c1ed804500560fdc39e87390dce0bb41b9900081b700e406d873907060864327438388263c8a06dc02b07ee0e0c04180db0072165401583f70dce011432d83739f0e068c77042c787ee1b9a01cc411005601641fb82c7200a15dc37390110ace020c001931f1e1200e40fb88610f76508477242c780b2104401583f70dce40441ed8383010616c432d80db8796395a02cc02b07ee1cf439b80591f8215dc06d861d1f89036e02c8fc100563ef439e873901b6195ca198fc681b700ac7de837300b23f042bb802b1f7a0fdc39e873b0272166c2ac80db1df60f7c56540db80060164a188fc080b301147ca81ab1da10116015805907ee1cf439b8045296e3f12022c02b00b23ef41fb808300061cdc0228c6b18be18341ef8c0903ce3bea022c04500560e0c1e5404580b200ac1fb808300061cf439d8737027215dc06d80451f9a16742ac89a7132a18144d140db9f7a1cf439d898f0ab2166c1b940458aee00ac02c8fbd00061cf439d8139058e036c32b8fc70b3601142ac42c7800600ac02c85771f7a0fdc16383df263e3bea1b9c4111f8d036e4d180db191d0b1e38187370e72184425087871fa5016601583f706b6020c001873d0e761cdc39c813900b200f41638567091e15dc1b983db18be31e44ca899118f64c1c2ac88570b0a17442cd859d18ee31d432b85f520421afc9314373891e15dc163856700b200f401583f70106000c09c84eb0a5611b41b988610f7622c476c452b8e761cdc39386b489d71cf439d84c90e6e135c2418ff709d611c42958c810c0a31fa247c2c700b200f401583f70106000c264873709ae123c2c084830abe162c2dd8ff708e23204637860524ed16ee9a592a70b75157e7f7900707b611c4637448f858e159c02c803d00560fdc1ad808300061cf439d87370e7204e42478fef07b631e44ca899118f64c1c63a85f50ab2215c32b85850ca2401493193170b463e0c80486d122d5123e163802b07ee000c24783db0cb631d2247c58b058e159c02c803d00560fdc1ad808300061cf439d87370e7204e498f848f1e0219541f081f71fea31e44ca899118f6215c96385f50ab222f493185a326721afc7fc448f8ace162c2e588bd258e4d2c0fb8f00858f00ac1fb873d0e6e0b1ca5b8ff2858f016401583f70b9a1a642af82c70dce123c80046e78e7a1cdca5b42c780060f746378471058e401a2afc02b07ee173434c80590006157c1ee8c6f08e20fe4809455f80b200ac2e686990b620e0c04180030abe11c41e58c608d331cec39b85810d6a1c0c3928727201a45bc80e800303de3c3a2e6c02b07ee132426b84830b021732308cc7b0d8a31c22e6c73d0e6e1ce430e901d0e4a0d543c445bb8b16196c93a455f8006404c0f78f0a8a6b1cf439b861c8a5731e44ca8c6f0ab21a2c2e88c7689d71cdc6308c6b0d1631a43948ffc83ef00e40fb448f8aee000c98f8f06858f3eb400189950e7a1cec17582f1027215dc2ac85a10b3a0a9c7c59027051a30f202cc05900563cec27583f70106000c26484d70906160424782c71e7913ae00183db07ba3d040f78ef2891f1c9c39c8c5f18ee31ec24d8c71254a1b147a342c78e7a1cdc2c582c71de63c5c32d861d1e810b1e001931e80b300ac1fb8f3b00b21cec39b82c70d6a1c947a542c780563cec1c1808300061cf439d82e30e6e0bc409c8f4504fa14d40b280170ab2) (q (ReplayFast.packedGroup 6 0xf2428a908323d2228c94192591ed2457477f83bd0e1646c21dec01f06c200944b380d121da2c848bc865523d90e4617b80a103ce0e441de8383253212c456f43bd861e13d42a785490a82009c00f80170aa60094228945707c62b0a1c8c0a105ee079c2588b0f0e7e15042a9836115be1ad434591e083cf0d840f3852723c90bde05082f7096a0c3c1c884b907a6109c0f78b0f25b20ef21e9c37d07220ef425884b515bd0ef61c884a70e7e15042a9846d0d6a0ef425a8b0e877b23cc45183610d1647bc7e58fc90a4e0f4a1c8c4f507220df447a439189ea23d42138361250649647b48eff010a17cc20283d5061e1fdc25c8acc85ef028417b8427077a0e440f784f50a22228c92c8eff06c24a0c7b480850be610141eac4b115790e4621384ab07222af20f7cadf158e13f40f743bd85ee02840fb88a311e612e425a846d09ea1cfc2a085530d6a0ef42888b0e877b12d4213830f06c21fdc484923b1ed202141de81ef2606132425383d38d164a6421384f506c6007c00b83610a2228e457883cb0b621c3435e86c50d9a09fc58e8a5b11920cec88f43bd804e007c00b802511f62b0a1c9c32506890e4627c81ee8707256402e8a3886fb0c3c941925929fa3da21b9c42b086e2b2a17bc3dd07b652420fbd28324b254a4238915c81430c3c00b802503ee2a9c17b89430142024436e92830fce228c48588fb1dfe2ac42938361216a0f6c29290bc85ef07dc553830f0e7e153c2a08ab30c3a1814ad592f500022ac447f89092476454c4e082f71576147c16442f7a48e4e9411289f685931ce4282927e858f19fc24141f789ea0b1c21381f70a4a2ac428892b90592228c27e9283155211c4a9442c989ea0d841b385112572228c33f92832a5211c42418aa883ef07dc163c4f506c207bc27c8ab1250214420fbc1f71562079e291851b03cd07de213830f09ea0d8428a92b91142228c33f924f250649647b48eff010a17cc26a8aa925321a2c5128ab709522aac81b8a4f049a09f4188862714dd07be1b28361281e100c2f980852921079e1b08fcf1fa6146493f417988e20dd2077c53b0a8a1882072c04b00625092071c6b1241d036e186860709ce1d1206bc08f167103562b381f68107141422e407180e2322475385c31cc501c60388c870b7e3192038c5c10b8a398202cc05d168901161878eb88073104c2088f288057110c7404003808a12e401580450072000c11a84db05ee0b8c26884c90e6e01641bb867480b300ac1be804585c600ac23e84810006172411a40398056129c24f847c805700ac01c80610b5a2e0c96e4039808a00ac1e980590072020c06d8fc11f0600cc2b383db009a4c1c43087bb01aa01c40cf8fa081ab00ac1e980590072109c1fb80d501ae3c8c0718f0281b7011402c8039084e0fdc04180030e7a1ce432d855d01b63dec2c681a3009a48e407788bb03e619443dc80e507be3bec98f80e30a763c6439986531f8d0396142802b0072109c1fb808300061ce462f8c7b005e0b247e68c770daa129463840db8072011432d8059010621a496388bd2472036c0d58f7881b7011401c865b07b6109c1fb800318e9011601583d306c6016401c842707ee020c39e873b027201141638fc5200200cc1ee8f0701b640442d285590b02404c0728f87034601340718f2701aa01c43da92c711fa3d02072c2c70056036c808800302f1036e1638fc5007200ac06d8f8700c2000c96285ad1de201141ee8f070082079c0af92d3092a4ec206dc2c7007201147e283dd1e0e00ac1e9900100b200cc21383f70106068c9e180e31e4d011601c842707ee07bc01583d30072109c1fb80e500b200cc01c92fd10c21eec16380db008a016206dc0590072109c1fb81ab0dce3e92015c039084e0fdc01580db0dce3f7a06dc02b1f72036c7ed8039084e01641e583f70106000c1ed8c5f03563e6206dc05900563ee401980390106000c2bb82c71fbe159c1ed930710b6232c06d81cd06e63f8498687291fd50dce32b93ae81b700ac7dc8039058e3f7c1ed80590066020c2b3930710ae19442bb80030e7a1cec09c939b002e15642ce85a11fca3df403b8f9880b3016401580da80b300ac02c8ed285db105478d40598072109c1fb80590dce3b82163c039084e0b1a0f7c6e71f890396373900080b301641b180390106000c39e873b02723b747728ed10b4a15642c08ee701ca07bc99a88bd258e23f476041ef9dba1634764817980c245d2072c70b1d9d016601c80030cae3b74768858700b23aec78b84151d7e30fc76482131de1016601c842707ee038c20a8ebe807300ac02c80391dba036e1e98ed28073016401c802b01b63f6c015852c81b7016401c83d3077a0e4202cc02b01b601647dc85af1f8d016606d805900563b4c39e87391dc63b9202cc0db007200ac0728fe1006601642ae802b01061cf439c85951efa56c40268f990e963f942d193d70c9503be0d1804d0eb9039606d803900b215742d783bd0b62020c00182eb05e23ea40d580e5116a0a947ae8f8918760a3c0bc40e58b5a16a47c486a92041036e01c80ef0b0e016432a80830006036c0f792c7077a03940d58c6681cb01642ae80831f2a00cc0fb862301ca3be20f7c5870caa157404188bd0b9648e40d58f79077a4b7206dc0590aba020c76780db117a172c2e3870b0e12) (ReplayFast.packedGroup 6 0x505442687a91092493c01a8b0f0b5a2ac4191891f06ae03dc2d78b1d105a0484028807b253a48d22dcc4ff090516be1b1836106ce11b425d8507092e1af438987112a7a0e9423891aa8b5b162c54285ad01622c541918301094e12c45788adf01fa13bc51c83190b5e5054424884d249e491c3d4903720ba296c58e824d067609f4a4f93be8b5f0c6415c82c314b6267c126827902a62754180836506c2439c1a38ac7109611442808403250652d22d6c58b025d16563c680068b1b090c15a86cd031d162e093895906aa001a2c4c36506c2186c04e92b28b0f140456343dba3ca0f8485e439181422b442a78541002e0d8401280a70c4a278404c9153216a430c94183db0721160e22a91e48b0311344a3447f865e431a140c28124fe0b843a883611f9e0d9c7a4848308e2159a140c2f105c6000c14080031eea0d847e983671e96120c23f456781422ba226fc36506ce40a481584de8abf4e4443d87dc8abb10e44b045578676546a29ac4430a2514b692c8efe8a5703048804523954e2acc2a7854106ca0d9c55c861d0c0a000480e84de8a370cc404894d28a3310ec21689468a2f21dc46c450381662832275c0b31431136e26d8acb0c1a276226dc6050c0e2712252c0a1153912860508b1488b3116422e84f90591123e2c993b688ff11c41358a2c882302444e243d592c225bc3038928877b0ca4929437d9576104c208924a83ef13e4a0740a1814202c40f7c1ef06c60d941b3838b0a4e145c28f839b1fce3fac26f41ef86c2149c28b851f1fa63f3c93f40b181420e642a4854106c611fc05883a907360e9c846848f210d02c623f837d016207dc05880a1073213d42a0836306c207bc0428f690fce242c17b908f077a0e7c84c8729161e4bfc44c90930706038420e9038877b02841cc80b10a9215041b1848f23f50bde1d5951c83df02c405084f5004e007c00b8361004a07bc94c836b07062b0c20285f31dfe242491d952908e2049c542832326c507be05880a106c607bc17b87e712163bfc1f090b7073e40c217bc0b103de0df4187854f0a9215042a991530dba5164117895883ef065c1b0851511464a0c92c81f707aa54a47b4915d1dfe00d4042856b0be610140bc8abd10c21e9401b81eb077a289c0a982f713890ef634683bc88ff0d84058847f23ca0d8c8ea80a1073215242a09079074a123c8ee447f81420d8c1b0847f0942475c1d6907689430d8c1b0847f23b602841cc85490a82123e39485da88ff02841b083a3210602841d083a306c241ec05083a3073215041b0872925fe104483e437d816202841be83990a9215041b1836108fe41e484c9085073a123a23fc3990a9215041b184a107360e9c846847f210d12861cc85490a820d8c1b0908320ee0e8423f907a86fb02c405083990a9215041b1836109420df4451851507520e8c1d691db08fe475a1bec0a1061e13d41b0928324b20df47b48eff010a17cc202899500d6251c093862714e9128605880a1061e0d844cf806b12b2049c54294b910964a0c92c8f691dfe17cc1be8085080a2b1a1bec0a1073215242a0836306c20df41ea91e523aa0e94247d08f08ff1ca42f043f9862e486a1eec4b315bd0ef62598acc85ef457433f873f0a9e15041b081cd0c3e454c06d8acb09aa2b820f3c135026e203206ac32d2b4902c607892f3014302c41de80d515be4a641c181e701420c3c27a872f0a9e15242a08027003e005c2a9802505ee11445619457079e4bd447f890924760f4ca9442f783ce035405883bd15be07dc47982f701421cfc2a083630aa60d841ee84710972129c1e586b5161e2bc48a385b123ee122438643dd81620ef406a8adf014249ec25c8b0e87a711bc41f43bd85ee0e2e29285270a2e147c7fd8ffd24fd035625880a0816f0d941b084fd08a2100a058c2f709ea144c1e983bd03ce0bdc050835706ca0d8445088a3114e22b440e887b250649640fb87c711aa54a47b4915d1dfe021406a867f0ad617cc42b886109aa1014204891d08a213242658ae1129a4a5c2fa808713960f7405886890cd628b4ac78997071602dc31c820501ba068c331438b93960c3c39789fd1016088c478884514f20c7c52940b18ad61e5493187410c6202c41c5842487bb2b8448e83570d02498c31894b287a7079c1e988a307ab4a0c92c8f6907c23bfa1e9c2f709ea144a1dec2f70a2a079c05088a303ee0f520f3c1e7097202821c8c8a30a29079e17b81e706c20e448f2873f06aa1e3a1c8c2f703ce0e44050873f077a0fe4247808507ba11443c783d30132128411889d887ef51a445043d385ee1cfc28a83d315962b3445188a70a06496446a95a1251211fc4e28a270446563c4fc83f71329123e17b839109ea4fe47b443dd85ee079c1c883f9010a0f744b3848f128e2584250c30f2b55123e1b28ef707c625321eec08507220fe4048808f07b90fe617b84f50be64b4477f43dd877a0bdc0f383910e7e155c2a785490a82154c1b083d307ba13f435a878f07f22c844ee8223281a283c32680b70c7243aa1fcc515061e13d445188a724b223543fb889913962b8451682232b1e27f44cb83f78c724a2a1f1c68b25710f7617b81e707220f4c050873f0962140a1e9c36506c2102456683d3231224221e9c30f06c20d9c8ae87f70cfe120c55e43bd81e20d8417b83910142))) (q (ReplayFast.packedGroup 6 0x3d943c4811106f618a422c84e10162153c2a485410a0218843d287890c52150400f801702c645d482b812c89c33d941bd86290f12044422c85f3062a4474058872306c21454451928309c2271422d83da89c3500c8a9894688b31c8c2a0855309b602c40b286b50ace14542fd88a3250611642a785410c3e489c34586611649136e39c85050a3e153c2a0861f06ca0d8493f840906ce00021bdcf650eee136c7b2878902221df43bb877b0a82154c35a854f0c3e02c43af8629024e159c28a88a325060dec22cc3d501423eec4f0437b80f214542fd88a711aa19743848705239104467b287890e72153c2a0836506c21164088877d0eee187c1bd84e124fe00041b380f10801138627e84e1016202844f0875d15a1136e0508b2486f71e242a785410c3e02c4314872310b60d9c330896127fe27621b3c4db164a27843048ad0822311643c48f650e7218a42a7854906f60d9c27f93b911ee17cc08880b10f4a04b633089a282233d9439c836709fe4ee42a78111025a0e46292872886f711643c48f650a9e15242a0836306c2187c422872310b60e4405884f7095a12ac29182c90bb614941bd485b86ca0d848c548458f12153c2a0861f108a13dc27e839101612116422812d016121163c4836506c203c4aa687ce88b31e247b2854f0a82131426987630a0a02c425884590c3e049c41ec36506c21c8c20487ce88b3153c2a0836506c2049c9dc872308b250da41cc96127fa276241ac01706ca0d8401284010812114404f47cf8a9e150431093b907211e96113864c8f131e243d247b9810a4aca3d2c38b0a9e15249c2864c8f2b13ec16447938eee3c923c4c54f0a92089432646618cc214522dcd3eb27d111ee18c92da86cf0d941b0836708f616e23aed3f922a51d2e18590a88e6713a41a545818b02143a396c60911991ca62a7854106ca0d843918403080a1c5e280861e8b0316044b084431595140e28189608e230c8ca37458188821602373c30325e91b46181913c8d570ac417e94bb206d1a661b28361084e10041b9455d886e1572335c4e90d311786a68884a8b074fe485841658142178425c84b30952142c1b086d102ca2b5c5558afd157e111c3b9836b0b05059625c866b0bc2049c35585e109d212a425984b90cd6028409386d1088e143c450924f0a9e152481b86e714a62ba419d86e50ee61dac0b2864c8dcf13a4223850f11464a0c28586e70d32292a373c33b0dca161c15482dd0dce537c393870188aa196a373d0b114851b462748af515c22acc565843d0a1e2284451924f250640dc8588a5f0b0e28f2355c4e915662a9c53784410d330c04ad145e18972178421b84311565178625984e90952143c45192830bc22b5c8588a3101420b1c57e45e189d2143c450924f0a9e152481b86990c9a1aac99e85e08d571dcc95486a98142284a34cc4e90a1e228492788a3250640dc34c81658dca143c453887111464a0c25c84b30d522aa41c28587145a204c9ef8a2d15522b842a4854106c6005c2ef8165132e170c8da826522d91aa637284b90a9215041b180172162161c5128a3d070a4f7c2ef898702ca170c8b691b5034a0eca34cc4b314a642c450d80a1058e2992340d0630882565a32dc36306c2196c847839d0cf30e9483c466b8972142c22e84a906c6007c1b08025018a19ac57a8951155610dc05a90ef21d20e7c81c466b8cd6009400f80c50972142c22e84b906c61a0421b86990ef629bc33c893c8d330d8c87c91fb016a0e144a14681951a25843bd80b5087243e233cc0b5070a43ba335c4b3095219ac25c850b08ba12e41b1867512c2250c21b838523f61ca432d467586464fda335c95115ae02d427192a28cb70d8c1b091d505ee47c232cc33f25cd195643a88a68ca744c41a2464b92de500c4f0464986420d1a30ec2b90691184692788a111f517f621585128bf7028459545e1a55227ba211c87b0c52108a2e8d24f206d17363d892a88b9729fc1c28a6e8b931a34273830925a21d0a2e3c507220d06760ce90fc8b7710ac21c8127128d162e4d689831246549c4d143e9a162430423b43dd837e0e0e060944a816f10b41f440b1961202c42a785490a820d942a983610b162a1418080a1162a0f7458780b70706256415f834910964a0c08b81130dba1384042808f158e102430d9458816f162c54280a1162a0c04058854f0a921504013801f002e154c01294b9109602dc9419459022e16242798ac2816f162c542830101620d941b0884b109e4a0c46a81170226454c27084ef010a2b1c56f8409080602dc2f984272a8e2ac21eec58b150a0c040588323068e212c941811709de0f722d6c8f90e291286188920e858f1404a1e40b18b160d8c1b080b1095212e42598af115622b7c23080fd14720b1c2508a5b021244a4822839f2255128612694e309410b1e54282c70941161e12694dc858f0c8c353831904fe09f41268a5b289e042481b81531f4e1fac4ea86d525062c748a98587287902c658785ad1562162c542830106c60d841b385c7282a16ec058884d09c213bc3d48adf058e1c522e3cb0f06460afc15c82c31472296c4cf824d1faa281c2d7d4c5068d02c658785ad1562162c54280b1162a0c8c180836306c20d9ca0a9555109a1ea42d78adf09fe120c33f87150b7754f41d283ab235516be2c58a850602) (q (ReplayFast.packedGroup 6 0x44400f80250eee1e4c06386bd018a116c111932d03c505ee19993be80ab005c11183670d7a1c0c09580b10222153c2a48541003e154c1db85dd03221bfc1aa80c709d2162c02a82ed14190156088836306ae0d8422685c10a2648748f491ff21fa467c8e388a70b260154275813303fe0aec46a817b0d7e18ac95687fe876f08b400b437b89d20dec506905314310dee09580b106f6140c275839d889a0e0619795a686f704ac9c980b086cf005c111854f0a9215042a986ff03c60d541768373022218e488042ed802e04ac058850309d202841968123164a493c79288a10b01078e00b812b01621aa4506844d09d241bc50c87770f26116c17640e18eee449201cc7811eed009e78a819b0352467a00bc12b016213a400b81270e4600e40138427025602c41b2836101c224a44b38923014225bc4b085c10a26228c453928311aa454c33289470be64aca070c027084e04ac05880e1024e20e20dcc0b521f9038601c812b0162009c213851311464a0c07088a711aa049c00b83670a9215042ee872306ca0d849f789dd0b8241241aa90bf0be64acc1bd40e1a7de25f200bc039024e009c213812b016213a40708839002e4fec4be4017825602c40138427024e03842748165002e4fec4f34017804e049c1ce8723002e150401c8163025602c427484270a26229c46a88a1249e1e04070836506c220b405584b908be078c95985f30cca059e0d581a720b10386274816512ee414c4b04039824e009c09584d9024e089c0138427025602c401c838109d206e4196893080730e7418a80250a9e089c0e58127004e109c01c812b016204442a08017066e1ddc3b780c701c2131426988390542414496481670be606ec2d88665231223621cec127025602c4013842706cd0e0627481b9126225dcad3896086ff4b4444c436789d202849fc864a85930cb499341b98372279c27588ce8373144c45088a3248e4a0ca0189d9274a26c20a5c4e90a25038608883370ede171c063c3370ed5009e0938729004d029e19893f681470e7c8fd4027825602c406382c9018e15242a080270bbe0d8405380e123be0d8c8f980c7212208cc1cf80a281c3009c2a7814a804f153c2a08621014e031c1b1836123e6477c903839d01460d8c8f9836123be0e742a08027003e005c012822b04660dfc0b18f1d131d028e55389c1002e009405190b91285029e06380a70cb60382053c5f3018e15242a083670bbe176c0dc8781014e07aa070c9c1154e182455940c786c60d8406383ca814f005c1b080252422029c1ed83812179031e2a785410c4203840888549003e005c012812701460d541db959127721c9c26285dd224a089c06390bd21320f5406890f8876f153c2a08621076d0f564a3897712522584498860911a10ede1b3921086f7104449442ed804a007c063811106c60a068fd9215083a43e2076d0990336466a070c12b0b7602c201cc4d10992152401c80e107920edca0d828081c30bb407680ab0072109c2648737025602c41b1836506c203a41ea842f01c210247ef8fc5200202141ce837a885f0bb426487370a9e150430f883487ab03b401c80e905da02ac21384c90e6e04ac058836506c217cc204808527ea0f521bdd3f512850bb601c854f0e6e1504312800306c60d841b38fdf1eda3f1480e83b70b9e12748008fa520261c0c133856e81db1cdc088854f0a820d8c076862506ce3f7c808841d1e4d03b61b2803909920d84176840901da0d941b084c905da1c8c20442ed8e6e03862a785410c3d00e6088836300723fd47eb80e1083a3c7a070c37b01c20d8426483650e46100a01cc4c906c20d941bd840300721c8c070c36106ca132407084028073044401c82ec87231e9c3a2438183aa27121bdc12b0162153c39b85410c4a132434c83671fe50bb608883631fc20bb47eb4373818202d449842818502137a164c42b08622a9a0fbd08307224232096cfb7273104461b283610222109c09680b105920dcc28094f90806186c04281f686e704b40588111014210dc59242c9825a02c41b9811083ef13a428888a325060464185843713b104b608884271eca04b400b836506c213e40fb82c908060dec1c0412d822204a428c8acb085e2582088c459025a1e247b2801706ca0d8401281110a3e136c04f80a708a64c2228fc4fb0f2a0b849644111825a04443c480b10a3e19ac4df451f8a2a22b442988a30142147c941866b0a470d941b084e1061613a43dc81188a3f12944f0851d8646558227bc4f70a3a488438391c68a3b1c1438591d289ef47449168709243d116609681110f123d943b184590a3a02c40b2878f0a0202c428a88a3250619ac270c9bf22a629d222cc73924fe000422c83670eea02c43358a8d137e182453a4459802e0d941b0802508121004078809e825b1e24096854f0a8218841b2836108b202c42928eb70e5111663c4812d0a9e150431081110a160dec0974391873a42721bdc36506c203c475b4111824e0442096c54f0a821c5c310411186f604443c48f650c52153c2a08459025a43441c88620825b18a47b2878906f60cdc2a785490a82005c058816509c213dc3b684c50f9e20f4326872928463b7c1138163103604b227bcf6506f618a43c4811108b202c40b283150e72153c2a480170eca13dc93f875105de1ae43d2927889ef) (ReplayFast.packedGroup 6 0x372291c4590ed9147e37886ed00c1146618194508a07138c3d3914088ef118428788c508ed13ae18087df00491386927923089bf141c3b444db8eea0c643a844d78a0a13ec3b684590edd1346ab692a887d313bc07e83e8899315b433487f511d21b62252c00712a907f63a884c509961db494782ac809b158402681a303fa239c446449d84fe448c26a44978636530440b92c90c2a018222cc5a3259217ac03a44538dca3f0a217c5eb0b4a0182208c4050ad207aa200c30329710ff6271851087f754a47d18f68802f005c82a43db802e53ea1dbc0170bd10e4e00b869c8723005c1fd42f3802e4d42178c01705e50bae00b937e85c7005ca1f42ad802e0ff214fc0172855063600b829e8317005c4314187802e502a0c2c01721fd060600b914281cb005c3a94075802e4452030c0170ab100a600b8028805f00bc39b873900c101b6273839080c3149c298405fa6ae0aa40c6403b8076362c31a8d908077190431c8ea2805f3bbc030806d00be403401d802f00063c847ba403b80063dd402f900d00c201b4777803b25ba3c847f5403b80be40bc8068fb500063dd47778f9100ee200495b803b1e95017e030805f1bf640ba02fc01700c2017c7da80031eea3bbc0d280310e7a0bc426b80750e4e40ac2b687f50ca201dc7c8813b0b4248bc0c940759f6a1044030806d00060b8c178840104f636b41478f6280db3ed4381806d07b640bc3838401205501b63818fb500061cec17187370e720bc4806870b2b7240ac37c853b076d018621780611fd6243c17582f1282d018600b842f02761cf439d8061201a16842ac81b700d901867da80031eea3bbc0d28031074a158c7b180e50f6a4adc1c9814e80bf0bac178805f054a017c7da80031eea3bbc0d2873d0e761ce40c080610316061c7f588b900da40341d28c6d03de307a036cfb500063dd477781a505c60bc42b985752a1640acade8267185d017e7da80031eea3bbc0d2873d0e76134426b805f00c23fac7b1806d205e125c14784891882378c0c295bd074a22e42ba900c80db01847f58eef00063dd439d87390b561be439087031e42403202fc05f205e01b4017c02f1fd501b67c88fb500063dd477781a50b3201b4402807480db3e442cc805f205e3ed40018f751dde069401887fd00da40ac2b687f50ca201d69db8f6280db1cdc39c871b2ac64dcc1ed846d1fa61f6c806405f9f6a000c7ba8eef034a00c47c8804700ea200495b856d205620141568f6301ca01b42298feb00be02d47964453a6e656f2217c2eb05e20a92200c0030e760b8c39b82f1080110460018f750e761cdc12c826720561c9c407440184f2203a1edc73b0e7254ba1dbc27926610e4e0018f7504ca3d2a1c5c4390a250df619b957886cb19cca434363802e1bbc1fd436185561d7c38f878c82cb0c8c0b24357864645520f7c83724924aa20dac2c3069105962748111860244f2058c2fd2445007e79287252209005e00b8301003e02c402ac4e90c4d007e00f80550221007e25b8527003d044625a81ef1575015625b85490aa6128c37b8055096a04441b181ef07162aac362888f06fa10549014055896e12d40f78ab680674afc47d401f8946044400f4017802e015425a80b1076e2a3421b803308a213a428688a11146493c94192a909c208944fa4033802e015425a80b107262a9454684370066059454a85490a820d8c1b083cb094e12c42d885dd14fe29e41f1913b153a2284452888b0f521c3433f869114420c640da9119149506d612694db036a09ea019c01700aa12d405883b707262a940b28a9507b629fc3648a8d0732033c48d836306ae0d8421b83650b6216dc38483cb0962114453c84e914ea118489d83cf114220fc76687351f2e3e4c019804f0f6601ba1b2c01707b60d9453f43db894e01521b2c01700aa12d40588393154a2a3421b81110d7a059454a85490a820d8c1b283610d9a292c19d8771098a12c453c913b114e235433186650c7217cc4fa83db079610042ee8a75044218244df43db802e015425a80b1076e2a3421b84b114f244ec45388d50cc618e44fa866508a229d43048225137d0e4e00b8055072622849238fed0972129c54a86c514fd0e4e02a84b511f602c202ac01707262a942088a9500aa02c425184af14fe29e436284611fda244c95a85cb0915015600b8411152a0e4c5528055093e29fc36284e92a81015600b84e907262a942088a9514f250242888a4b1142228c923928307b60ce402a4411802e2a3400b8a6f09520e4c25b80b1096629e453f8aa5088e44ec45088a3248e4a0c9d2871d13ea292c19c83db802e42c451083d5849a525a1c9c39302ca12dc0584393802e2a542a485410bb6005c53783b7072602c454685bf088e129447d88a3114e4a0c46a83d50b121c021eac017137e4ac429143b7802e04bc1c9c017096a07bc537401f8a0a007a1bdc32509ce1b421b9c78d1e490d9e274851122620092176c3030c4d0286282876880ab20dc4fa402586020e4a00fc76f0ed20cec8834017824e04ac012801f018a0154088801704460dcc058855d12c224c431c90f508b613a482980a112ee1e4c4b741e38f023c9202ac017044604ac058805502ca0dea0c8c4e920a5015609580b100aa005c590844d09d2064459882230662569c5074191825601542fd8b21002e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x77e06a89a0827f04bc09d813f03be15442a585550a861bfc061813b027e00942dd8355069a0d4415388b30d7a02d413841f5818615442a585430276155437f823b06aa0d341a888b3116a25ac493892d0e5e0c34196825b0f2a169494789731f2207d42e5893684b71cbc49380150272008c7b88fb1013e3c3432d825b126922d62aa85430aa2152c37f823b06aa0d341a880b511673cac796928e9163139c1c545a586aa0d341a885a491571134ad0483d862e41423aec33d0eb915be4bd856f0c0e430a3b8c0c312d61e5410e8607065a249c111892c847f20f47d481991f11030e061823f069a24e418e813b06021dc449b833b12e60d1c42487a1a48e472c7f64771818608fc1a689390ee20c044b1831d05720d0442492470f4217644b947a1847e0d343b880c3063a24e4180896305720d04424924f067a4aa44964771847e0d343d0423f847e030c4ae877106a20c6449c89350692212c428928310fe42c44a484af0e6625523b8c771018624d411f8737251e3ccc0618307047e04e47b3895d04d63eac7d883550e924da43ba92ed127200044b98f9b0cae521211fc0c312ba08fc4558939044e08b44969375124d22ae061833f0ee224e449a82bf12c61e8625b812e847f030c490823f0efa24e445584b712c60b0c3d048ab8186248411f812f0efb1cdc1aa877c847f0d4418d823e8f43030c4b1893912421cdc2a58543027604e411f823d0bba0c6c3d0928f06920ce419e8849126e52bc4b9488d8f020c541db48778a021d523b4d10d278e1da2435c5c300d60ed2434c0f300a21e42431c6df04aa0aa242dc0f3051e042a42ac5070dc61dcc19e876c89d703f4275484586060152034c2fd00d11ae619486b882f300f40bc42f7874e0bda3bcc333223d038e18c80e285e31404abe42e785ce0bc2229c77908a520f60018f6e84b7075412d41f583fe07d214cc2e5053101a618f806890730c1c86c4837867a56021c9c33907250bd60cb91c485df0bbc866412585720492178c2f505e120d6283879d0392147a407c5070a3e1db2402c5070fff0c5419b85238eee148c07047f98ee63af23efc5151bd255ea3edc3370ef64f8a329c6530a21135e3ba84d68f2b04f409f8739066e0be23a9c73724dd1cee0948a808e6b13ccaaa45bb8e760cb44f940c38b76033c39b8015003a030c18d8753251e04bc1aa8795045a088c79288f711ba1cd44c9872981221ca23a9c34d0ea5030e06780150046027c06147cfa806275a061c7530e6e0c541a6879506aa4a3c47b80c3044e25ec4d087b989d21134a3640c3869a0d5439b8315251e033c06193d08f4b4a0c451901a8f2b16ec067835509491e2618386dc8efb0d3447b928e8ea74b5c2ddc12b299a1d4c06785bb15121df4292843b21791df60478091137a3c9453947718632196a3b2c325064228523aec5050edd1d4e3c18775299a171a39ec44d2b4d1cee4f98939151253fc5504735888611345644729a8f602cc9434723827604e43914725818218e421690f48e4740f486e819b21a91c7e4d0899b0e2f10dc3354705860213cc08b46ef888219aa36cc91527311afe0128b108c9704ec1898355069a3e447c7928e8c4b242443f83fc8bf705942cc4033806642c22ccc025162228d494c8ada85a3034c94182d10ff1009625180248b1713d4a44936284e325cc166892c808b1de49f14025896e1b64012858b0b32011419184f50816276c3e484af139101162cc858b06022bcc191927104e2011408485fb0d7e192a2ccc58b064613d4180813d027209c4aaa8045010a17cc0f88317095e18922c5c58b163e1c044ed86ef147e0ac42cc8a608b170ae416182bf0e0a162c0e6833f025208ea2c5c70502761c7c38b8301045e1bbc49a858b24ad1c7e4c286ef12f51c16382871f04421bbc4c2471f82761c5e4da94db13711c1627a87050e022574191923c8e0313d4380470584522684380c32308151be6a31889a8def1c6c13f46d995f61b6425b84af0ded1a762e0869c8def29043128ae708c20fa236cc6d90ddf0c5c32d46d99646277c09486e912d51b4642592bc804b12dc2a585550dee009409d82aa804b009457f8a67165a174630e85d11091009619286d9004a212492386d120ba176452a46d98db22ca457b8a610daa48fa36cc2b914c62954362923e8da32bdc38e8a608d7f04ec09f813926865432325c64b13711ae608495128d6b139c28842918e6206fc31b82908d532124ab0469d868a23e4389469990aa0092330c30d0c0e111c307465b827e04e413c460d8c1a277c4eb8605138518363068b230c122b3a306c60d0c0e2b22325ca630c0e2972312c625165229043488ae68c4b1894514868b147d1896346869515c517ee51d8b1f0d1a2c8a062c0cf003a008c062947913c6275c31a80b5220117a615883488b8f171c55045cfa4b24a0c184802121c9172e09d813f2a05171e9268a888b770054011809f1e4a37da2d2cfb5251d168ea3c821e8b33152c09d8555027e0a94155833b0ded162e05989e88b131e349644581a2a20d222b7c08f12f5085e17582168acf0ac4a794563885a405a2b0c431086e2f0a2afcbf117ea1b1c5d0455dab522d645b0860516c9156602e8bc08aa70c84873454f8646519a2a4c55f0db915061c28424839307249e64531a9e24b541c540dda7e6) (ReplayFast.packedGroup 6 0x162e291812b095e29da21ac523096a10d45364551865a162a29ac35f06b60d742a880b505aa14d22d1d399082a20b22ccc3150c2601d2291c4b50a4653342cc454b86b20d6c2df8433075d148e29185a3025212bc4a545238b460c8c2dc870306b20d6c1ae846d0252148c4af854b0b7e10cc4ba83af0b4a14143ba886d0b624f3a2dcc1290b71152e219854a8b7312dc25a8ab512ca168e21a85a28b6318a443d841e8a970d6c1ae854a8b4b162c49745a38646154605a85508a4725944a5852312d9166609489408b1703042a8456f867a06122acd289057e518a1f4c69107d1155684f926106b60d7431a93148aa30d6c1ae92e30245152e3f6863510b9150e3028518898713d41af835d0e5e130c42984008a6b1eac420452b8c0a3bfa291c35906be1a2c276930f1ed5147e1af835b0212123444887f3206d135e3668329299d132619d8184892f0c4498d445986321a9ca6f442f867a0b7416f82af0ebe087a1edc05d17e50ede8e3909d033e467a1cec39d23d20e7c8ff439d87560e948ed435186a20e4e95f878887230e5c0894363861e183a1a9c321227d0d462728534855b0cdc18a850105590d3e2ac8dc0865f0b9494842eb8ef6031a00ac01511190ab600a852284e300543ff423f802a201210cc015101d085e00a883483eb005410b41df802a10ba0cec0150a3d062e00a8458830f005424b4185802a135a0c0c01506c5005e00a8016827f00541ed413d802a0eda09dc015072504e600a839081db005417540e9802a0ab2072c0150315033600a8186818b00540c240c3802a060204fc01501c901d600a807480c300540304029802a00a2012c7070991007617f85ae802b00542a8854b0a8604ec09c801d045608cc118864d018603340748025004e027c30f85df018a183432b845101da07aa074c0cd018615442a58015003a08ac3268233130218e4811902504e103361aa801c8187005400e8233134203340ef80c2819b005400e8233134208ac50585510a96193404f813f0c82031c59340c3802a007411989a10456282c2a8854b0c9a04ec1a9834f0f2a4a3c5938641047d009600e83150ef900760128543003a15542a5855101d2515c25b8a89002a04ec09e830103ea08a44d085dd018606743ba80cd0b4507d600e8a890a52282a074c01d02ca2a22066c301063a0cf419c8347164e2974428812510fe07d458f4025803a00945828b23108a2a22012c01d004a2a22011d4c5222d0076074832f002a15442a5801d004619344f980cd01824dd431c89bd045e1c8c4c540e9865e0d4400a854b0a8608a4112833d131626f41ce821901d22a0425b87750bba0672074c30b002a04ec09e8139086e13a41a588a3114e4a0c46a81190cca198c0ea862903d603a410f42198b62170410c819c873b26f454c830d0c0e04a454084370c1d0dee31c852a865f15bc197839d06f61c7c2598598873b15bc09c85fb073a1afc191858a873b0cbc1ce8301064650d41a345998a96150c2ee878f033915be1a8832f027604e41bd871f0ade1dcc0cd456f865e152c2a1813b02721c7c2ee881a86f70054197822906020c8c1a3885110fe0dec294c3230b5d12961a3885110fe1cca1cec4e909de2b6a1bdc73314050d4600a837b0e7606441a8437ba9020d46550801502521c5c58c432f82520052174c2e909a61dba138c34d06a24a3a12dd3e90b72482c1d5909884331dcc54841f5896e15442a585430aaa23eca2b41df827604e4762419ba91a46348b2819b20e9067609d8139004d04fe2a581970a8604e409d80270e421772062c13b0272468a061c0e70029027e09d8139234a46140cd90a0804f009c78a9159034645f200ac19d25ce0054061813f0446277c0ce8b230f7225aa00ac19d027e04ec09e81df03ea096c00a893912e60d341118f59124e23fc06d401583ea077c2e3819d03be07d412d8219018604fc2a885430276005409c802306aa088c30f809f0ade468c30380c484b706740fa81df027e04ec09e895d15122c9c1a682231eb21f743e7421984e204fa0fac1df027e07d410c893906aa0d4411387950446096c3b889208433077c0fa819d027e0864138c221044e22ac4de421983be07d40ce850b025e04fc06185510a8604ec00a813900460d541a8879504460e747b88f8f0c3e027c0cc856e83eb04fc09d813915120d4411387951d8a26820efc659033b030c0ce835503be2a044aa805d0f1e12cc2cc41df8a4e067625281df025604fc3ae82190c5204fc061854b0a8604ec09c8025151224e454c843b016a491486b90df137a088425b898b0bba06720efc4a5018604ac01285c7127104fe1978355027e04ac252413f83ea0cbc116833f03be04fc325827109ce0e741bd8a15135205ac533437b86f60a341459346873b0d547d885a486f724dc4f6839d14b90cbe06181df0a521e2c252832f0eca0dec4b58a1116662c8c31b844d09d243121bdc37b0eca0c0c1a3885110fe22c44b9432f83be2a841388a89127227cc19784e70e7914a606181df004a16ea0efc1df0186009409589f30186077c012812b127215442a585430aaa1bfc0598a890aa2152c326932d0c7214a48804271827e07d40618a991422298c116864b02d626920efc12f03ea030c09d813906aa0d441168795094a3b1449089a503be260209fc5cb027d)) (q (ReplayFast.packedGroup 6 0x14dc1ac800b000a0d7c29780ff0d2e11ca0a6c2b5016213a41ad8b01029a2be43b9943d1eee16c47f483b922cd0efe05884e906b20d7c1df85fb0a220b3c45188ad110a214c29a855109be053453e8ad52b3611cc2aa8a5689bf02c427485fb059e144445182d5115a214c44288a111160d7c1ad851f09161af426f8a7714a2077419d93bf1455137e05884e906b20d7c29184df08e6292450f85558cfe53b22a8c0b1056a2a8c2e58b008a6b02c438183bf09d217ec2a885111142222c15a835f06b61ddc580851f09161af429a4551816213a421a835b0b62553c7f44535856a2bac53484df02f629121dfc0b109d20efc29a8a7d0c96169229ac3bf016213a428f85fb05aa0b3c29a913d149114d61df80b109d217ec16a82cf0a2222b4429835b06be2284445848b114e21c4071853503ba1af405882ab096229b42a88447151515461ac835b14da243c1d787091f2d14d616782d5016213a489e8a1e88eb02c42748534877f11d41df4535887214d223ac0b1056a13a42fd93ff05aa0d744f293f10166088c50b43bf81620ad427485fb06ba049c4ba435d89fe0d643bb83eb09023f4215ac0b109d20d7c1ae873126b5095627f80c30e9906360c682aa83bf0954a1c414d95aa28bc075c0b1216203f43f0888708e902c621a80eb15060c040588b1b24862c1a075c127086a255c21a80b116360cc42aa40b1886a053458982b5086a077c56e84ef01d62bbc0a68b1306b20d7c0588b0d0d72296419d84df146e0c6412683bf1106152e239867f241d0efe1af835b11160efc24544df86be0fa2058c4350646077c56e814d16261dcc26f8a5908b228dc85887dd2506493c4258121255202c450244df886a03ac28f8aee83bf10d40a68b1303be2c3458394e715061fe418d89d305b61dcc35282dd219213fca1e8a3721b603ac57786ab14b21b9499e9375140a2c2c09c44c7a526130e157847984aa04e2233c143035d100e27f87510e9a0b7430b861301da07d4233813887d70c543bb875083bf10d40a68b1303be0ad65418777000e19620efc435029a2c4c0ef8b07060210d4a0a884f10e2152c2588aae83bf10d415f82b9146e038c52c41c586024b0a075c435029a2c4c28380eb038a1dcc3bb8b0d1506195c18081df0f3a510450241df886a053458981df0cfe0fac35686af05690fae0ef83eb0cfe10d40a68b13038a1ddc54183010ee62c3432b8b0702722814480884b109e2214438840315ba126c2a58aae88070d641af931887d719fc21a814d16261a7c35082b595ba28dc277847911121f9c85841df83be18a421a814d162607143bb8a8306021dcc586865701d60c8ca0a88491096493c94182b515ba42c451b83e507d6274c7f88ac510ee185c09c86b487d710d402e8957044a1ad21f2c46928b90ad642788d5086a053458981c5160e1dcc58684ff0eaa17cc21a865f0b7e126c55741df8c5210d40a68b13038a1ddc5418b0706b60d7418c831b146e274c28e8849109621ec94190b115ba126c5578433083d07160758507086a1db416d833d140a071421a814d16261d442808ac5086a2c1c2168550838b10d40e28add01d6141c3b6833715060cf4502911314b20534589867f0ace28dc3538b0d0cae510a0e2c43501d6141c3b682db09be0534589835906b613fc3a892c90d5a1a7c0ef85c681d710d437a8a590dc62c3437686f1029a2c4c1ac835d093e2b7427781c5264a03ac0ce82b5146e0c64a9680cd0cb6274c3a78501061617cc562809907d64d7443c42b589de0c1c1218691056a03f43d7847881d74c9421a8add09de296458680eb146e034e12182b501a503ae21a800712ae19145028b070bde17ac3b3814d16261ce41ac835d0632196c3a7911d09962b1417c842d01d6274c18580990c120f9442392f681d709d407581f0838b10d424f8add09de1bd452c86e3161a141c0a68b1301c22a0c32b831f0806131c2808ac50c3a55547f8884b010a274c94190b1146e130c0e286150be1130e18d86f1033a033430c81592739100e21a8507029a2c4c0708a830dc62c3432b849f15ba1bd452c86f10806067418f84350c3a212c94190b1146e04fc30b86190985100e18f8435029a2c4c30e884b250642c451b8319080619fc3aa86150c26130e4e98ff11589100e277835906be51dc425414d886a05342618a8281630cf4191843527c62bbc0848a590dca161c9ef8a37016226720a6c4f50e7e1cbc21a835f06b60d7437f8b0d0fb61dec577883f108220443ee92bb0fd63da481b92a9010a296450288b70dca4cf499f8223099e18a44e9841f22a6109c5628403029a101a38fc639065a4e9a37fc43509ea1cbc1af835d107e23fc093895700ba226451b447986b20d7c07e84788d7f1e3c00346b5a552281232dc75f031511d61ac835f09c611d232cc12712ad155621a8555160d195e21a82b9057e29649148a368c1b0d7c1ae860d26b5192e15c82bf14ae038c517460d859e189a2fdc35f06ba4d6a24ac4951fd1177e45186b48b972bac291c35906be138c1fe85230b4a228c38394768b8f12048ed45a586be0d7428885a511420b3c41f45bb89ce16e63d388988b630d641af835d1fa24d6a2d2c35f06ba194c16a935a8b1713fc138452386be0d6c24592c107f90a760b5829c886b04ac29181291276162c27784350a69) (q (ReplayFast.packedGroup 6 0x7c410581dd1c7e493471c420b83ba12dca4e8e3b041636cc94c84af1c55082e71c929719be416c70f820b0652375c05a843b0b62021427c81c3062e20f412684dd1fba3f543e288d318a65184824806b0be6113c708420b816a10ec2d88085252e337c9c3820b0fd649648ae8eff0f824a2433f85f31c5636ccac784ab18a601ac70841f183e252740ee41f183ba357471c830f03e2337c047889b0c0e4c8a0f8c03b096e38ec6ae81f10a6636ca0f8c1dd1c7238ec18784f51aba0c5c19692a90c72555c21d94d30fde49740de808511aa17cc94581f102a6314a01dc12f067e00ea2a8c021069100ee01d812f03ba1c8c2a881dd044610e40ee84e70a26228c18785a527fa4a0c92c874306be22644e6867f197212846668329077a040408283fb2b3d15460ee85510e473a5c11190428aa30774111843909ce154428988a11146493c923928324b24bc47b495291dfe45744e68d111a2e021c04685ff0bea41bc4169033273219a42c780af01e618be2f886248aa3139c3bd851311424ffc92795710c5e333229bc38b25aa55c229acd130d8e333206ac44927f900ee2a8803b03ba035402e8d891b8e3a64299d2890fd24aa2297c5c105821c5206ac1dd09ce0354aa28d8a81ab077429b81dd062614cc22684e701aa144c451925928ca14ba299c30f089a139c29a80d506be144c4ff8d4b11460ca41de928324b2567c082810125120fea01dc1dd0e4614cc198873309ce00ec21c90c48e673624a938e968e4707743bd8007019210e405a84d921f11c860d592a08aa307742a88e3683cb07840f282f88dff1bfc1c5470baa7254d237fc8a3250654d2371c091011e33e236bc7b128f514ce2998e9c8d6b1134a6a464b9196192a002c00510d10fee00283fa8d4b00144034697800a4442342c0050d091a460028740801b00140064659800a1e8a32bc0050f21192e00288428c4b00144494539800a14e2306c005110117ee00292628be300143cf45ef800a1e5a2e5d4f11a2d171e05a85488b6348dc7b4444f889e101a239c36908e5169668992971d3d159e22684431ced155618495aa8aa3357406a8e388a6714cc752453781aa22ac65145359d3e03546c645339b220354751452f8a5e36320e7c1cf22c908061988731201e02cc0df888f0d7a0802297c8991a6d148e44d926d1f7d147e18d818489bf18e406092a925c2158a24ac42b079e4aa40608641120511f60a9935888eb0c9492093a486bf18943fb4359886e18d4a9241dd88ea2ec4180832306b20d7c18d81dd08fa15bc2d78b7488fb04bc23ac35908ea088c5ba447586b207741af809f17ca1e4c5e68be707ee406a1afcbeb06be2f940958bb106462f9ca45835906460c3c0e6894f0246048405d80bf06b6520a0acc15904f50d7e1ac8beb039a253c1af8bb106462f9ca45923102460144273834b01760d6c451435f86be2dd41118358886b01441dfc0b906b50d7ea3483b886b74a0c92c835e86b30d645d8832306b62d740ee8be72ac2212c94183bf16ea1c5c5f2856f06322e2c85884af17b10efe5ae937517cd0076191801c86b30d6c5ae81dd062a027c3bb8be509d22f9c3968bcd0a024474309861726ea0d2c5ba88a3114a4a0c3d483bf171642c45ec87f906b22fa21dfc777062a1d4433f943d0d422fa409c81f5173e089cac68b4286b72d745f5835b176213d4191840b17cd0d6e5ae835b17d50ee627a936486b72f9c1ad83b19136242443f84f5069507765f681dd03de2dd21afc005061e13d4a94811925ea03cc01a93bc860b0c143e9435d86621cc492792472ade1f4a058c24d1fba02c21adc12b17c90536424924f248e20b40a6875a86b32d7418a8b8b223a089c9bd8b4305821f920eecbed03ba2d74185835917ca2f9c095924317610d665f6819117cd0ad6ace956083bb088c5d8830124862f9a0a6c4150cd503ae16d9496816324447f6800b8d7a05ea004c7dd114223fc7b494fd0a25001605884e90bf61cbc002847512da002405884e90c1900260938a9a800b053424f80b109d2002400282cf0bf5002605884e905aa17ea002c0b109d21444456885322aa0ee40a6835d056a1dcc1df800514ee566c0ee8a51245228aa002c0b1029a13a428888a3110a17ec1ac835f01d611cc33f80050b4a287c7c9827f094e11f2002c0b109d21444451888506be0d64239867f01d6001416182bb143e53b45244005816213a428888a3110a0d7c1ac84730e1610d409780cf114e21c40a6835b000a2a2c2538a6d088e0eba002c0b109d21444451888506be0d64239870b0cfe03ac4568853114e21c40a6848500160024002835b2b36042c9a487b7283a0ec42538a4d29da288a1dfc0b109d2137a15ac0b109d2144445688531146221415a835906be2a8c57580eb08e6291433f8319241e29a430e84a9165d0d7615a8777024e0d721dcc14d090a02c4274835b0bf614442d8849505aa0b3c7f488a3205a4fc48aa83b9250611f408c81171ee600240028fb31dda216c0d280d10fa250721aec47512e905360a680b109d217ec16782d5077e0ad42598b2f06ba137e89e8a92829b02c427485fb059e14444519283022e2214450888b077e1cfc15a853706be14cc1ad814d0a3e122c35e86d711d64bac47084df21622bac5728a510ee616c47f482ab07724b7226fc0b109d2) (ReplayFast.packedGroup 6 0x18a420f838d0e261974a0386cb0c0216ca13ec319067a1cdc35e875f0de21bb414c94c304fa067417382f30e9253aa421c49f1a090f7e24f92291a0a0f7c65d46a38f9e137c65287731a36343c14381578d4632ec126815705863f546084157849a0c8c39a93b11faa1af40ab46a38f9e343c26f8ca5085a0fa415f86a31a0921062e087150cc618b6318862d0d091a8e35186f329e91a8e68784b108aa33b49a6947e83bf4de4372933d099a1314323864503be01843518b0b0e9920f627a840a906b36546bf8d3907bf0afc8589285069104de2a486292452127c1808321068e212c427928311aa203c3828137045e0f7c61a90b118f90f7e2e083de904b35342e88d94850f346c2e88cce84a70a1c12985dc8e9703c48dc43e988c20fa234ec2c3186904de6e580fd1d1904d609a81370fa5186674490b11b8d154e2a98d5f0f9e364a2a9c74b0aa639020abc0991a32338468d8c1106020c8c161869c8053055c01444d185860d0a096c6370259061618c8184885310a42684521aa4618621cbd0b1057a0e5a05bc4f30c1202648a98521016d203e27995188c3340cc4168fed01e602f4363867a87bf197c1ef928a8b6717dc29c4253863618642b987548387070c19c82528b5b17042d6438d8b6616fc1c643fb81e60fea16cc68d057e0b621c4c79116e10e1e1c383890c5d201e5cd808f1991201668093ef17a91e6692887988fff02d45bc47cba2a63362032c0650c9a169c3bc4615a06e33122e6cce72b56338a0fec3170e721dcc3538f77102e18540fe442b885617320e3c1c70fc11836125860c85af0bf40a187cb05ae09b23fed15316a91fce8a98ca28fdb54143628ddc8fd31e3c889447b8f0211ea3e7c60905fe439c16987ce8fc30ce498d4009861e139400447d790fe20923e8c44108862de23e7d1530132557a3e2c43d08862d5a3e1c7fd0c491ace95f85fc82bb1acc0ae47b7888607a23d7c0cd28b91b7e8298da283c302d40f045998a0216620e2c32903891a96225886a8bfb13942fe405780ae1a9233cc4390ac115ae21c867881d31dcc07444978666125a211c07f0845077e36f81de82f315ac0bc41fd8ee607f21b0c52706c111de27184768f3f0c8c93846a58b2e1a92329c4e90602194a3a7c319019a1d422b7c4370856388a1b7d15319d10db61b7836d0c5d12566a985871a7d0df618c86af0e9d0bd62e082f486f716fc1b583b484eb2f445eb863716e101361d5804c80ff4b9c111807e83c303045bf407f893e0784274807f06fa03243ca84a904ea3c9428888a11146493c9239259092a1e7c9d2915d17fe1a2c5f1407f8f2a4b9c19b837b0fb6078403f856f1e4a1eba1fbc3f70a211ebe5a48b4b16821eae187835e8ed3141c88987688f471704386477189ca1dc224ad2a916f111fe31b847e84eb193c33c827486f708b4973427584ea13945e8837b16e10e06a8894e7295109d61be8275070212545e8479f97f24e94600437d96f20c4e8298b7e84eb2fec26f8bd683d32fec2208bd683c34b9c11184a703c101fe889837d034601fc0cd41e18872142c22e879526ee09d20adc6d72ace494a08ec737045a0c4c0f481e1023a4ee43a782f902b6055c8304275816a43e208ec73703d2078413a811c8d1f059c84e427584ea1d3a2f2c0af015a17c22b1d40918891526283868e8057110c2268e8300561a2c739453f8a7e17921dbc4390ac5068e1db854920ea068c8c6427584ea0be23cbc4c5099e10223cac35525cd1e4622684431af11e2eaa890b08efb13a42c140a384b642648f285db0b3e028a3b8c44107011d9e1fb834a8ecb16748db475b8a0204fa3a9c68b26c51d0621b8b8e87a74a0c45183fc815313a436e8091079e54dc16783d301511cf609c82168e77141c3b993788e4312049f646c39c6a42c46de46b59c1e42c46d745518fd6493c42485508cfb485c8e1919b2432442c3eb90988cf310dc2158bd086a70bf41a94655864655da2b7cb47166e137c59f402b889a00aa2b3c44d0886388a2a4c721076d12fe353910481bb037428a42f7a11e0bdc33c91d4873b14549f980de83ef0e740fb40d1a13243e406890bc88d311a433e425384a61d4a1bed10d278e0df2211c2fb0446108a21dc0912ae9108e28584ab03ba00ec792842308b610ea255c35505f510ee0ee80b5019243e21f8c3f108b5108e35a85671d2d0b4615f82d11f750bee0ee94cd03ba38e417d924d1c7d0bee71c82fb025e00ec0ee85050eea3c9466f808f0876534c05a94ab063a233c3e1876f097e108a17dc4ab05f5146e18d8ebc85f704bc01d81dd1c72387c32a80b50a3638fc28287750ade4f3c17d86290a9119566ae8e3909be387a074c81701d1143e272836b0a1e19541f3468381d25612338c6ad002d118e07b86590a721a0c23186c30ce11cce17f92728e4705f4a6d46e18ee6205c0c394c102721b84ac2467b821616de9a4800c8b6318e499b45a585fa11d22b1c4e90dad14d62db86010cc914ce31c856289f338fca828dd689bb3a8c40f8df8854314d468b41f1854219ecabf403b89ba00ec0f881dd1d364ffc68a41f183e21376095803b1c7a12aea6681dc889f0c1c08c41f183e2088c01d8e9b03ba13a4750844d0dae363a0f8c03b1d360774750844d0cd638f201dc03b025607c2105c53f22e507c60ee949d0076)))) (q (q (ReplayFast.packedGroup 6 0x185c23c436198fa0b5c38a867f096221dc63285f30a510b5e258807085531404379865b0b7a07243aa867f01861c542e08c7c831b0cfc09b82a9067614040c68539057e150a154c33b067e04dc28082a9031b1b9487d818c855314e4191830106822124927812106460c041a08849249e048c19f832306020d041b0805110964a0c858869d05ba213c40484c101f203d405d878b06760a9415484b102d2180416b807108cd180602880cf032e054434d875f20e913064259283022e044c2608089012a079c30081030bde1ed406790410d6e08da1b0c33f026e0c8c18083411092493c28086010a86048c090805102061a0c07c878b017608dc02881370a02033c0cb815120ea1a6c32d836120e64b3c24490688f174dd4500469ba0e203c420a906a8d070c8c1a0884b1052205494180cf022e044c0f684c1011202540f3815120810b5e9ba8c22827b0cf43b987ad05ae04f416e86830272072403046838ee61a6c86442d78a8a191c3414273a15636aa0f6c2d703da09ca3a4cdff206e3a6239ace8d1bea17447444723a6ea535a378c8490dc3493c30090370aa51a8e8588e8c8d3b4dd46bf466f9b9630d432cc5c1049607b438a4601a6ea36221c6c38d0d3a372a0c6c33b0ee61b94a6f8863267a063496445bd8c26185c07645b385fe490c6e7457b85fe490c6cc4553a6ea35322a1d3751b2914e69ba8d388a6b16fc294c4330cc9146e19f83d7026d11d6a208d4c8853196c3b6437d8c820f3c214429f9b321e2c748426f857e5102136cde50212397a122c799255104de09b816d1cfa09141128e21004635da122ce21064639e473e883d19f505b609b8e211cf205b473f830108ea35dc457822519f505b609b816d1c4208946bb8219860214a20b6c1371c4233ec17f8323158239e428e88491096213c426924f250623543d48245067a05b40918121017609b46f890371cea215428386bb1cf61db432282b90d7a08642ad849f1ce213bc8588119022e370c04a8713000a0df42e085bf0fea215c2be857b029e4c1c8b4426d83be39ec1148c730b820b0c12587150be619fc3a69341267d05b612281371c4239e467d851d109a1ea442788d51012212c9418849249e0bfc19187731cf609bc6f89037057239d41148c730b82048c090824b093e39c4277811903aa0a7a034c2b9109e2024425882905fe050c12181af00d209b40b686910d0909be3b98e7b0a3a21343d4884f11aa2024424924f064608a463985c10586048c055824b0be609bc6e19341276109be3b98e7b058606b40a18e71035e13fc0b4842f255e1c52125c5c12092105432f4245826e388467d801d1aed052634885390d0a09141374137826e092c0a4441f9bb254aca8f424b844a092a1cbcdb510624892125ce41016e33820a4c1371c82137c6af4137826e107c0a49481064a439c1128d188293033ca408b031b26052464341ad86020e5a0a4c301064a1cc41a387bd1092212c427880f0e0a493c92388090116025c819812327323fb40798051000a18fc31d81f903fe17c400687b3101a0d7433786250496052415e81af035a16f4037441f845204dc117841f0a36154c68c451b860211d220fc553194903a63b980e8853b1b3415d8109223220cc14e4159849a0c6c37980ed019a05620efc77303bd0e364e882bf19110a7e1c6871285330cec9df404f875e013c0a84157887e52620a8c5ef285d04de0a8813702ae0a7c14c80231d510a7e26f8225064613cc2a18d9682af51540ab8d19288e3aa20abc4f3064602dc28c8d1c826f04dc0a8ce4109be02dc6af822519c104de09b8eab016e347c26f82251b3104de0ab813702a21dcc28d81fd1d16372485887dd249e4aa414cc2251b250546112815084fb42c424f8e8a82a33a9c19183011b264aa4927884909a208bc643413782ae04dc3b9815101d30cf437084c5279e1db432280e882a3054425487730a36137c6c48d4d1afe43dc69c81fd83fa0b94a7141518ee6205c18d93790dca4cf4262849125920a7c155413782ae08941918157039a0c0409b827d09be10b45008d951a9a187415c884f109a1cd43cf880911aa1ea404b808b020a040432b87f5053208bc61185c10a6a1c4c0a8838d852a06ba14cc259093e20d213ec4df104a362209bc15704fa127c9148137106909f619d831b09be36546c4827d058608bc611427d89be3654500842d06460c0439a83490f3e025c045884f109a041c081865911aa1ea413e8d39277e527c907427d9b2a280411788411845055e13e81571a32454c3ee924f2552364c14c8ea727ca077ca634299a2a61f7492792a91b260c8c14c94a71bf90a667f882bf058637243918c8682af09f40ab838d27ca0a621c6c0b709be329214cc7cf1a1e137c652833d03be333c0e282b70562304465d943d28a613149e794d90271055e13e830105321f3c0ab89cf090a444c2838323079e137c2168ccf194a187415c833d0d76212442687350f3e1db4314887b0f52025c045810502021af420f85ef10ca0e343894299816e346a0abc7cf1a36343c26f828702ae329213ec27d1a320c8c873427d8ee60c043e789cf1a360c8c26f8ca50d460f7c667861d05722124427884d0e6a1e7c927882f11aa1ea404b808b020a040409185ef0cb202ac432884301a632ec13e887b0a0e121421683cf0f3a) (ReplayFast.packedGroup 6 0x104c2f1916322b64d3c1dd9592828f049c0a341698576453a0a3c06926ea357a034c069028e37f40b48eab2a563a5c0e482b9037d07260348d1902d2051c6fe8eab2a563a5c17f949b1092491c7f686c7037f12a47534147828e0ce403481691d560c9468c82ff037e0934a77949726263a9c42484d1190d06fe034851b1cf2051c0b48eab1a3237240df82bd0452321a0dfc2ff037e3a9c19c8349290a21244258629292e1e8494181c910c60b740c490b100c20bc474541bfa1c64e2c74b884b250609f20b4c14700d2146c73c81691bfa14040eb8349027a3a9c424924f206e3a5c0ce849f1b92034c745416980d2146c73c8147064604f47538d1905fe06346e482bf06822124425884f249e4a0c4048123216202ac7458229190e3ffc16b81af02d206fc12481ad835a100c30986170d3e04e40fa42498ec61d8494941d785620ae46e4943d1d4d051e0348d191b260c84354806928d2364a034c069028e333c124851b19f60c040eb8d1f2a56343c31a9485057212a468d41d7999e04f468d82872b36343c425819d250632ec24f9126828f01a418081472486347a0a3c0690492146c67d8147031a32ea0a3c0690a3633ec124813d1a360c0419182bf068a212c94190b11a0a21249278123017602fc055884d0f52213c404879f139e033c1ef82291a1e304416b81030e2a19fc0eb8169035e051c135865727760e42124c0690432329210bc3192b0e1622101c4330a81063612694e1063206320dfc33d037e0b7421782af0b7a06b20dfc33d05e2119c261879c835b4dac20182550d5a191c0fa40c38492118a034c301248601a40d681bf018612a4191833f026e1404ab08849249e048c42788d506321e3475792c90be608a41258c8c835b0c0492181bf018601a46e781ad04bd06fe061806906460c040df95611092493c9218e9d206e380c19c824d27625434a7081890d4e219a0dfc0c300d20cfc09b8301248606fc2d941ad864606b41148c8c837f080c19c8323067e5584425884f109a4a0c40487a921623a441148c8d057a12cc3c682d7037d080e74e8dcf0d56380a0dfc5011d5e323438a81430cfe06bc3a8816925f1030e03493750af501a6061833f026e06fc034819d8406184c30b873d033a1a841f242038a0254cc9b5875b0d5e191c10b4069860209cc42a848506460cfc9b383411092493c24f812306460cfc9b3834110964a0c03486a31b9501a61918341017602fc42788d5040637146fa8ad9045231f42e0824b0bf201a2101c323068221249278121017602fc42687a9109e23544259283216213bc1368a33022e03ec1148203186909ce28085490dea19143238273049a033409f84690c2e1cf2139c3232ac2212492781230646444cab08849249e1bd442a8485093e08a405f80bb0242044cab0884f11aa2024425882925060a141368dc518fa3a340a180ab067a170412581af0be605a4157842f048253dc43b426da16213bc5199555022e02540f6c0f70cf506fe0618323067e04dc2808301037e07b43b9943d0a724f8c39182db06821fe442593b30d3907b619182730a8607b415c855283db127c34e84ef064655844259283022e03dc07d884d0f52213c46a80bb0f1611d49ba80bf0f3e07b461182038b82092c38985f90c061b2c149846283db033c0cb8151094e03c46b5843320d506fe061873b24520c8cab08849103a152431486f5093e20d40df86930405075e201842f05520bc494993530271030e19f81370a020c0406181d7287a07b4136822928e109cea80812284db0c64191833f026e14041a08849109e213492788d50f521d2409182290cb2310a0f6c3230de255820ebc33f026e075c391813d26cd075e191833f026e0d04424884b249e4a0c13990b10dc204f439a879f04520b5c258826d0bc610cc3a540c3867e04dc18080c329da1ac418c935902820934a61845906760c8c28093bf0cb616f407683d1279a06f4ab0884b102a12ec0eb8085078506369d886af08cd017e12683190676063493c950d001e017a0c6c319028b0ceca8681b326b1030e19f8137031a04f4061822902270cfc1c640c386460c041a0863d06460cfc09b818d06020d04424924f024602ac42687a9109e2354438880910964a0c09e850100a207b411480c31b8e372c5198c35020602ec12585c10be61c5433f874d085e05a40d7814503aa195caae81130f9a13bc07f40c3815608a416e833f026e04f419d80c306c2186464182d70496050c0d785f302d24dac21782af0de60952061c2df04520b7409e833b191242c40a18e8d05ae06bc0b4842f055e087c20186f30c8a030a1b0c0ab05ba0cfc09b833b0a020d842e081430e2a06bc33f8169085e0abc2de874c86c3040c055822900a204f4067899907d202ec63e82d70e2a19fc25884030bc631942178433070a4b3c1d783b3221200f40a841ed86460cfc09b818d06020d04424924f024602ac42687a9109e235409e8501045219bc1918301068221343d4884f11aa20244258829102a4a0c424924f067e04dc0c6813d050a1404114847906c22bb430c8c8305ae07b40a181b1024603e407a804b275a02ec2db4479845204f419d8c892162050c74682f105ae06bc0b484c708cf140432d81c901d90d86114813d06760fa415483610b82050c38a81af0cfe05a443b9293055e)) (q (ReplayFast.packedGroup 6 0xcec6ad846100be098c6ac83f9183a0a64135821d291e05649df42999aba356c230854a84d74a0c1f083d902320b3c4084263a20a08bc33f8c1d0b821c3435e829880bf017c6a1423b88820b5a0abc853055100c6018810b82ca3592018c031019b05946b040318062033424f95170dbe00c40668157093e545c28888ad10a6228c94188a1249e121411d8093254648c40da80512466546430e80f3006a01ec085822f0faa25fc2f7423b82ca060e6ac872d1935055e03f823a819b142c018878d093e0c64280911d0ea2184c06681571ac2366c6c08d9f11f6138ca0483671142353c16187a1030630920abc16509d2024e8298d668063127c1359517245214444568853006235846cd861d1a9d00c624f922904d600c4a8b8511115a214c0498d631aa20c8c28e865319520adc1314093893e48a413580312a2e1444456885306e2127c13595172452350c19493f11ab2110424f8d5b0a22229c46a8871012616fc1b58663083a0eba049c4a71aad00c6a8b8511115a214c03f82a906524fc48aa8051020200c46b09561194d00c64568853068a22b4429861d114e23543e388a310e620544f88d5b16da326c6ac8567012602b4304815703b6037c82480310d2d09ae91483431ac2366c1358d4e868748a41b0834284d70c8c1354361886e0d843358d6286c310dc28a88ad10a60dc46a1832906c10dc60da8371045e187460d43718c3a0aa21b0c4370a2a228492781230176048445287a9114e2354451849f1ab6350c274810106c2326c882822f0cfe563460e436193e20144941830b2aba045c04a85f1094e355c061c5bf0a6a198c2fc86030c62030c3124343a45201fc1a143459ac614746544343886e145445088ad249e214c154957116da14745a743278872494a136c26d11450c6e19983d485bf359427387a71ac2036c64d42a98552350a16bc109077905b60b68b7e855f106c9f042a98a3a3262150c50108f50a7e9ff8b72852f113428a88a324b222ac60987c118190a4e3f684f8850f1b345d44255a7fe0952142c6c50daa2e9213ed25925060c3c7b48745010a17cc24e427388864ff2136c31128c909ae15c865284c708bc61342558e060a843668cd684a712c43904205870a0eba0ebc6c51f3d072633f8472837f3a547dd8d28834f500c69341a18daa1c74249927c831f15f437b417186420c04252416da7fe32b209bc1eb26f6104203ec12700fa05c41128d5f003e391409b85f3031d04de0b8822f01e204dc9d4823500fa08946af8db5003e391472092a90fd64a0c92c816d10720ddc0eb418fa55214b43f5417180fa36d46708e41003e39140b8822918aa46847218143026e03c40df81eb08663e020b8c07d03910276121816b206e042414b407d80fa3724519801f1b9a033c04e81cd044a34e405ec323222e2124425924f024610d4090409d80fa007c6e68dc90e0232ea03ec07d017a007c15e8c8b003e08a46cb822f013902f600f807d05fa0c8c1a18849249e02f411292a91b2d044e06085b0817b01f400f80bd1b2e0bf419183431a3a08a4645814310964a0c8588e8f003e3aa409b81bf01e207ac2199014817b007c04ec01d1a3901f603e822905fa0c8c1a3884b00420c8c12981a680fb0c8c089807d05fa068203ec137044a0bf41a3884b24b24a0c424881d039a1cbc1eb80cf03ce027477f915d1ed254a42fa85ff0d1200d407a82630fa601f404d87bf0cae17ec40581710c6602f4102411385fa007c191834704aa212c089925904d6148c0c7426ba5123a9a12ac2fd068e212c92c9141064e0684129c0cf05fa1cbc1a3884b03ce212492786f9049704840918207817601441ad41a785fa02720d0d3a3068d06660d081a7033246720d0d17b0342455a09bc127026d07266708d5f26ea39020c7cd1d19c2156468d409da882364a034c4cb09a610a4174401f80d2027400f824a82db38b48588db4813b049c04e875700d20dcc0b6409d813a072412a409d813a0724034873f25963c94125409d8496072412a8069220a19fc1128f250eee390c6af8e41013a37641178c5502d618e40608205040e208204ec0691e4a1ddc72082251abe140431c8e43220a1cdc0c7833b013a038c11786a10d5e31542e0825306e206f41c142538676134c1298299112e400a04ec0691e4a1ddc04e425f837a555a04ec0690636186c1128d5f1c8208bc04e95932aae08d4a094255824e391a125c12702d9085e00293ba840f1ea4ac641c9840e01a418d81c9097e186c79291390ee6373c112829e840f081c1808069044a0c8c2d78d94831f1524914849f031d081e0e48069044a441433f82071b2608bc10b8c22840f01a4180822f25520304a2087ef249e0b0c4118849040e321a10bc1b5058616b2103c639040d072619f816c831f501420b864c81cf13bc275406980d2039c0938e40828f0934a8585dd214e16743bc40e780d2039c0938ce081cf039c0348147024e04dc0e4812700d208a462a81371c8617040c785011c8e085c2f982498c6a1b620c7c18d033a376471b82bb0d9a1ae40c794ad1c59072609e8e4729de107a073c0e7028e049c03481c9026d075e70980f1086607aa0e4c13d072e391a073c147024e01a46da822918aa050c0348e4318aa17046da89d1026e039c0dfc56926f6564a073c0f101ce433c0f5915f082a) (q (ReplayFast.packedGroup 6 0x6e695484310f610656272842a825b181c186812c8307113436b415b89d20cb48aa93f10a22014405c88a324b2056a0bdc7010179056e44d835a82b3019408ac4e907ed03ee0ab955913760dec0808150812f025c07d811482af1f2c706414da55210dc9724065804e05946978127004e2da469d844d02ae34cc01381651a5e01940a6822d183202441ce806b097234c20abc02716d234ec226815902ca34bc0a6806509d2144c45181e31a7e1cbc0ad881108c2055a0adc02716d234ec226814d02ca34bc27485131146496403281e31a7e457433f92831ed202141b185f302b2228492790371a5a0f340ad85311a81056e3bd88b70dca1314900872b08120f14041415980ca009c2548d36829b009c0a68d2f192e4ffc0938b6882af12cc69a414d804e325c0a2c4e9019b0bfc313406580ca009c0b281271a5d02bea049033105a014402f4065804e34f45b493ff192e108c0328d2f09d20e2c45088a3114e491c941925910e22354abd8d41015e34ec69f844d2572416c7b487c11dfe19fc69980851a6a17cc26a84b106d234c4058c5bf040902be0138b690eee1e4c1168d3b0f22306482485c10be6198c9dc8629098a0382032c0270cea2da2013c00b004e051409380cd015e01941888423029a02c4a958158829b0cc4273872f02ad033605780651b3e049c273842316fe113428988a104da493c81b8d54815f019427480af024e108c066816d032a0cc4a958f850d7a05ec6a994e71a910336211846106621cc40a693f0815f13a46d282a1095235f40938d9129de1edc5bf8d550212056a032c065024e139c0578183169d02be0328127015d02663e8838880cb049c2748065195636945be820927dd0196093803929ce0a8425494ef0be612e404c833100ca03340b64065819a2d3c5b8806516dd03362748d6924a6052c4519283280603340848c98832b1e4422682a11b39060e2988cac828b009c0058127028a07341168587030606544958b7901262daa0cac587084606e40ca81588373108c2c381951a9e306c22688fb2572228c453928310e254a423886a5097235120cac4e7065204241934183804e002c0938145084607f46ce849516fa1134194810909d2494a0a2c027028a002a0b6cb7d29ce2dca0a2c7db028905662598d4882170adc0e240938652139c288915527e2228c082928306b601ec7b440278016009c04988451ace042c19884e70e5e12a46ae815791f6118486393f11142106c41f406d89ce01b428888a111460d7494181d11ed1024e4228092821712cc6ad40938952357447d88a1249e40dc2c38d42804f002c013809302150536863811d88364d6a049c1fd097e13a404984a9023a53bc1ac8d4f2a56362a08ecd9f0dde35f2049c4bf1ac2356480d88a1249e024c22c84a928e5009e0058027021502666568d871afa35c4032c099087a143a013c02700ca0474254814c823b13a419194ef023905361918d911946053428e4065864613a416384590952019408ec8fb22aa22b4084815680cb362c65187cf1ae9009e2748d6103060b1c049400b804e002c0328127062202bc654842309ce144445088a3249e3f7481b824d1aa1019601381270016009c032811d0846139c28888a1249e40dc4538871114649649418311061e3f7408c8eff22ba08b412680850be619fc60d8d4f16d6416c6a384b109aa35141b486a4823b108c27385111142493c81b88a3062249643e08fdd049a3522032c00b004e0c4403284e70a222284451924f1fba093424f81ec815f0c4418684e70e5e14449ff88a3250649647ee81190e8a090412681d116d60ca4406406580ca1eac6504065861a0d7c14f40278016009c4228d62804f002c273802714123584191830307720d7c9279231024600c494185de806301441fd8116804f002c97380cf09ce14444519259004e0bb418b873f0a161e3c3e0915d1ab619fc117920f096230742f18d430b820aec8e3402789ce1444451925901b64a0c39f82df135e0c0c95183570232014403d835a801700c4093800b1b3a0c445be844d0a2a228492793ff1956108c81b8d5308fa2df46ce8da1062230a40a385c1019206e45be80c9016a0654878400b815e009c09380651b1a368ca9584e906623e7c0058d5080cb009c05784e90a22228445188a7249e491c941888511aa019421190372af605646cf8d5516fe1184226824d07f230ac82485f3023a0b2c16a81190dba20fc0428d7d079a128428081c9081104760f0812280cb13a428888a1249e05b418d81ec804f02bc09384e90a222284927814506221ddc19b8069045a108c08e952d2a6240dc013824d291e01940fa4027aa12009c60d414589d21444450924f024e08e40f68311028907b6a5893ff194640dc64c40af89d202bc0f686df1b3507b624f812709d2144445192831142493c242807f02da0cc4a048f9f105a40cc35e805102f635244f5805f193102be24f84e90a22229c46a88a32506141cab582ad01c2049c314807f0472065c0f68ca7169e327c4d78ca119321134048953706524e5c331839d01ee03ec05780ad0d2e16fc65441eda7fe454c5b841599aaa038c6c340cd8fe635d202fc30b2aba022408b803503d900c6018810b019a059497383191ac6357427488fb1142228c452924f248e22143d490372af6350c6b3824d01c6) (ReplayFast.packedGroup 6 0x2d844928b55012612845a9405580da01ac5b2812719ce548402a41d1a06e12a471f411b8e62079a066c11b08321232036c06d09d2144445688531142493c03580cd17f214745dc9053180207440cd40c38be2229c46a80c283a307f43bd822703ba40dc0f6824d0aae4b348ba933c819b14444568853024e033428e8e32819b049c0e880cd03f6049c19e850b0f1e393c7258437041238f435c8ddf2626550c62d85c1048f03c49054209886e049c28888a325062a5ca9d80f72aba022404a88a711aa48a46ef8329077a4fc402885f1094e030c70c41d1824e0c2c0e8862703f7394c8298e4a83a3144445688530952147409385111142493c71e90370b0e377a036c4e900d614444519259061a036c313806d17ba049c717406d861a1444451928324b21d14313953b2aba0744ab2867f01b6228492782590fee03dc0fd81271c92082472683311f3e431c03682de8413049c2548e39206e161c6ed41fb8e5e2ed418884a11fba182c5d14167806240ca08ec127033501ae9ff84e90a22228c45080cf0cea01ac0b3803b023a09340fd8339292e33a20fdc24d06220cd4a3294971a55047628888a1249e40dc66b87310239059e06784a902cd01ae33a93ff09d21444450924f019e059c0fd803b206e01ac06ec587198901ae28888a1249e033c33a81fb007640dc1138439016a03742c38c05097201ac6634205ab16155a0fec50b0fb604ba0fdc7db245203820e9c5311a49071e0be950c82cf059c0cdc2270055059e2748511114622b492c8853038e14740b3819a838f13a428888a324b219d40b1819a838b2e8c5cd819d20a62ea20dfc90910fe17f20cdd3ff19cd059e9ff816399ba1f0467240e18a6e3312053cdd51bc2138c149954080eb0ca408484d7097a4552024c439016a4e5a020c737049a051c1aa88f7063500f601e868f20e900f601e829b22c900f60d2816722f900ae015850b007a4da444e403d8a1604bc01581c7007a012402085e3289a0f241e084a7214e4c341aa829901b20a041ae81fd0872138c1fe833103ba228445181d7248e4a0c0df40418a1604bc01e807506aa010203ac4a7038e00ac285812f007a012418c87370a120d5447b81a3040a0844962821500ea116c2b5828080eb093c128846b06321cdc280911d05de0fcc1f883ca80e755ec5fd4049866a0c643bb81632a86068a01ec1c7007a0bcc1fe88a11146491c941804906864ffc60b85d9180901261b38c12807b142c097833500560c640e3877702c6550c154803d094e067422f837904b6091c61d403d8056142c097807309760bcc01e804880e71ddc19a80c70eda191c32284c50e9d00f61cc802b0eee0aa419a9543063201a40e381630d7a4e842a6820f01c213141f58075277219fc2c285a901de074c1eb803c809307749ff8c0e807b1454450888b03e6118423b8359091600f405380d90092066c42b88610ca21eec0bb807320c9066e1c7862322f9029e78980a711de437c20e91a4814f428420e903e8057071c28581fb0f0e00ac24f803b0962127c33c82548057142c0fd8787038e082401584a70bc6010622e8679241642640d591c28057071c0fd820909d2142c3c3803b0df612ec28888a11146493c9419259014e51342ee83c9078e429c2a293d90532066c30f867d008210140158239038a40dc403402b89d200ac221915d1009029e37d803b0412142c3c381a3258a0b1c27485111146496494188a1248e493c37d803b0a161e1c0df84f70b8219fc16b9565206e029a104c4e9059e1444451925904120a5c9ff8c1484132cd444d8b4a83f74b9c19a850b11ca071c3ca954302c6068c0fd82a90412083624f803a82c70854106816305d24f6a0fdc4e90a222284451924f24b207ea104c36f04120f8c5a48297191d07ee81b8c49188a226c60241c78a1609340e3831926b207ec891827085e72d049ff8c0c84e3093418c873729da1a84a618339025e4ec499781470b560bcc26584d307ea09c41aa886727a23bac7e7900b11ee129c59e41c78a16093419c88e527624cbc907935929864a5433985ab0006127c179812f10ce134c09c83552249043e08781c6834f069c5fe436f982a4ffc5a54367a8062d2218dc211034506a60b39075035245920dfc1bf0e3a0c6a12ac6fb0a1612c422e825524324b14131436186de38a21aec43909d22f7c5ce940917c50d6627188fb08c2318a1abc7fd17590d166038c050c3a304a1a1cb4d0bb22cea12ac6fb2432466c8e1828d04a90c9e048880683db2e9c0f693fd19a9095618d86c504aa2ea218dccd327fe2e9208ec5111142493c19890c71f3e20b4819848702390b7e2c7925922ba19a492c872f061e3bfc8ae81e70fa615942f3860c814f382c0538ba6843711342238bc6802f093419c8319272a1f840c4821b05e6005c26687ae841f0cf409c820f27b50b5e6928cd128123482167cc930ac6323a0b1c215106d04fe5a485bf168d012602481630a7604fa165c7731eed04ee9ca813a858f48848ff848922990aa621b8439168d0a7eaae8f691a150a660d1939b033509b618584e9022d098e8a5848923f508e694184e91ed255745b24209990231fc1d88c0c840b084c0d141bf837e2ffa0fec43717f64ffc69241ed9c0e11345d341e38eee22720e4c3cd23d507161eb855d250649648a98eff16c9))))) (q (q (q (ReplayFast.packedGroup 6 0x18404b802b024e0ad447d88a1115a493c429834500824c2c1a4403989d2144400b802b024e025c030806d049a038c19c803909d2142c3c788a11146525c92c805f2a860334ab280db0cfe227c13e8e22819b142c3c78e4f1c96316c2e08437048d00e6274850b0f1e301c01c8ce72a860c3c28885cd1146336c7ee827d04ee00f2036c0610056049c04984e900da00ac093801700c2024c04b8511114e235445192831142493c15185f308da09641858119022e025404480cd065230e46ed8ddd209212c42238dd0819b048c090805101e603fc3e68657148e042453d40c389ce0c8c35480a709c102be424884b2506029a056c121014f493c3978123026a00c204bc229005501b628888a1114601b49279259012e036c6ed90371c71025e71e81091bbd024e6728cc500ea337a036c8a11146493c92c923102420ca46ed8ddf11363312015c017096600aa030c49f002d00ae47d850b0c8600ac989806080bf047402f406180da228492788a300c2005c04990370419024e92c928303da500c44d8ba280db00ac98984e90056089c0364061802e142c03094e7025d018600b850b012e190c049802b002e1ac413f945f1fb20b941288155093e227425580e3054622849279037014e184c030817f1eb202b40f1904e815b38243dc8ba8814f005c44e88a32506024c015850b014e078c9ff8356814f089c3c640938056005c04988a1012f052c25886788127005c24f80e3249e089c049406d81c22d52035cce3198a336c11d8cde80bf393406d8e5280ab139c2718d0a807333946748cdf0662075a00bc4e90a2222b4429871100aa005ca7780c309d2144445188731142493c02f806b00da331466b8cd1136e332c666812700720a841988f9f218e40cc416810316a60c9c2f98cc90d9e1b4c3158107089a02b41b683e680db493c81b8d1719be0ffc0938781054202940ee86e3216501ae254801789d2005c19181108083187481b8d12802f015402f84e90a22228400b806b00820474aad40418632093419c81c7292e305c0208ce880d70474672401789d2144445287a91146017c02a83190e6e0cf408e8ce319ba33940358cdf0d721184662824d031a483c9898cdb298619fc60383590b8209ac386821d0d7a005c153406b80aa067402f8cdb09d21444451928319ba025c02f9229198a0ca48aa85111142493c091805119c601540ce8cdb08823374453887111464a0c28580e10176129c66c80fb06f211541b582bb2359017e0a2806b00aa017c03680a71c5e049c1508bdd04e639ca053c4e90e5a1ee4053812720a638d2053cbaf05422f2a036c4e927fe01b40938e3500e7414c717406d97c600ac5ef940926262e7202fc06b00aa017c27493ff0a222284451924f2506454ca77806d00e6049c6ed9037095238e2039cbb505422f42036c06d024e414c28888a1249e07446f0406d80da0a848298bba80db414c5eb405f80d64ffc036805f17ee049c724405f89d201cc0938e4d066250240eb805e80e713a428888a325062284923924f27fe2fec4ad8073015d01b627493ff00d601b4053812720a63942053d05317fd01b6274851111464a0c45388d5114201ac02a83190a160334093878d00da0374053824d0672525c1b0911d262617cc62e84372091037627485111142493c9ff8329206e0372036c12709d2144445287a9090a01b402f831d066237840e393b1241e317435e867f0f45017e274851111464a0c18593f122aa014402f811b153d01b627485111142491c19485d922aa2a7c21b806d094e386a066c4e90a22228492393ff005603340ee86b92af64c4c5d440cd89d21444451928322a64ffc06693130389033627485111142491c9ff83290bb245544b8843700da129c5e4406b828a0154061806b27fe0332061c33d0185033606681271c6213a428888a32506454c70e819d031a38ac03a8dd4819b066c5d7406ba7fe0cf402a806b01871dcc353943d0596514c262876f027215f413f406b89d2144445192831142493c02a806b024e030c06694751c76063481b8ddc819b13a445192832a7603dcaae8089012a02148a988a50f52229c46a88a11116049c19e831903f6058c19481e705aa0964093832903fa11849ad83cd031a14045238437019a047c08381570be217bc1cc845110761ed4203806f0be64124162906a83fb387c0c68dd683f7388c71c818d0d72376a0b1c8a1249e048409184e911464a0ca9d955d011202548a988a50f52229c46a8127067a0c6406e86b903ce10dc0b1815683cf374c90793bf262619fc35e87a3189d058e1cc8051024e06342288a47000a08a43d98c3900de170476b82af0cc5055e28584ba81bb228492781210246014427488a3250654ecaae8089012a454c70f8a7b00be001421b87b300da384403784510452314c15d906a818713a4451928322a62284927806b024e48a40ce8e251c46374c5388329024210dc03684a702ad01b645192832aba0254a9d80f701120414061406b87a60cf48a9806b0ee61a9ca1e813d0596514c13f84c5175a15f4072406b8056089c1ab8bb7033a06340ee86b9172d01560b2805500da13a4035812719d2414c671406b80d601b402a8b6703222d82049c61519bd01560b28055061e01b403584e90a22228c92c87430cfe079c093816319c626ec04980dc83cf) (ReplayFast.packedGroup 6 0x65c11380650022117c34080a52296426485e910b065a1b5c9f8804b005a01ec079893302a1004607880d7001a1e0418a8501002a1d4438d8261001a1e0418a85010ea21c6c07880d7002a174c2a28547069a089c381802f002e00440dd85a705d619e407f40118ad206cc9f380110026072c12b82f920163bac7e7804d1f1d03fe032850d11421b5c1858b8f172a0a445c040d7801a1e0418a80170a1620ac07f845f0d0202940f59099238642f40d280d681ff14043a88727007a2ce43dc8c3681e3049c00640dba556144205cc01707fa32da056d24f109217a204ac0652162356a039c443015901be3d28788801b142c006812e80cf35940dc8e18801b0594006806700de35840ca8e2280df019c006816500de336c26f8c9a80df1cb49ba8d5880d706e470a406787ae00340b280cf09d21444450924f00d6019c9548d6080d713a428888a32506005c4dd8cb11936113c409832d006a4fc48aa80b9042d019e039800d02ca033c25884e901fe12cc27485111142493c1eb846d00ce127c0884067829a019c274851111464a0c13680f5086e55740448035114e21c44f88d570b7e02fc078811a80cf05346b1400d89d2059428888a32506019c0068ce322a6388a006c067001a13a428888a325060594039801700de336c658855519ce01aca3a849f19be13a428888a32506005c658844f0116204c22089bb114a1ea445388d5017e1a440498229180d024e2e082c10e261c54364862d0d0a17dc32e406b90aa077c035406f88da1cb46d8849f1c3e1cb427485111142493c451925901b6389c0498e25250609b407a8a712aba022404a88a71012033c2b780bf0bde1ed408e8399045201bc62781430b820b040d8411d89d202fc3968e250a22228c941826d01ea29c4aae8089012a229c4388e0d023616fc078c38501e1024e42a81df1c3e40dc6e9406789d21444451928302ca01cc00b80671b6e338c227808909d214444519283102612c470a8431150e0f5c45287a9114e21c4259849f1c9238e41c280bf0d2221841148c570582171438a8179075d019e00684e90a2222943d488a710e2228c92c928302ca01cc00b80671962113c042809319ce4a242598ce4812712c466c8437002e32c427e833d0966127c672809319be16fc1c283af04520da460382c1271e1c5435e867f09aa4d4c241861702724df2033c00d09d21444451925902ca01cc00b80db00ce047424f8e3c823b13a428888a3250609b492c80db002e019c6dd80f5152e55742588e19086e022404a83d7114e21c423680cf070a02fc2598e4f023616fc078c19702a20eca033c4e90a22228c941826d2aba0214258843701120c2c45388d510e2202441488a1249e12cc24f80f1023a384453d8e3b0b7e08a4629814320920b040d886630c0617e403386310291047625984b107ae11b40678229023713a428888a3250609b407a955d0112025445287a9114e23544388809023a02fc08d8a6b189a17bc0a185c105821ed403781b082370e142df83af0766047c0a182c1023604cc0d7411f9312054208ece17151e31641c285c30cca0ebc1d9860300ce0dd43488860817f02fc083811e81e3127c25984b109fa36bc6d98db9088e0e1481b85bf1b4e0ebc1b48229185a412433185f30c524dac20484d5099e19c2006c4e90a22228c941816500e611b400680f120a60d82078c07308da0594078800d89d2144445192831142493c00b8db7150e338c726844f102603e407a8331218e3e7c819882d01120144006841b2822121c336846481e313a4078905319d103c600b84e901e20f5c28888a3250611b4136955d006a12cc82984b1023a127c71f411d886e144445287a9114e235443888091c362a7c72885bf070a0ebc08d822918b9046e0a190490582198c95681af0bf21c4c2c983750d821f0a089c6b322a504469548d5c820736dc07fc76700c903c68298dbc81c70cb41a587d7022503862a892a880e7005c03984e902ca1444451928301c233748588cb081c3454c1368e1d01fa36c2039c16509d201cc28888a11146493c94180e12162038c9548d5a81c70594274801700e61444451928301c242c492c8cdd1c5e036c719844f010a04f421b80f108a208a407140f19c620cf42748511114a1ea445388d511464a0c28586b5097616fc28380f104523142078c2c10cc6532438940e18a22228492780e10a22228c94180171962557404292591b6e036c6dd88a711aa04f46dc843701e208a4616813703aa412207dd401216101ce00b807302ca13a428888a111464a0c3619247249e168a075c2fd0c4d038e66e8c51028604da070d2a900c901ce00b851511464a0c07080e309d21b0c858807281c7038428a88ad10a60bf4a5c40e1802e19ac2748dbd20a636da06ec1b518cd03365b384431a05030e274801716ce340c66180ad8726144a053cbd717f61cb45b340978c8218d45bc406d97262e3c44d8b5080c32e445c790491671017e08481a0808312e45df402b81d6519200bc259002e04540134017802e12cc015403991fe2424927923b015900ae00b8259012e00e401580e3008211b427487170a220c0445188ad2506214c06183491d660b0c648404189d20964236851109d20c0445088a3115a493c9418853246201041a48d2705863052020c323014e0ee2015c0390646)) (q (ReplayFast.packedGroup 6 0xb4200ac43f06f500462768752801b005c01784e9001a03c401d804900221bfc5a881bf251212e45b14011805e004402080f1007613a40068049002e005428988a325064964a9a915d16a21a342598b628093005c5b28073198100ee0178041001a004427484b3002e340465a85b919fd00563e28b59089233aa006c0110962010428580f108ae003400880a5062a13fc00a87772592162c26983eb0d5a0cdc11f94e70e6e00bc27486790c4203bc28890bd0bd617b49a688a10902442c84c92150ed60be48fd887b2386028c01a81f1083a16446758cef233614cc4774015805e0104078803b066213a4024801480830044258804b008200440178017196633cc2dd84b319e1012e006804101e213a400884fd005e012c026823f0eee077468887670092328c19481ad1999013627480150872013428988a1249e126c2e5404d8a6233d2025c00d00220104274802f0a222284927903700961ddc026947b0962331c0d68c9c809b01040788011005e12c45ab404b805e004400684e9008203c4a7385111142491c026957b096233d2020c0f100220104025820c809b2d8c2988d28809703c4274802f00c2012c0e98b60809713a4829802f0022010424f8d168083010407884e9002213f4017804d0096348c00b84311a420dfc65e404b91f6229c43888a324b24a0c450887b0732005c285844708ba013c187860f1ed217cc042840508220da441c804a809f0e64285845d088e13a40d38b65009e3302026c8fb1142491c02080f1002213f4017806100aa0132030c011001a0c5417880f108620e64285845d008213f41f587770902028a02ac4310732142c22e88fb114e21c44519283114221ec274801720a62d9c6618d29009f113c05a83850b7e0214a3e81c9075d0136690957b1a49012e0588cbe805f00442588011001a03c4017804127fe2f142748bc30e5a2ef48298bc9009e0134025404f89fa08fc3bb81dd0ece01d45b781ad173101362b095a080974ffc5e3402f81e2005c02580410cc21cfc06a84e9005e16e45fb404b81aa0c2c27480f1002e142c020804b17f225a45c98bfd0e5a086c2df8bd50a26036c45188a701f203d411c887111aa0214044804d032e013a026c0d501e201040258bfd002e2e4c5fc80110bc62d2c02693c48097035418584e901e20044006801709fe012c02a858b07d61ddc04185610d5a01840f591c304ca036a02ac017001a004407880550096035418584e90102036c28880f91142228c927924725065574044806d12b62fec290822716f101b627480f10102144445192832aba022404288a711aa21c400b800d00220154025830b01b603d407c819701aa142c22385bf0322029c4b8804f809e0da495893ec809f013c1da404b89fe0c5406a8b8f0e5a111c5c3804b05e2162c1f587770902020c0514055802213fc006831501aa03c400b85e3264201b41aa80550b16020c2b081eb2416050c09f40558bc603c406a8055010303545fb819117fd015602a8b4703222d32036c5e316722e3c5c885c5088e012c2c587770106482a030c569014501560a185c50f350136285856926f6057c99d816107de003c29d84d5093e0e54340845f05ed01062598010802723fc77f40118022004c0788b5b002e32dc2858d07089a010402a8d0b0a260c24ad5860f114633dc2f98cb71a16496444c8d0925060a7c41c808509b21042020c0110026341c0068013002203c45ad844d002e32dc27483070306144c65088a11146229c452928311aa1ea408b86dd023203d407c8cf7010e14040208d09009a34341f582270cfe14bc606404da48e493c00680130022328419a80f116b6271c3988331105a4e642ec85e50c56332c0e08304808314043c09589044e17cc9bd8c0d0352199201dc0cd0185004e27180fb002203c400984e3002e32fc65e8b51017211340c188a11146229c1f18065250621cc46a8cc10076414c661403b801a0c5422680170eee089c60180a92092554c65a40138022004c01984e3001a005c4d98cc1197a0c3c308812716a21134289860f1142228c2ff85f510f64a0c92c8f69022e4574046808701ee1a1c2988cc30fb61dec01d9037070e02d465780810849004e27180110066004a00acb6720a62d82009c00d0f020c5400b8cbd024e2d4422681830a26019445382270f8e23544158c03002644742f986650b8612e4659401396a232d40528091215e037c0d290b280234ffc00b800d01e2004400984e917ba1cb45e5905317c600545ef8b89062a14043bb823f07d644740ee94050af216349ba8599173a2dcc0638215030100b61ff88fe80270044078801327fe2f7400ac3b117c1004e9ff801101e213a45ee80410e5a2f2c0c88be3027a06e45b94011a7fe004c00b801101e20052009d3ff01e20044019800d062a138c00b8b8f07fa012c01688a70eee235488e85f30e820184071822700c9004625c93ff002600440788017002b0c2c00a8b9106be2e4a009c0f1002e01349ff84e3170a0c2c009404d89c6013422493fa809b003400884e301e2005c0ab804d047e1404340850d11464a0c858802c809b138c28888a3250642c4025cb9503222e3a017cb93171e19845c2402d82262e1a00ac4e3002703f406d4011806603c4008801711f6228c92c93ff00d90046271800d0f0203c400b850b01ae) (q (ReplayFast.packedGroup 6 0x4de0048e00826b002472d413380122f6a08fc0091c5904760048e8c823700247474115801238da089c0091d2d04460048e9a821f0024709410d80123902083c0091c85040e0048b8c81ff00246e440fd80122d7a07dc0091a3903e60048ce081ef002468c40f580123412078c0091a3503be0048c2281d7002460840e580123152071c009191503860048c7c81bf002464340db80122d1206bc00917e103560048bf2819b00246c940c78012357a061c0091b2902fe0048e788177002474540b9801237f2058c0091d4d02be0048e648153002472340a780123aaa052c0091d61028e0048bf4813b00246cc40998012399a04ac0091559024e0048e5481230024731408d80122f02045c0091b8102260048d6a810f00246764083801204a46e44081801204a4722407f867a4062036c00906061cbc1a48849026a02f40368d8880fb0c8c38084011092212c927824a80df081c090406d86061e7c1a481071092212c1ad924f0176048a035c0092532396a034d4c90cbd019e3e48065864613d41808349015e1e7a031c12900c3002403e405d8012384c6e082bf1cc5012e064804a809f00245bb82cd17e9012e327845b00122ddc5e7872517dd010600486be807700241ed403380120172017c00900ba2fc435c8ba0804f0a1403340218012236a006c2fd0a9d002e39b80410051002600592e70012088c0064009801600ec0048027005e00840198069009636040278d9d09ce14c2027c4e90662075c6cd93c90019012e27185308067009c9268021805e00840138d9f0066361c0258da5004201946cf844d0b9212cc6d1404b89d200240178021004e367c0198d87089a0194285851311464a0c006861b00964412019c065089a1df2017c4e92a8a009e0138b7909d20084189402783de00840a68bfa801300241db8027005e49346bc402f86a20192013c065004235f40378d9e801300cc004806516f215545b840098066018c273802703ba0084017800917a209d44a293a5268a24442bf8107077d002601381dd00660cb402780632a561cbc3b88b8f17460c2419980610011018e0108bd7172a15545fd404f89ce0bb40274033804200cc5bf8b7916e21394829403380c601ac036807f009e0e04a73808108fe2e3c0198bdc8103539c0108b9500662f8a03fc02100fe2f5c5c385a517a101fe272807f0ee203ac5c7407f80422e540f4835280db00845ff8bf70ee22f4a031c02703ba00840318b7f01321f7a035c02118022fe43b88bd480c713a4196802703ba00840eb81e127e1013e0108bbb176a2eb43b88b6c80530c5c087824d26b24b34014404b889e0214129402180160084973402780fe0032010c00d0446002c0108777009e0194013814d0095013e0058069004e0084031877729ce1f6c274873f001a08b4036856b0096013c03540638016018a034c4230019018e013806309d200843bb850b0ad6116c289800d114608b494186772162482c3b380c921f201a405a8b7a80d316fc2e08c1f09623082031c0210eee012e28580c90ad6116c87c80b50ffe06545e8402780421ddc792804a80430034040811501060194281802709ce1bfc044877b045a01a4226851306c6228c45385f50bfe4a0c92c80210b9e20247b4952922ba20e411a808d010e03d434491b109660dd461089fb10ae17ec32b85b500c606c2034c089096601a2044c00b09ce1bfc03285030b760c242858d7b1b36360c22685130c1e228c45385f3250621c47b484b1010a35bc9f683690d4a08b4613408380ca140c2dd800b16f612cc5b94081810201946ce800b16fa113427485831b0a032405a8d9d00162df4226850b096211741aa90f88103053400583b717f101d619b943d0596514c26280e5031e05ba039c5a10555019e1438bfe809f160c0278d7308763522027c04f1bde019c637406da67a4de437284c5030e169c155406b83ba01ac0b690f716d501ae035806721ee2d02035c1951735019e159832d013901869279247060a048c0fc93988017049c0068225001612e4030816509d201b4289843700d6019a036c8a11146493c94192a9012901a603292991b01019e21884371ad90186259800b801a08940938061022a002a030c06909d2019c03280611b71019e03484e900e601b4034806709d200340b880c101c24aa40ca93c11d661fac74084272506186c85893a906ee3a4a039c0691ac61c5c6cd406d8ece3922034c159024e01b4019830709d201a413787671c5d01b6093803300d2356c38b8d8080d312c4033c00d044a019c27480691ade1d9c7344069824e019c274806900ca0594039406980ce13a4034806d00e71d9c70a406d865a0c1c15f926680d313a46b68d57286a1952033c069024e019c27481650372358a033c03b019e01b40b2806700ca36dc50e815b1b7501b627481650206033c21884e9037213a428888a32506204c07a844f006a021445287a9114e21c4450887b249e00346b089f1012a16fc24f8111070a02fc1d783b306d201b46ac861b220a4acc33f83cd0a5e108403d815080db03d401a88a50f52229c46a808b0d22024c0a8406789d2144445192592512019a034c2250019018606092a280ab0c440a3404f888a1ca2026c00303c9002e12c800a80930b840344041821a070a017c1cd005d00ee12c8158804f096401340178602) (ReplayFast.packedGroup 6 0x37cc04b86b91ce5019e05f802d01060cec0c2832300ce3a0a03ac0ab1d0a02fc016808306020ae41618df318ea0cec0c283231d0613d491e854f00e902ae180832520ba1b1448c93cb10a60b0cab0864918ea01d667e82211af1015625180be805b09640168055017d00b604180bf025200c407980751d0200b40068d78805b00b4055407580ea39dc05f83e9095e39ca079cdf30562031203ac0751d020afc01882fd292501d606282b100ea37ca016c0c5057a31d405f877f09f6114c742802d0fd64a0c85884b31ce500b60be8339005a20b2055c0bf08a63a141928e8309ea48f40628cfd057a088463a402b860202fc2298e8506624bbc741802b068d01d605f84531d0a02ac04192ef01ce3a0c03a8e22815702fc24f8e730dd6114c74290b10fba493c4168055017e0af463a817d1af202cc05540c581ce031471140e7825602fa062c30106460d04424924f017e04a4a508030815704a401840979be63a0404b8e23017e174424c82fa812f04a405f401182520c8c00f80bb00220552028c01f02a900c60ab812b0062055c5da805117f6025c5fb82bf21c6039c0ee849917b9025e25b815680a301440ee84a302ad01460ab8bb5064600c40288bf705b20afc2c683e917f22e8c5ee8775018a2d8404b81ad1fe22f4204bcb61176a09145bc405182ae00c422986ab174500c6055803117f601445fb81251746020c04b80f3168d025e0188bfb00a22fdc0928ba30602020c1618699290a1af49d8809681e74c4c079403182ae04ac5da803102ae020c084805117ee0c6435884c917ba2e8c35c84a303b904260ab810902562ed2084c15701060424018c03117f1042627d84da80a3020c0ab92ef17f201440188bb481e707bc5bc40ab976a01460958156806313d4187895b06460d1c9b185191092212c2b2924f248e4a0c7b49529006a00c45fd8759273240cc416858f0cd2179c02880f300f618ba018c323061e02ac1a3884b2506212492784f502ae256c08481dd206e495c0908ba30062114c0088bf68213055c24c8bdd002212a45fb40ab86464a6416c8bdd17ee12b40ab407580564af202cc059021a05543c080b080b30164724877f1c9501663c287831d6501560958e22807703ec00f80fc80570934424802b109500b605593df054a0b740c5832e8003059c0cd8195005a0164115800101b600ec0b282b30576040ca5e80d680770c540ab935902060b0406b94e703be04cc05190b12a924892016c19b032a0d54009c22b01aa016406d8013043a088c07e80010076028c084805502ca00b477f405580ea0152084c157014603f40818143230618d40c892df230901d619a8311049a04ec13d405581b6055c06b91a102060c449ac403b8456035402c80db0026087411180fd00021ce403a810902060c4401d8165049a08141088055033100ee19a822b044603f406a80750212040c18682bb01ae53a409984ed007609fc3f5867f289104260a182c10566035c0b284b3267a04cc10a8695033206042b9917e80eb08ac03a818d020501d610e831100ea1aecac28109049a0b8c2bc827a82131af411581dd0446064410581650dfa042419494e9299604ca03ac22300e90636115822305820acc06b8165267a01d610a87e3103501661aa822b01b60164081822301fa00043f240598456036c009821d00020c449ac827f00ea1a9c35786b102660d54188822b02ae0164051802f041e1aec0ee407580020c4413c824104fe19fc115935902ca004c11180fd01aa1cbc1868355065213d481a874711fe073c3e940598eae035c0bf85c123a61d948e3403ba7c608140ee903702c9004e115822301fa055c2f9818f0c0e035418a8f04800717cc009400182ce088c00083ef26f608ac001801381fa055c0c7860701aa0c5443b4003800208ac081822307de4dec1aa91cd221e09a49134001807608ac01980d502ae088c07e80db0026448c00181410c0e00041868eff11fe241c923881911aa076c0ec90a5010a06f40a48497080a1e5c0b2842711ae412431480d729ca028c3bd93ce807700cc11581410622004c0ab822301fa0d5488e90d30291004e019822b00ea028c2f98059043a088c9c1800f0afa000c19a818d0076082c0c8949503260b9c1098f5900250636019822b00ea028c2f98059044603f40ab814121a6052415080d70b82092203ac5f30456016410e8223006603f40ab83552706003c2be83110006050410786bb03ba036486981490326063403a81e3005e04ca0c9c33504160644173821f092e064a0cac1270329067692d8efe8337089c119812b032b059c0b141918a7655ca0c7c55d21a2052407e860902ad059e1aa80068217244448b888f250649643f887c102cd02f608980b9021a042c06f4095815e025408780bd0111022e09f82bb020d01ae057806b011503c607582c301e1061e95480cc81ff12cc08f408381fe36dc1918301010649545c740ff825603fa004c009225d007e004801e830700241a74059801201620bfc0090abd05e6004859480e3002403840078012001a0b8c00928e105be00489ce82db00244a9416580122e820b1c00916ed05860048ca482bf00246cb415b80122c5a0acc0091605055e0048bee82ab0024754414d80123ab20a5c009176505260048bce828f00246a641458012379209fc0091bb1)))) (q (q (ReplayFast.packedGroup 6 0xcc259806a8053007c0578323002220f40048086804736bc0118cd8802b0054737802d1c2e0c049218e68802b00bc72c809100522f1400a8e1707da027c3148e6d061e171a017c029178a00b470b8323012200bc73687751e4a33c404794d31cd100be0168bc5293a385a016c12b012100a60948090804710340144015802a2f12010c12b02522eaa00dc075283d005619193d31cb1004e00980151ba204ac0a24015a99a2e62009c1290289001600f815f0002002406381610e020042001c16d0042035c01781650046096400284f5061e000c051817f0071000e097801302c6000c9b4938d0c52141c017802101ae005411683dd01f900560b1833702ca036c00d82bb234d004e002873f025e4da41138012800b008c0178003025e4da401080d50022001428382ad029200b40109369025e000c0178023000a0cdc283876d0dda4e3431480d50022059406b952d045a54c409c80db05ea058a002c0d5113a04cc00881650652035c051817f0eb2223c4888913122e4a0c43787a90fe240cc0808105000a0c2c07e8f250446012a002c4ef02da046408b803500f605a400280db02a21efc11384a702c602342df80150e26026c14482c880470084001802f01ae059408180d3004500be001812f26d2444c05181ef0001000e097802101ae077400180a30d8a00040f9804e80070774097936900420144081804102ca00bc81b81330fd62274941925901aa457433f8eff0022000c01e822302c50106097936900420004024804080a304bc01080d700a2035494488ff249e4aa40004049866e1ce40f18049026600bc24b825f002101460979369002200049ba84df01fa3c940a44041849a0c4406a8fdd04b900f67b4808506220c3c27a80d711361d0c77f80fd0cfe17ccac780db057617040b592a90fde20240d78141273900e608585d88047127c0994021804605240108039014612e41be808c8073000409740218046052401084df00210086011814902c600440108223005b02dc07e40218022052c016816503be008406a402d8022052c016884b0fd60c0419184f3206e0bec42a80d50a5617a401e8038805b4a0c92c91530dce03f407480d4804704bc02080230fb6077400881630c724aa406087ef2576080c25c808c804700b4081805102c64aa43f59283004500b6097816d00a2058c05182a101aa00b40184051825e01060f98000804742c4011402d89ea04b40164023896604ca008c011017201640118031003e014400480f7061a0104086831f00ca033411480df056e025c10a834100c61e3c35d80bc812f010408680110172008c0188065019a08a406f82b700b20cf418f8051001203dc1868061003e0d0403180b10f1e1f2414c81a32a62057405d4065804600c4020800903e603dc00880b9021a0c7c05f86a88083025c011c059000e01941aa8023008101960038059019e440a011c033000e1dcc0aa801101720434041824305621fec0114063802202e4424924f206e12a40894059814e016408980112a5602e202cc0a700b2043400880b9024a12a40584059824e02ac06680110172029c1958031000e018c032810d0246223c3f586c72506016411192f101ed019600880b900664dc4056808280c702d4018401180ca04bc008806280cb049c0008065015707bc05340658062000403280b1000e00440418777294a0552032c00706660cfc008808302b21c0c3bd8059014e0004183900f0166080438587eb2496496431d863f1dfe45742b293af0d12192a011c4b301750046019803101560434028824d0646008c00880a71fda1af49df82db1fba1b42011c033006201444889247004500462c3801080473f74354831701ed0046019803100a202ac08682590162004423680650586037c1148022817f493c0c340ab8066025e0938030812b3ad440f8e0480eb0734047943a80db164c42c404da50642c409a403d89e21b9c48388750c0a10b48c083cf121248ec382846f104d00b631b93a5268a492c21a891080430c0c2f08400801304a411782250462007c01084a709521e3c03885e300121da40d1809680130024327921c8043018400f8075045e089411881cd019e025425c878f005a025c010803d00da02ac0b88219009902ae063811f022a041c14e813e80db0c8c19680c6809b031c036815e807b0c5c126833b01560ba4026948f007a40ec0fa40ab849a0c5c24892648043002432790a1004209348e781ab033e487493491a480431bec010922a812b018418b822f044a08c40e6802d003e033c04a80970b8602ac06381150c7210cc06086630a2e080a055c3230432057c181806d056e0d1c0a394651095025e072821901dd01d611782250462073424f84b1095e12cc03885e3003e01843c7831700ea00b4257801f096612c424f80cf012a0c8c04b815f01de030c161806c812f18e484e84b3095e12c424f921d22e207dc8ff84810746483c180866302e2516c4804075821a031c08781150c720e1490e917123fd019e10c815e80ab385c7078e1107d236ba016c051021a008e01180cc805702fc0738129006200b40418e2300aa39dc0338075005637ca03ac03100aa39dc0338e23017e00b404180c5056e31d49778e8309ea0c0481b87eb250649649f78f6919fa02140a9946b285249aa033ce231d0202ac742807500ce) (q (ReplayFast.packedGroup 6 0x442ba85d7032e00ec025802923ea164c9db9136805322a4825802f2265005e0008011009215d42eb801700524b7400ac01523c900a602480110bae17540cb8028807700ec82f400f83d6006c007856d009746b48d9802f20d500a62bb81eb0aea15cc2ad91e52336565401f814f0fea19440258029009a199c0f9805b0fb247ea026c75d242a032401390f8809719442b992170ae248442bb81eb026214ec2ad9177242a164c2f380270bf643e43348283243247ecacc853e8093175c9ee40458ebe4a6a016c02d23bd00ee8c7802f232100b68f9802f212100a6050807f0ccd0046014853b007615d401480110bae00b201dd445002100b6293801c8053175c0224023a3ca4264005920a8043008c010803d007241b2011d1ad20d6002c8dc4021a0ce00ac8d7401fa28a00f489a40018252000200ec01d005a00cc841401da11a00f48ed400f801e47dc84a802f23c1006e0f59569007e41e2007c00f23b200cc83f400f807a003a002c00509b9000e0008002802b426401791fa8027478c8fc802f212d003e844802d2129001604a80050d8a3822004c00f2701001636680948003049c00f800100c2002407d830b010252e40028849109a057c3d482290022038c0098137049a0ce4a4b80a52762161c35e814d009e453a009c011297221343d48849249e40dc088801324860292009c011067a141c254814d0f1e4f540b440058012007c00080fb003a0202000c0110012004c00086070009000600980090002001609380f88003000400284ed061e00ec3a24013800200142768009019e0c84205816f02f50006004830f000a13b40678001064652e4205816f003500060028009061e000407c889b120e235440c89050f5223fc923924f003e031c114804d0c0e13b43978061019e489400980a905ba0b6c00a8029022a4f84010812305a607642c382a50282084c0c4827f22421c62010c41b081e235a009c6071136241c46a89050f5223fc923924f043a11b491280a90e720cf400a824d241e4e5410894c306ca49940768012802b181c09f9037022a12a42838049020e1a2c00a4005804208cc114801f000a019c0404005804208a4002800904660044011889b007723fc40e871e8047033c0b780f900fa00ea010c023001200840088001065a038407a801f0236181c186889b0c724cca011c009004203d400f811b0022181c070804b023a170408f82c306463efc42788d50cca197c20a85808043012c0048021000212c400f8011009a1e3c06785e300e2471c027802301f2181c022819c809f0b0c07887010299013607580e30e020392024c17100920392010c1f3024e0082025c127003e002407f80110966046c38080f4809305c4045400b8756002a022c43300150106225800a807b0ea40054039874e002a01ac3a5001500ce1d1800a80630e84005402f873e002a016c39b001500ae1d6800a805312a43f4402780a601b2011c0811771008611b80090479005e0038002802b1704034870e80270934001801f054e155c19c80a502b602a40bd809c801b009c0ee400b802e00340158017001a008470880291c32002c70d8015002600b47079299245236ba00ac017001a00a470c810f0016386c0108e11019e3cfc0228015061e55c43f59259005a1fdc7074021802e00340148e1900423da43ee87e7249e242c01190370025008e00b800d005238640058e1b0e72043c19d8453002a4aa46ab8e152512226c0114021801a005c087802f0016386c229833b090a00a428284af00aa093429380210eda023c94a831719b100be0068017021e004c01784af0d72383a017c00d002e00bc0874029801a005c08784af001a005c087800b1c361dd470780291b5e00c40174029801a005c087800b1c360614977833b002a004c35c80288063003400b800b1c36034c1f4801322263842005c00b005b005c00684af021d00a62518e108017005c006800b1c22128c087400b802e00340148bab00161faca78400b802e0034707805f002600a45d584ef25064fbc35a8cd9005a0054362853d111e3864059800b1aad00b6006801725061ad418b824d021e4bbc7ee8e18805700840874029801a005c094810e802f04ac0938167011900360068129002d006e191883d1092212c9278032802f086400b94cd16dd005e01a801700364bc4a5187dc8037005c01480350e0200c200bc029003600b419e800d067e005c5e38185027a2e142518015095e0bec1f48bbe802f005c3748034802f00a400d800d005a00d419e80311cd6061409e8083002a12bc00b8e5c80370c8c01a82ff003600c4a5f802a803700d405b8035039a0c8c5de801b29a500b601a802d00521ccc5e44035a99a00b4006803502522f2201ac33d001a00d428f812916ad00d61808035109652e201ac03500522f1a01ac029060224fc0188323215a00ce191806f26e100be25b8014805b0c040168015290200a45e1854f1ada00a4a408bc30e665284677924f0442212406e402d896e0032014c129001b00a40468733010e00b4057800d01320c94014818305fa023419f817927a60d1c049884b27920132006c087005a02bc191802f011200a4046800d030500be014818305fa0234019833f01d2005402e834127a6213404987a9220a19fc11080710e2900b6191802903060b6400a873f011a) (ReplayFast.packedGroup 4 0x5114001402d895e000a014c4a30005009e25a8002804b04ac001401d896e000a00dc01b003a425c01c909a803b002c01e92088037479c840802b23c500660188035212d005e2938002801f149400140078bc6003c2ed400380064e2400340158bc6003c00980730bb5004e2f1800f253d004600e8014801f06dc00b8577002201240f585750ae215cc2eb853b032e003c8dd91df241a464c01f856d0fea19440098283212243cc03b8027008a01e2009c011009215c400785750bae00b2007c017009200442bb85750ae6175c012929b0cce1d7c0f98019009600ec0cb800f00261fd4146859702e90066012866703e64a6c3ab80170ebe15dc008804903d615d42b985d70a76156c0cb958310fa006c24280470002088401780291002200c95b8895006e053c00c91bf225a47042cb8669052a1b6a017d187232e446c8cc8707051e032a014c17302ee165c8e0828b229100962bb8011009207ac2ba85730bae14ec2ad819700520a0cac1887d00361214000802f004a009c87090f5091e432a012d187232e465488d87d92332163c1478024804f009c84991bd00ee1f64909402f90024adc98081cd029e00dc00c91bf230e46f4870912d0bce07fc02b87d9238100661338019217500a62bb80110aea15cc2eb81970052200495b800e8053))) (q (ReplayFast.packedGroup 3 0x84008800d0e1200ac8f44011851e0024010400d974a0104702400580060094014800105f6003c00b80270089000e0078001002e009c00e802d005200540038003001a001402080112a0e010c06c80d08007004c01d8002800f167c003402f804e00a4017958310be006a018d205243200cc851402b807a00e484e40198032482484d803323f9007e00b8030801700dc00f800b005644ca018c035007e00c4019909c806b482c8fd803521310116163801904c600c6018803e805f00a40168009805e4ba429d800880330064845802b23f100fe8ff802b211900ee2cd8006806f412c82380392099000e0508002805f) (q (ReplayFast.packedGroup 1 0x7401680290002000c00380308007003c00d8009003100060148027005a00140048029005a009c00b8001001e000c0028023121e0aac00e80090016) (ReplayFast.packedGroup 0 0xf00021af40178027001e00740008013003d00060078017004e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36477 : (runProg 6 (evenMask 217) (s36477,get4 s36477 0) p36477).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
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
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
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
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [60] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6495 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6499 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6711 := (m.poolC false [58, 63] [60] 0 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h15 h24 h39 h64 h76 h79 h80 h88 h103 h108 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u75 := (R u108 (R u80 (R u76 Z598 76) 80) 108)
  have u74 := (R u108 (R u80 (R u76 Z604 76) 80) 108)
  have u68 := (R u108 (R u80 (R u76 Z609 76) 80) 108)
  have u92 := (R u108 (R u80 (R u76 Z610 76) 80) 108)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u45 (R u39 (R u15 Z2397 15) 39) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s36477 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3500,Z6656,(R u1 Z3 1)⟩,⟨(R Z1169 u24 24),Z4401,Z7789,(R Z1169 u24 24)⟩,⟨Z1971,Z4903,Z1971,Z1971⟩,⟨Z2746,Z5700,Z2746,Z2746⟩⟩,⟨⟨(R Z218 u13 13),Z3703,(R Z6846 u68 68),(R Z218 u13 13)⟩,⟨(R Z1358 u74 74),Z4534,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u108 Z2176 108),Z5401,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z2947,(R Z5811 u120 120),Z2947,Z2947⟩⟩,⟨⟨(R u15 Z524 15),Z3874,(R Z7169 u64 64),(R u15 Z524 15)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z4691,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u109 Z2363 109),Z5479,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3051,Z6072,Z3051,Z3051⟩⟩,⟨⟨Z970,Z4258,Z7559,Z970⟩,⟨Z1763,Z4826,Z1763,Z1763⟩,⟨(R u113 Z2557 113),(R Z5568 u120 120),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3303,Z6426,Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3539,Z6696,(R u65 Z28 65)⟩,⟨(R u88 Z1228 88),Z4428,(R Z7842 u64 64),(R u88 Z1228 88)⟩,⟨(R (R u39 Z1999 39) u47 47),Z5333,(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,⟨(R Z2783 u120 120),Z5720,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R Z295 u78 78),Z3758,(R (R Z6880 u64 64) u68 68),(R Z295 u78 78)⟩,⟨Z1401,Z4550,Z1401,Z1401⟩,⟨(R u108 Z2273 108),Z5424,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z2979,(R Z5858 u120 120),Z2979,Z2979⟩⟩,⟨⟨(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),Z3986,(R Z7328 u75 75),(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47)⟩,⟨(R u29 Z1555 29),(R Z4712 u120 120),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u80 Z2476 80),(R Z5503 u120 120),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R u108 Z3086 108),Z6146,(R u108 Z3086 108),(R u108 Z3086 108)⟩⟩,⟨⟨Z998,(R Z4298 u120 120),Z7625,Z998⟩,⟨Z1824,Z4844,Z1824,Z1824⟩,⟨(R u113 Z2605 113),Z5584,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3326,(R Z6512 u92 92),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3594,(R (R (R Z6753 u68 68) u74 74) u92 92),(R u65 Z67 65)⟩,⟨Z1254,Z4462,Z1254,Z1254⟩,⟨Z2044,Z5357,Z2044,Z2044⟩,⟨(R u39 Z2807 39),(R Z5743 u120 120),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z3797,Z7029,(R u39 (R u15 Z320 15) 39)⟩,⟨Z1428,Z4601,Z1428,Z1428⟩,⟨(R u45 Z2300 45),Z5441,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3002,(R (R Z5964 u68 68) u74 74),Z3002,Z3002⟩⟩,⟨⟨Z883,Z4011,(R Z7368 u75 75),Z883⟩,⟨(R (R Z1627 u16 16) u24 24),Z4792,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2509 113),Z5520,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3180 u64 64),(R Z6216 u74 74),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z1065,Z4332,(R Z7710 u92 92),Z1065⟩,⟨(R u108 Z1852 108),Z4863,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2646,Z5612,Z2646,Z2646⟩,⟨Z3373,Z6548,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3641,(R Z6812 u68 68),(R u65 Z130 65)⟩,⟨Z1315,Z4502,Z1315,Z1315⟩,⟨(R u45 Z2084 45),Z5375,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z5779 u120 120),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u80 Z381 80),Z3843,(R Z7120 u92 92),(R u80 Z381 80)⟩,⟨(R u93 Z1487 93),(R Z4660 u120 120),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2329,Z5459,Z2329,Z2329⟩,⟨Z3030,(R Z6012 u68 68),Z3030,Z3030⟩⟩,⟨⟨Z931,(R Z4036 u120 120),(R Z7517 u92 92),Z931⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z4809 u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2525 49),(R Z5538 u120 120),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3243,(R Z6288 u75 75),Z3243,Z3243⟩⟩,⟨⟨(R u88 Z1122 88),Z4364,Z7745,(R u88 Z1122 88)⟩,⟨Z1943,Z4887,Z1943,Z1943⟩,⟨Z2678,Z5662,Z2678,Z2678⟩,⟨Z3454,Z6588,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3512,Z6668,(R u1 Z11 1)⟩,⟨(R Z1173 u24 24),(R Z4405 u120 120),Z7806,(R Z1173 u24 24)⟩,⟨Z1975,Z5317,Z1975,Z1975⟩,⟨Z2750,(R Z5704 u120 120),Z2750,Z2750⟩⟩,⟨⟨(R u14 Z255 14),Z3715,(R Z6853 u68 68),(R u14 Z255 14)⟩,⟨Z1363,(R Z4538 u120 120),Z1363,Z1363⟩,⟨Z2209,Z5409,Z2209,Z2209⟩,⟨Z2953,Z5838,Z2953,Z2953⟩⟩,⟨⟨(R u15 Z531 15),Z3878,(R Z7259 u74 74),(R u15 Z531 15)⟩,⟨(R u29 Z1507 29),(R Z4696 u120 120),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R Z2433 u79 79) u103 103),Z5491,(R (R Z2433 u79 79) u103 103),(R (R Z2433 u79 79) u103 103)⟩,⟨Z3061,Z6088,Z3061,Z3061⟩⟩,⟨⟨Z980,Z4269,(R Z7582 u92 92),Z980⟩,⟨(R u39 Z1783 39),Z4831,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u49 Z2577 49),Z5572,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨(R Z3312 u120 120),Z6436,(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3564,(R Z6706 u64 64),(R u65 Z34 65)⟩,⟨(R u88 Z1233 88),Z4442,(R Z7848 u64 64),(R u88 Z1233 88)⟩,⟨(R u39 Z2031 39),Z5338,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨Z2787,Z5724,Z2787,Z2787⟩⟩,⟨⟨(R Z299 u78 78),Z3762,(R Z6900 u64 64),(R Z299 u78 78)⟩,⟨(R (R Z1409 u75 75) u92 92),Z4564,(R (R Z1409 u75 75) u92 92),(R (R Z1409 u75 75) u92 92)⟩,⟨(R u108 (R u76 Z2278 76) 108),Z5428,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨Z2987,(R Z5864 u120 120),Z2987,Z2987⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),Z3992,(R (R Z7343 u75 75) u92 92),(R u80 (R u76 Z821 76) 80)⟩,⟨(R u29 (R u15 Z1565 15) 29),Z4722,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u80 Z2481 80),Z5507,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨(R u108 Z3095 108),Z6156,(R u108 Z3095 108),(R u108 Z3095 108)⟩⟩,⟨⟨Z1005,Z4310,(R Z7632 u64 64),Z1005⟩,⟨Z1831,Z4848,Z1831,Z1831⟩,⟨(R u113 Z2615 113),Z5592,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3333,(R Z6520 u92 92),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3614,(R (R Z6770 u68 68) u75 75),(R u1 Z89 1)⟩,⟨(R u29 Z1267 29),Z4471,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2048,Z5361,Z2048,Z2048⟩,⟨(R (R Z2834 u103 103) u120 120),(R Z5747 u120 120),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z3811,(R Z7059 u75 75),(R (R Z350 u79 79) u103 103)⟩,⟨(R Z1438 u12 12),(R Z4606 u120 120),(R Z1438 u12 12),(R Z1438 u12 12)⟩,⟨(R u109 Z2316 109),Z5445,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3007,(R Z5980 u68 68),Z3007,Z3007⟩⟩,⟨⟨Z898,Z4022,(R Z7375 u75 75),Z898⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z4796,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2513 113),Z5525,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3195,(R (R Z6230 u64 64) u74 74),Z3195,Z3195⟩⟩,⟨⟨(R u93 Z1083 93),Z4342,(R Z7724 u92 92),(R u93 Z1083 93)⟩,⟨(R u108 Z1861 108),Z4867,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2650,(R Z5643 u120 120),Z2650,Z2650⟩,⟨Z3397,Z6558,Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z153,Z3649,(R (R Z6830 u68 68) u92 92),Z153⟩,⟨Z1323,Z4511,Z1323,Z1323⟩,⟨(R u109 Z2121 109),Z5379,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u49 Z2895 49),(R Z5783 u120 120),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u88 Z389 88),Z3850,Z7129,(R u88 Z389 88)⟩,⟨(R u93 Z1491 93),Z4668,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z5463,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3034,(R Z6024 u68 68),Z3034,Z3034⟩⟩,⟨⟨Z936,Z4041,(R Z7530 u64 64),Z936⟩,⟨Z1712,Z4813,Z1712,Z1712⟩,⟨(R u49 Z2529 49),Z5542,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3258,Z6378,Z3258,Z3258⟩⟩,⟨⟨(R u88 Z1134 88),Z4370,(R Z7758 u64 64),(R u88 Z1134 88)⟩,⟨Z1948,Z4891,Z1948,Z1948⟩,⟨(R u49 Z2688 49),Z5669,(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3460,(R Z6599 u64 64),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3525,Z6676,(R u65 Z20 65)⟩,⟨(R u88 Z1179 88),Z4414,(R Z7811 u64 64),(R u88 Z1179 88)⟩,⟨(R u39 Z1983 39),Z5322,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z2757,Z5711,Z2757,Z2757⟩⟩,⟨⟨(R u14 Z262 14),Z3724,(R Z6858 u68 68),(R u14 Z262 14)⟩,⟨Z1375,Z4542,Z1375,Z1375⟩,⟨(R u108 Z2217 108),(R Z5413 u120 120),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z2962,Z5846,Z2962,Z2962⟩⟩,⟨⟨(R u14 Z688 14),Z3882,(R Z7311 u75 75),(R u14 Z688 14)⟩,⟨(R u93 Z1527 93),Z4702,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R (R (R Z2458 u16 16) u44 44) u47 47) u64 64),(R Z5495 u120 120),(R (R (R (R Z2458 u16 16) u44 44) u47 47) u64 64),(R (R (R (R Z2458 u16 16) u44 44) u47 47) u64 64)⟩,⟨(R (R Z3075 u44 44) u64 64),(R Z6108 u75 75),(R (R Z3075 u44 44) u64 64),(R (R Z3075 u44 44) u64 64)⟩⟩,⟨⟨Z985,Z4277,Z7597,Z985⟩,⟨(R Z1813 u103 103),Z4835,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2587 49),Z5576,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3317,(R Z6448 u64 64),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3575,(R Z6723 u68 68),(R u1 Z38 1)⟩,⟨(R u88 Z1241 88),Z4448,(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨(R u39 Z2035 39),Z5343,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u39 Z2793 39),Z5735,(R u39 Z2793 39),(R u39 Z2793 39)⟩⟩,⟨⟨(R u39 Z307 39),Z3767,(R Z6970 u64 64),(R u39 Z307 39)⟩,⟨Z1414,Z4572,Z1414,Z1414⟩,⟨(R u108 (R u76 Z2283 76) 108),Z5432,(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,⟨Z2991,Z5868,Z2991,Z2991⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z3996,(R Z7353 u75 75),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 (R u15 Z1569 15) 29),Z4728,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u49 Z2494 49),Z5511,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6184 u74 74),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R Z1015 u24 24),Z4316,(R (R Z7696 u64 64) u92 92),(R Z1015 u24 24)⟩,⟨(R Z1842 u44 44),Z4853,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨Z2628,Z5599,Z2628,Z2628⟩,⟨Z3341,(R (R Z6530 u64 64) u92 92),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3618,(R (R Z6795 u68 68) u92 92),(R u1 Z99 1)⟩,⟨(R u93 Z1287 93),Z4487,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2069,Z5366,Z2069,Z2069⟩,⟨(R (R Z2838 u103 103) u120 120),Z5751,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z354,Z3826,Z7087,Z354⟩,⟨(R u29 Z1473 29),Z4616,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2320 109),(R Z5450 u120 120),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3012,(R Z5992 u68 68),Z3012,Z3012⟩⟩,⟨⟨Z908,Z4028,(R Z7490 u92 92),Z908⟩,⟨(R u88 (R u80 Z1646 80) 88),Z4800,(R u88 (R u80 Z1646 80) 88),(R u88 (R u80 Z1646 80) 88)⟩,⟨(R u113 Z2517 113),Z5529,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3207,(R Z6256 u75 75),Z3207,Z3207⟩⟩,⟨⟨Z1105,Z4350,(R (R Z7731 u64 64) u92 92),Z1105⟩,⟨(R u109 Z1905 109),(R Z4872 u120 120),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2662,Z5653,Z2662,Z2662⟩,⟨Z3417,(R Z6567 u64 64),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z164,Z3656,(R (R Z6835 u68 68) u92 92),Z164⟩,⟨Z1330,Z4517,Z1330,Z1330⟩,⟨Z2156,Z5384,Z2156,Z2156⟩,⟨Z2916,Z5797,Z2916,Z2916⟩⟩,⟨⟨(R u88 (R u80 Z399 80) 88),Z3857,Z7146,(R u88 (R u80 Z399 80) 88)⟩,⟨(R u93 Z1495 93),Z4676,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2337 45),Z5470,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3042,Z6030,Z3042,Z3042⟩⟩,⟨⟨Z955,Z4045,Z7541,Z955⟩,⟨Z1735,Z4817,Z1735,Z1735⟩,⟨(R u113 Z2549 113),Z5550,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3263,(R Z6398 u64 64),Z3263,Z3263⟩⟩,⟨⟨Z1146,Z4377,Z7770,Z1146⟩,⟨Z1953,Z4895,Z1953,Z1953⟩,⟨Z2731,Z5675,Z2731,Z2731⟩,⟨Z3465,Z6610,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3531,Z6684,(R u65 Z24 65)⟩,⟨(R u88 Z1184 88),Z4420,(R Z7817 u64 64),(R u88 Z1184 88)⟩,⟨(R u39 Z1990 39),Z5327,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨Z2778,Z5715,Z2778,Z2778⟩⟩,⟨⟨(R u14 Z267 14),Z3738,(R (R Z6862 u64 64) u68 68),(R u14 Z267 14)⟩,⟨Z1382,Z4546,Z1382,Z1382⟩,⟨(R u108 Z2269 108),Z5419,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z2970,Z5854,Z2970,Z2970⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z3886,(R Z7323 u75 75),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u93 Z1533 93),Z4706,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u80 Z2470 80),(R Z5499 u120 120),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3080,Z6132,Z3080,Z3080⟩⟩,⟨⟨Z991,Z4293,Z7610,Z991⟩,⟨Z1818,Z4839,Z1818,Z1818⟩,⟨(R u49 Z2591 49),Z5580,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3321,(R Z6500 u92 92),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3585,(R Z6740 u68 68),(R u1 Z42 1)⟩,⟨(R (R u88 Z1250 88) u120 120),Z4452,(R (R u88 Z1250 88) u120 120),(R (R u88 Z1250 88) u120 120)⟩,⟨(R u39 Z2039 39),Z5352,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R u39 Z2797 39),(R Z5739 u120 120),(R u39 Z2797 39),(R u39 Z2797 39)⟩⟩,⟨⟨(R u15 Z314 15),Z3774,Z7011,(R u15 Z314 15)⟩,⟨Z1420,Z4584,Z1420,Z1420⟩,⟨(R u108 (R u76 Z2288 76) 108),Z5437,(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,⟨Z2996,(R Z5954 u68 68),Z2996,Z2996⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4006,(R Z7364 u75 75),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1590 93),Z4786,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2505 49),Z5516,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6200 u74 74),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u88 Z1028 88),Z4322,(R Z7706 u92 92),(R u88 Z1028 88)⟩,⟨(R u108 Z1846 108),Z4857,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2640,Z5605,Z2640,Z2640⟩,⟨Z3357,Z6536,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3633,(R (R Z6805 u64 64) u68 68),(R u1 Z103 1)⟩,⟨Z1307,Z4495,Z1307,Z1307⟩,⟨(R (R Z2079 u103 103) u120 120),Z5370,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨Z2846,Z5758,Z2846,Z2846⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3831,(R Z7096 u92 92),(R (R Z374 u16 16) u24 24)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z4653,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u109 Z2324 109),Z5454,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3023,(R Z6000 u68 68),Z3023,Z3023⟩⟩,⟨⟨Z927,Z4032,(R Z7500 u64 64),Z927⟩,⟨(R u49 (R u1 Z1669 1) 49),Z4804,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2521 113),Z5533,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z6274 u75 75),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R Z1117 u24 24),(R Z4356 u120 120),Z7738,(R Z1117 u24 24)⟩,⟨Z1930,Z4883,Z1930,Z1930⟩,⟨Z2674,Z5658,Z2674,Z2674⟩,⟨Z3428,Z6578,Z3428,Z3428⟩⟩⟩,⟨⟨⟨Z194,Z3679,(R Z6840 u68 68),Z194⟩,⟨(R (R Z1354 u74 74) u92 92),Z4528,(R (R Z1354 u74 74) u92 92),(R (R Z1354 u74 74) u92 92)⟩,⟨Z2161,Z5388,Z2161,Z2161⟩,⟨(R u113 Z2933 113),(R Z5807 u120 120),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u14 Z476 14),Z3864,(R Z7151 u64 64),(R u14 Z476 14)⟩,⟨(R u93 Z1499 93),Z4683,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2357 109),Z5475,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3047,(R Z6060 u92 92),Z3047,Z3047⟩⟩,⟨⟨Z960,Z4253,(R Z7545 u64 64),Z960⟩,⟨Z1759,(R Z4822 u120 120),Z1759,Z1759⟩,⟨(R u113 Z2553 113),(R Z5555 u120 120),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3296,(R Z6408 u92 92),Z3296,Z3296⟩⟩,⟨⟨Z1164,Z4388,Z7774,Z1164⟩,⟨Z1963,(R Z4899 u120 120),Z1963,Z1963⟩,⟨Z2738,(R Z5694 u120 120),Z2738,Z2738⟩,⟨Z3493,Z6624,Z3493,Z3493⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3503,Z6658,(R u1 Z5 1)⟩,⟨(R Z1170 u24 24),Z4402,Z7792,(R Z1170 u24 24)⟩,⟨Z1972,Z5314,Z1972,Z1972⟩,⟨Z2747,Z5701,Z2747,Z2747⟩⟩,⟨⟨(R u65 Z221 65),Z3707,(R (R Z6847 u64 64) u68 68),(R u65 Z221 65)⟩,⟨(R (R Z1359 u74 74) u92 92),Z4535,(R (R Z1359 u74 74) u92 92),(R (R Z1359 u74 74) u92 92)⟩,⟨(R Z2187 u74 74),Z5403,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z2949,(R Z5812 u120 120),Z2949,Z2949⟩⟩,⟨⟨(R u15 Z525 15),Z3875,(R Z7171 u64 64),(R u15 Z525 15)⟩,⟨(R u29 Z1504 29),(R Z4693 u120 120),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R Z2381 u78 78),Z5480,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3052,Z6080,Z3052,Z3052⟩⟩,⟨⟨Z971,Z4260,(R Z7560 u64 64),Z971⟩,⟨Z1765,Z4827,Z1765,Z1765⟩,⟨(R u113 Z2558 113),Z5569,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3306,Z6428,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3540,(R Z6698 u64 64),(R u65 Z29 65)⟩,⟨(R u88 Z1229 88),Z4431,Z7844,(R u88 Z1229 88)⟩,⟨(R (R u39 Z2001 39) u47 47),Z5335,(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,⟨(R Z2784 u120 120),(R Z5721 u120 120),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z296,Z3759,(R (R Z6883 u64 64) u68 68),Z296⟩,⟨Z1404,Z4551,Z1404,Z1404⟩,⟨(R u108 (R u76 Z2275 76) 108),Z5425,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨Z2983,(R Z5859 u120 120),Z2983,Z2983⟩⟩,⟨⟨(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47),Z3988,(R Z7329 u75 75),(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47)⟩,⟨(R u29 (R u15 Z1556 15) 29),(R Z4714 u120 120),(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u108 Z2478 108),(R Z5504 u120 120),(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨Z3089,Z6148,Z3089,Z3089⟩⟩,⟨⟨Z999,(R Z4300 u120 120),(R Z7626 u64 64),Z999⟩,⟨Z1825,(R Z4845 u120 120),Z1825,Z1825⟩,⟨(R u113 Z2612 113),Z5585,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3327,(R Z6514 u92 92),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3595,(R (R Z6766 u68 68) u75 75),(R u65 Z68 65)⟩,⟨(R u29 Z1255 29),Z4464,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2045,Z5358,Z2045,Z2045⟩,⟨Z2809,Z5744,Z2809,Z2809⟩⟩,⟨⟨(R Z347 u79 79),Z3799,(R Z7030 u64 64),(R Z347 u79 79)⟩,⟨Z1431,Z4602,Z1431,Z1431⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u47 47),Z5442,(R (R u45 (R Z2312 u13 13) 45) u47 47),(R (R u45 (R Z2312 u13 13) 45) u47 47)⟩,⟨Z3003,(R (R Z5968 u68 68) u75 75),Z3003,Z3003⟩⟩,⟨⟨Z894,Z4012,(R (R Z7369 u64 64) u75 75),Z894⟩,⟨(R (R Z1628 u24 24) u64 64),Z4793,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2510 113),Z5521,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3181 u64 64),(R Z6220 u74 74),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u93 Z1070 93),Z4334,(R (R Z7711 u64 64) u92 92),(R u93 Z1070 93)⟩,⟨(R u108 Z1855 108),(R Z4864 u120 120),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2647,Z5620,Z2647,Z2647⟩,⟨Z3392,Z6550,Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z147,Z3642,(R Z6813 u68 68),Z147⟩,⟨Z1317,Z4506,Z1317,Z1317⟩,⟨(R u45 Z2089 45),Z5376,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R (R Z2865 u24 24) u64 64),Z5780,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u88 Z382 88),Z3845,(R Z7122 u92 92),(R u88 Z382 88)⟩,⟨(R u93 Z1488 93),Z4662,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2330 45),(R Z5460 u120 120),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3031,(R Z6014 u68 68),Z3031,Z3031⟩⟩,⟨⟨Z932,Z4038,(R Z7518 u92 92),Z932⟩,⟨(R u113 (R u65 Z1701 65) 113),Z4810,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2526 49),Z5539,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3245,(R (R Z6292 u64 64) u75 75),Z3245,Z3245⟩⟩,⟨⟨(R u88 Z1124 88),Z4366,Z7746,(R u88 Z1124 88)⟩,⟨Z1945,Z4888,Z1945,Z1945⟩,⟨(R Z2679 u120 120),Z5666,(R Z2679 u120 120),(R Z2679 u120 120)⟩,⟨Z3455,Z6592,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3517,(R Z6670 u64 64),(R u1 Z16 1)⟩,⟨Z1174,(R Z4406 u120 120),(R Z7807 u64 64),Z1174⟩,⟨Z1976,Z5318,Z1976,Z1976⟩,⟨Z2752,Z5707,Z2752,Z2752⟩⟩,⟨⟨(R u14 Z256 14),Z3716,(R Z6854 u68 68),(R u14 Z256 14)⟩,⟨Z1368,(R Z4539 u120 120),Z1368,Z1368⟩,⟨(R (R Z2210 u44 44) u47 47),Z5410,(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,⟨Z2958,(R Z5843 u120 120),Z2958,Z2958⟩⟩,⟨⟨(R Z536 u12 12),Z3879,(R (R Z7271 u64 64) u74 74),(R Z536 u12 12)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z4698,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨Z2435,Z5492,Z2435,Z2435⟩,⟨Z3067,Z6092,Z3067,Z3067⟩⟩,⟨⟨Z982,Z4270,(R Z7583 u92 92),Z982⟩,⟨(R u39 Z1784 39),Z4832,(R u39 Z1784 39),(R u39 Z1784 39)⟩,⟨(R u49 Z2578 49),(R Z5573 u120 120),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨(R Z3314 u120 120),Z6440,(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩⟩,⟨⟨⟨Z35,Z3566,(R Z6708 u64 64),Z35⟩,⟨(R u88 Z1235 88),Z4443,(R Z7851 u64 64),(R u88 Z1235 88)⟩,⟨(R u39 Z2032 39),Z5339,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨Z2789,Z5732,Z2789,Z2789⟩⟩,⟨⟨Z300,Z3763,(R Z6948 u92 92),Z300⟩,⟨(R (R Z1410 u75 75) u92 92),Z4568,(R (R Z1410 u75 75) u92 92),(R (R Z1410 u75 75) u92 92)⟩,⟨(R u108 Z2279 108),Z5429,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z2988,(R Z5865 u120 120),Z2988,Z2988⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z3993,(R (R Z7344 u75 75) u92 92),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u29 Z1566 29),Z4724,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2490 49),Z5508,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3100 u92 92),(R Z6166 u64 64),(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨Z1009,Z4311,(R Z7688 u92 92),Z1009⟩,⟨Z1834,Z4849,Z1834,Z1834⟩,⟨(R u113 Z2616 113),Z5593,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3335,(R Z6522 u92 92),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3615,(R (R Z6771 u68 68) u75 75),(R u1 Z90 1)⟩,⟨Z1278,Z4472,Z1278,Z1278⟩,⟨Z2049,Z5362,Z2049,Z2049⟩,⟨(R Z2835 u120 120),(R Z5748 u120 120),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z3813,(R Z7060 u75 75),(R (R Z351 u79 79) u103 103)⟩,⟨(R u29 Z1468 29),(R Z4608 u120 120),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2317 109),Z5447,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3008,(R (R Z5986 u68 68) u92 92),Z3008,Z3008⟩⟩,⟨⟨Z904,Z4023,(R (R Z7376 u64 64) u75 75),Z904⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z4797,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2514 113),Z5526,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3197,(R (R Z6232 u64 64) u74 74),Z3197,Z3197⟩⟩,⟨⟨Z1091,Z4344,(R Z7725 u92 92),Z1091⟩,⟨(R Z1867 u68 68),Z4869,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2651,Z5644,Z2651,Z2651⟩,⟨Z3399,Z6560,Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z160,Z3651,(R (R Z6831 u68 68) u92 92),Z160⟩,⟨Z1327,Z4513,Z1327,Z1327⟩,⟨Z2133,Z5380,Z2133,Z2133⟩,⟨(R u49 Z2902 49),(R Z5784 u120 120),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u88 (R u80 Z393 80) 88),Z3852,Z7133,(R u88 (R u80 Z393 80) 88)⟩,⟨(R u93 Z1492 93),Z4671,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2334 45),Z5464,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3035,(R (R Z6026 u64 64) u68 68),Z3035,Z3035⟩⟩,⟨⟨Z941,Z4042,Z7531,Z941⟩,⟨Z1723,Z4814,Z1723,Z1723⟩,⟨(R u49 Z2530 49),Z5546,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3259,Z6382,Z3259,Z3259⟩⟩,⟨⟨(R u88 Z1135 88),Z4373,Z7761,(R u88 Z1135 88)⟩,⟨Z1949,Z4892,Z1949,Z1949⟩,⟨(R u113 Z2708 113),Z5670,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3462,(R Z6600 u64 64),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3527,Z6680,(R u65 Z21 65)⟩,⟨(R u88 Z1180 88),Z4416,Z7813,(R u88 Z1180 88)⟩,⟨(R u39 Z1984 39),Z5324,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨Z2768,Z5712,Z2768,Z2768⟩⟩,⟨⟨Z263,Z3733,(R Z6859 u68 68),Z263⟩,⟨Z1376,Z4543,Z1376,Z1376⟩,⟨(R u108 Z2220 108),(R Z5414 u120 120),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z2964,(R Z5847 u120 120),Z2964,Z2964⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z3883,(R Z7312 u75 75),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u93 Z1528 93),Z4703,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),Z5496,(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,⟨(R (R Z3077 u44 44) u64 64),Z6118,(R (R Z3077 u44 44) u64 64),(R (R Z3077 u44 44) u64 64)⟩⟩,⟨⟨Z986,Z4278,Z7607,Z986⟩,⟨(R Z1814 u103 103),Z4836,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2588 49),(R Z5577 u120 120),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3318,(R Z6495 u92 92),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3578,(R (R Z6730 u64 64) u68 68),(R u1 Z39 1)⟩,⟨(R u88 Z1244 88),Z4449,(R u88 Z1244 88),(R u88 Z1244 88)⟩,⟨(R u39 Z2036 39),Z5345,(R u39 Z2036 39),(R u39 Z2036 39)⟩,⟨Z2794,Z5736,Z2794,Z2794⟩⟩,⟨⟨(R u15 Z308 15),Z3769,(R (R Z6991 u64 64) u92 92),(R u15 Z308 15)⟩,⟨Z1415,(R Z4576 u120 120),Z1415,Z1415⟩,⟨(R u108 (R u76 Z2284 76) 108),Z5433,(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨Z2992,(R Z5869 u120 120),Z2992,Z2992⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z3997,(R Z7354 u75 75),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1580 93),Z4730,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2497 49),Z5512,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R Z6190 u74 74) u92 92),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R u88 Z1016 88),Z4317,(R Z7697 u92 92),(R u88 Z1016 88)⟩,⟨(R Z1843 u44 44),Z4854,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨Z2633,Z5602,Z2633,Z2633⟩,⟨Z3351,(R (R Z6531 u64 64) u92 92),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3619,(R Z6798 u68 68),(R u1 Z100 1)⟩,⟨(R u93 Z1292 93),Z4488,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2071,Z5367,Z2071,Z2071⟩,⟨(R Z2839 u103 103),Z5752,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z357,Z3827,Z7089,Z357⟩,⟨(R u29 Z1474 29),Z4620,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2321 109),Z5451,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3016,(R Z5996 u68 68),Z3016,Z3016⟩⟩,⟨⟨Z920,Z4029,Z7493,Z920⟩,⟨(R u88 Z1647 88),Z4801,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2518 113),Z5530,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3208,(R Z6260 u75 75),Z3208,Z3208⟩⟩,⟨⟨Z1112,Z4351,(R (R Z7732 u64 64) u92 92),Z1112⟩,⟨(R u109 Z1906 109),Z4873,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2663,Z5654,Z2663,Z2663⟩,⟨Z3420,(R Z6568 u64 64),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3672,(R (R Z6837 u68 68) u92 92),(R Z165 u12 12)⟩,⟨Z1333,Z4518,Z1333,Z1333⟩,⟨(R Z2157 u44 44),Z5385,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u113 Z2921 113),(R Z5798 u120 120),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3859,Z7147,(R u1 Z408 1)⟩,⟨(R u93 Z1496 93),(R Z4678 u120 120),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z5471,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3043,(R Z6036 u74 74),Z3043,Z3043⟩⟩,⟨⟨Z957,Z4046,Z7542,Z957⟩,⟨Z1736,Z4819,Z1736,Z1736⟩,⟨(R u113 Z2550 113),Z5552,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3291,(R Z6399 u64 64),Z3291,Z3291⟩⟩,⟨⟨Z1148,Z4378,Z7771,Z1148⟩,⟨Z1956,Z4896,Z1956,Z1956⟩,⟨Z2734,(R Z5676 u120 120),Z2734,Z2734⟩,⟨Z3467,Z6612,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3533,(R Z6686 u64 64),(R u65 Z25 65)⟩,⟨Z1187,Z4424,Z7835,Z1187⟩,⟨(R u39 Z1993 39),Z5328,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨Z2780,Z5716,Z2780,Z2780⟩⟩,⟨⟨Z270,Z3739,(R Z6872 u68 68),Z270⟩,⟨Z1383,Z4547,Z1383,Z1383⟩,⟨(R u108 Z2270 108),Z5420,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z2973,Z5855,Z2973,Z2973⟩⟩,⟨⟨(R u15 Z741 15),Z3930,(R Z7324 u75 75),(R u15 Z741 15)⟩,⟨(R u93 Z1535 93),Z4707,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u108 Z2472 108),Z5500,(R u108 Z2472 108),(R u108 Z2472 108)⟩,⟨(R u108 Z3081 108),Z6136,(R u108 Z3081 108),(R u108 Z3081 108)⟩⟩,⟨⟨Z992,Z4294,(R Z7611 u64 64),Z992⟩,⟨Z1819,Z4840,Z1819,Z1819⟩,⟨(R u113 Z2602 113),(R Z5581 u120 120),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3323,(R Z6502 u92 92),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3586,(R Z6742 u68 68),(R u1 Z43 1)⟩,⟨(R (R u88 Z1251 88) u120 120),(R Z4454 u120 120),(R (R u88 Z1251 88) u120 120),(R (R u88 Z1251 88) u120 120)⟩,⟨(R u39 Z2040 39),Z5353,(R u39 Z2040 39),(R u39 Z2040 39)⟩,⟨Z2802,Z5740,Z2802,Z2802⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z3793,Z7013,(R u39 (R u15 Z315 15) 39)⟩,⟨Z1422,Z4588,Z1422,Z1422⟩,⟨(R u108 Z2289 108),Z5438,(R u108 Z2289 108),(R u108 Z2289 108)⟩,⟨Z2997,(R Z5956 u68 68),Z2997,Z2997⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4007,(R Z7365 u75 75),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1592 93),Z4787,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2506 113),(R Z5517 u120 120),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6204 u74 74),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R (R Z1039 u68 68) u92 92),Z4325,(R Z7707 u92 92),(R (R Z1039 u68 68) u92 92)⟩,⟨Z1847,Z4858,Z1847,Z1847⟩,⟨Z2642,Z5606,Z2642,Z2642⟩,⟨Z3359,Z6538,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3635,(R (R Z6807 u68 68) u92 92),(R u1 Z104 1)⟩,⟨Z1309,Z4496,Z1309,Z1309⟩,⟨(R (R Z2080 u103 103) u120 120),Z5371,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨Z2852,Z5769,Z2852,Z2852⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3832,Z7099,(R (R Z377 u16 16) u24 24)⟩,⟨(R u93 Z1484 93),Z4654,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2325 109),Z5455,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3025,(R Z6006 u68 68),Z3025,Z3025⟩⟩,⟨⟨Z928,(R Z4033 u120 120),(R Z7513 u92 92),Z928⟩,⟨(R u49 (R u1 Z1675 1) 49),Z4806,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2522,Z5535,Z2522,Z2522⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z6276 u75 75),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R Z1118 u24 24),Z4358,(R Z7740 u64 64),(R Z1118 u24 24)⟩,⟨Z1936,Z4884,Z1936,Z1936⟩,⟨(R Z2675 u120 120),(R Z5659 u120 120),(R Z2675 u120 120),(R Z2675 u120 120)⟩,⟨Z3430,Z6580,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3680,(R Z6842 u68 68),(R u1 Z195 1)⟩,⟨(R Z1355 u92 92),Z4529,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u108 Z2165 108),Z5389,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u113 Z2934 113),Z5808,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u14 Z477 14),Z3866,Z7161,(R u14 Z477 14)⟩,⟨Z1500,Z4686,Z1500,Z1500⟩,⟨(R u109 Z2358 109),Z5476,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3048,Z6064,Z3048,Z3048⟩⟩,⟨⟨Z962,Z4254,Z7552,Z962⟩,⟨Z1760,Z4823,Z1760,Z1760⟩,⟨(R u113 Z2554 113),Z5556,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3297,Z6412,Z3297,Z3297⟩⟩,⟨⟨Z1165,Z4393,(R Z7775 u64 64),Z1165⟩,⟨Z1966,(R Z4900 u120 120),Z1966,Z1966⟩,⟨Z2742,Z5696,Z2742,Z2742⟩,⟨Z3495,(R Z6626 u64 64),Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3505,Z6660,(R u1 Z7 1)⟩,⟨(R Z1171 u24 24),Z4403,(R Z7796 u64 64),(R Z1171 u24 24)⟩,⟨Z1973,Z5315,Z1973,Z1973⟩,⟨Z2748,(R Z5702 u120 120),Z2748,Z2748⟩⟩,⟨⟨Z247,Z3708,(R Z6848 u68 68),Z247⟩,⟨Z1360,Z4536,Z1360,Z1360⟩,⟨Z2189,Z5405,Z2189,Z2189⟩,⟨Z2950,(R Z5813 u120 120),Z2950,Z2950⟩⟩,⟨⟨(R u15 Z529 15),Z3876,(R Z7207 u74 74),(R u15 Z529 15)⟩,⟨(R u29 Z1505 29),(R Z4694 u120 120),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2411 109),Z5489,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3054,Z6082,Z3054,Z3054⟩⟩,⟨⟨Z972,Z4262,(R Z7563 u64 64),Z972⟩,⟨(R u39 Z1770 39),Z4828,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨Z2575,Z5570,Z2575,Z2575⟩,⟨Z3309,Z6430,Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3542,(R Z6700 u64 64),(R u65 Z30 65)⟩,⟨(R u88 Z1230 88),Z4432,Z7846,(R u88 Z1230 88)⟩,⟨(R (R u39 Z2002 39) u47 47),(R Z5336 u120 120),(R (R u39 Z2002 39) u47 47),(R (R u39 Z2002 39) u47 47)⟩,⟨Z2785,Z5722,Z2785,Z2785⟩⟩,⟨⟨(R Z297 u78 78),Z3760,Z6887,(R Z297 u78 78)⟩,⟨(R (R Z1407 u75 75) u92 92),Z4552,(R (R Z1407 u75 75) u92 92),(R (R Z1407 u75 75) u92 92)⟩,⟨(R u108 Z2276 108),Z5426,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z2984,Z5862,Z2984,Z2984⟩⟩,⟨⟨(R (R u15 (R Z750 u13 13) 15) u47 47),Z3989,(R Z7330 u75 75),(R (R u15 (R Z750 u13 13) 15) u47 47)⟩,⟨(R u29 Z1557 29),(R Z4716 u120 120),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u108 (R u80 Z2479 80) 108),(R Z5505 u120 120),(R u108 (R u80 Z2479 80) 108),(R u108 (R u80 Z2479 80) 108)⟩,⟨(R u108 Z3090 108),Z6150,(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨Z1003,Z4306,(R Z7629 u64 64),Z1003⟩,⟨Z1828,Z4846,Z1828,Z1828⟩,⟨(R u113 Z2613 113),Z5586,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3328,(R Z6516 u92 92),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3596,(R (R (R Z6768 u68 68) u75 75) u92 92),(R u65 Z71 65)⟩,⟨(R u29 Z1261 29),Z4467,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2046,(R Z5359 u120 120),Z2046,Z2046⟩,⟨Z2828,Z5745,Z2828,Z2828⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z3800,(R Z7055 u75 75),(R (R Z348 u79 79) u103 103)⟩,⟨(R Z1434 u12 12),Z4603,(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨(R u109 Z2313 109),Z5443,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3005,(R Z5974 u68 68),Z3005,Z3005⟩⟩,⟨⟨Z895,Z4013,(R Z7371 u75 75),Z895⟩,⟨(R (R Z1629 u16 16) u64 64),Z4794,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2511 113),Z5522,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3182 u64 64),(R Z6224 u74 74),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u93 Z1077 93),Z4336,(R Z7719 u92 92),(R u93 Z1077 93)⟩,⟨Z1856,Z4865,Z1856,Z1856⟩,⟨Z2648,Z5633,Z2648,Z2648⟩,⟨Z3393,Z6552,Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z148,Z3644,(R (R Z6817 u64 64) u68 68),Z148⟩,⟨Z1321,Z4508,Z1321,Z1321⟩,⟨Z2107,Z5377,Z2107,Z2107⟩,⟨(R (R Z2866 u24 24) u64 64),Z5781,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z383,Z3848,(R Z7125 u92 92),Z383⟩,⟨(R u93 Z1489 93),Z4663,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2331 45),Z5461,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3032,(R Z6016 u68 68),Z3032,Z3032⟩⟩,⟨⟨Z933,Z4039,(R (R Z7521 u64 64) u92 92),Z933⟩,⟨(R u113 (R u65 Z1704 65) 113),Z4811,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2527 49),Z5540,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3254,Z6350,Z3254,Z3254⟩⟩,⟨⟨(R u88 Z1132 88),Z4367,(R Z7747 u64 64),(R u88 Z1132 88)⟩,⟨Z1946,Z4889,Z1946,Z1946⟩,⟨(R Z2680 u120 120),Z5667,(R Z2680 u120 120),(R Z2680 u120 120)⟩,⟨Z3456,Z6596,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3521,(R Z6672 u64 64),(R u1 Z18 1)⟩,⟨(R u88 Z1175 88),(R Z4408 u120 120),Z7809,(R u88 Z1175 88)⟩,⟨(R u39 Z1980 39),Z5320,(R u39 Z1980 39),(R u39 Z1980 39)⟩,⟨Z2754,Z5708,Z2754,Z2754⟩⟩,⟨⟨(R u14 Z258 14),Z3719,(R (R Z6855 u64 64) u68 68),(R u14 Z258 14)⟩,⟨Z1369,(R Z4540 u120 120),Z1369,Z1369⟩,⟨(R (R Z2211 u44 44) u47 47),Z5411,(R (R Z2211 u44 44) u47 47),(R (R Z2211 u44 44) u47 47)⟩,⟨Z2959,Z5844,Z2959,Z2959⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z3880,(R Z7285 u74 74),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1509 29),Z4699,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R (R Z2456 u44 44) u47 47) u64 64),Z5493,(R (R (R Z2456 u44 44) u47 47) u64 64),(R (R (R Z2456 u44 44) u47 47) u64 64)⟩,⟨(R (R Z3073 u44 44) u64 64),(R Z6098 u64 64),(R (R Z3073 u44 44) u64 64),(R (R Z3073 u44 44) u64 64)⟩⟩,⟨⟨Z983,Z4273,(R (R Z7587 u64 64) u92 92),Z983⟩,⟨Z1789,Z4833,Z1789,Z1789⟩,⟨(R u49 Z2579 49),Z5574,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨(R Z3315 u120 120),Z6444,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3570,(R Z6711 u64 64),(R u1 Z36 1)⟩,⟨(R u88 Z1238 88),Z4444,(R Z7852 u64 64),(R u88 Z1238 88)⟩,⟨(R u39 Z2033 39),Z5341,(R u39 Z2033 39),(R u39 Z2033 39)⟩,⟨(R u39 Z2790 39),Z5733,(R u39 Z2790 39),(R u39 Z2790 39)⟩⟩,⟨⟨(R u15 Z302 15),Z3764,Z6951,(R u15 Z302 15)⟩,⟨(R (R Z1411 u75 75) u92 92),Z4569,(R (R Z1411 u75 75) u92 92),(R (R Z1411 u75 75) u92 92)⟩,⟨(R u108 Z2280 108),Z5430,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z2989,Z5866,Z2989,Z2989⟩⟩,⟨⟨(R u80 Z823 80),Z3994,(R (R Z7345 u75 75) u92 92),(R u80 Z823 80)⟩,⟨(R u29 (R u15 Z1567 15) 29),Z4726,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u49 Z2492 49),Z5509,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3105,(R Z6168 u64 64),Z3105,Z3105⟩⟩,⟨⟨(R Z1010 u24 24),Z4312,(R Z7689 u92 92),(R Z1010 u24 24)⟩,⟨Z1837,Z4850,Z1837,Z1837⟩,⟨(R u113 Z2617 113),Z5595,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3337,(R Z6524 u92 92),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3616,(R (R Z6773 u68 68) u75 75),(R u1 Z91 1)⟩,⟨(R u93 Z1281 93),Z4475,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2050,Z5363,Z2050,Z2050⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z5749 u120 120),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z3818,(R (R Z7067 u64 64) u75 75),(R (R Z352 u79 79) u103 103)⟩,⟨(R u29 Z1470 29),Z4612,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2318 109),Z5448,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3009,(R (R Z5987 u68 68) u92 92),Z3009,Z3009⟩⟩,⟨⟨Z906,Z4024,(R (R Z7387 u64 64) u75 75),Z906⟩,⟨(R u88 (R u80 Z1640 80) 88),Z4798,(R u88 (R u80 Z1640 80) 88),(R u88 (R u80 Z1640 80) 88)⟩,⟨(R u113 Z2515 113),Z5527,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3205,(R Z6244 u75 75),Z3205,Z3205⟩⟩,⟨⟨Z1095,Z4345,(R (R Z7726 u64 64) u92 92),Z1095⟩,⟨Z1871,Z4870,Z1871,Z1871⟩,⟨Z2652,Z5645,Z2652,Z2652⟩,⟨Z3412,Z6564,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3652,(R (R Z6833 u68 68) u92 92),(R Z162 u12 12)⟩,⟨Z1328,Z4515,Z1328,Z1328⟩,⟨Z2136,Z5381,Z2136,Z2136⟩,⟨(R u49 Z2907 49),Z5786,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u80 Z394 80),Z3854,(R Z7136 u64 64),(R u80 Z394 80)⟩,⟨(R u93 Z1493 93),Z4673,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2335 45),Z5468,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3037,(R (R Z6027 u64 64) u68 68),Z3037,Z3037⟩⟩,⟨⟨Z945,Z4043,Z7533,Z945⟩,⟨Z1729,Z4815,Z1729,Z1729⟩,⟨(R u49 Z2531 49),(R Z5547 u120 120),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3260,Z6384,Z3260,Z3260⟩⟩,⟨⟨(R u88 Z1137 88),Z4374,(R Z7765 u64 64),(R u88 Z1137 88)⟩,⟨Z1950,Z4893,Z1950,Z1950⟩,⟨(R u113 Z2714 113),Z5671,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3463,Z6606,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3528,Z6682,(R u65 Z22 65)⟩,⟨(R u88 Z1181 88),Z4418,(R Z7814 u64 64),(R u88 Z1181 88)⟩,⟨(R u39 Z1987 39),Z5325,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨Z2769,(R Z5713 u120 120),Z2769,Z2769⟩⟩,⟨⟨(R u14 Z264 14),Z3735,(R Z6860 u68 68),(R u14 Z264 14)⟩,⟨Z1380,Z4544,Z1380,Z1380⟩,⟨(R u108 Z2223 108),Z5415,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z2965,Z5851,Z2965,Z2965⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z3884,(R (R Z7321 u75 75) u92 92),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u93 Z1530 93),Z4704,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R (R (R (R Z2460 u16 16) u44 44) u47 47) u64 64),Z5497,(R (R (R (R Z2460 u16 16) u44 44) u47 47) u64 64),(R (R (R (R Z2460 u16 16) u44 44) u47 47) u64 64)⟩,⟨(R (R Z3078 u44 44) u64 64),Z6120,(R (R Z3078 u44 44) u64 64),(R (R Z3078 u44 44) u64 64)⟩⟩,⟨⟨Z988,Z4280,Z7608,Z988⟩,⟨Z1815,Z4837,Z1815,Z1815⟩,⟨(R u49 Z2589 49),Z5578,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3319,(R Z6496 u92 92),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3581,(R Z6734 u68 68),(R u1 Z40 1)⟩,⟨(R u88 Z1248 88),Z4450,(R u88 Z1248 88),(R u88 Z1248 88)⟩,⟨(R u39 Z2037 39),Z5347,(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R u39 Z2795 39),Z5737,(R u39 Z2795 39),(R u39 Z2795 39)⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z3771,(R Z7000 u64 64),(R u39 (R u15 Z309 15) 39)⟩,⟨Z1417,Z4579,Z1417,Z1417⟩,⟨(R u108 (R u76 Z2286 76) 108),Z5434,(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,⟨Z2993,(R Z5870 u120 120),Z2993,Z2993⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z3998,(R Z7356 u75 75),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1581 93),Z4784,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2500 49),Z5514,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R (R Z6192 u74 74) u92 92),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z1019,Z4318,(R Z7699 u92 92),Z1019⟩,⟨(R Z1844 u44 44),(R Z4855 u120 120),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2635,Z5603,Z2635,Z2635⟩,⟨Z3352,(R (R Z6532 u64 64) u92 92),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3620,(R Z6800 u68 68),(R u1 Z101 1)⟩,⟨(R u93 Z1293 93),Z4490,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R Z2077 u103 103) u120 120),Z5368,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨Z2841,Z5756,Z2841,Z2841⟩⟩,⟨⟨Z360,Z3829,Z7091,Z360⟩,⟨(R u29 Z1476 29),Z4651,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2322 109),Z5452,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3018,(R Z5998 u68 68),Z3018,Z3018⟩⟩,⟨⟨Z924,Z4030,Z7495,Z924⟩,⟨(R u88 (R u80 Z1652 80) 88),Z4802,(R u88 (R u80 Z1652 80) 88),(R u88 (R u80 Z1652 80) 88)⟩,⟨(R u113 Z2519 113),Z5531,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3209,(R Z6264 u75 75),Z3209,Z3209⟩⟩,⟨⟨Z1114,Z4352,Z7733,Z1114⟩,⟨(R Z1920 u103 103),Z4874,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2669,Z5656,Z2669,Z2669⟩,⟨Z3424,Z6570,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3675,(R (R (R Z6838 u64 64) u68 68) u92 92),(R Z166 u12 12)⟩,⟨Z1342,Z4520,Z1342,Z1342⟩,⟨(R Z2158 u44 44),(R Z5386 u120 120),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u113 Z2927 113),Z5802,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u14 Z465 14),Z3860,Z7148,(R u14 Z465 14)⟩,⟨(R u93 Z1497 93),(R Z4680 u120 120),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z5472,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3044,(R Z6040 u75 75),Z3044,Z3044⟩⟩,⟨⟨Z958,Z4047,Z7543,Z958⟩,⟨Z1737,Z4820,Z1737,Z1737⟩,⟨(R u113 Z2551 113),Z5553,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3293,(R Z6400 u64 64),Z3293,Z3293⟩⟩,⟨⟨Z1160,Z4380,Z7772,Z1160⟩,⟨Z1961,Z4897,Z1961,Z1961⟩,⟨Z2736,Z5688,Z2736,Z2736⟩,⟨Z3488,Z6616,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3536,(R Z6688 u64 64),(R u65 Z26 65)⟩,⟨Z1193,Z4425,(R Z7839 u64 64),Z1193⟩,⟨(R u39 Z1996 39),Z5329,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R Z2781 u120 120),Z5718,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z289,Z3741,(R (R Z6873 u64 64) u68 68),Z289⟩,⟨Z1384,Z4548,Z1384,Z1384⟩,⟨(R u108 Z2271 108),Z5421,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z2976,Z5856,Z2976,Z2976⟩⟩,⟨⟨(R (R u15 (R Z745 u13 13) 15) u16 16),Z3946,(R Z7326 u75 75),(R (R u15 (R Z745 u13 13) 15) u16 16)⟩,⟨Z1553,Z4708,Z1553,Z1553⟩,⟨(R u108 Z2473 108),Z5501,(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3083,Z6138,Z3083,Z3083⟩⟩,⟨⟨Z993,Z4295,Z7618,Z993⟩,⟨Z1821,Z4842,Z1821,Z1821⟩,⟨(R u113 Z2603 113),(R Z5582 u120 120),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3324,(R Z6504 u92 92),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3589,(R Z6744 u68 68),(R u1 Z44 1)⟩,⟨(R (R u88 Z1252 88) u120 120),(R Z4456 u120 120),(R (R u88 Z1252 88) u120 120),(R (R u88 Z1252 88) u120 120)⟩,⟨Z2041,Z5354,Z2041,Z2041⟩,⟨(R u39 Z2803 39),Z5741,(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨(R u15 Z317 15),Z3794,(R Z7015 u64 64),(R u15 Z317 15)⟩,⟨Z1424,Z4596,Z1424,Z1424⟩,⟨(R u45 Z2298 45),(R Z5439 u120 120),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2999,(R Z5958 u68 68),Z2999,Z2999⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4008,(R Z7366 u75 75),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1594 93),Z4789,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2507 113),Z5518,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6212 u74 74),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z1042,Z4326,(R Z7708 u92 92),Z1042⟩,⟨(R u108 Z1849 108),Z4859,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2644,Z5607,Z2644,Z2644⟩,⟨Z3361,Z6540,Z3361,Z3361⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3637,(R Z6809 u68 68),(R u65 Z126 65)⟩,⟨Z1310,(R Z4498 u120 120),Z1310,Z1310⟩,⟨(R (R Z2081 u103 103) u120 120),Z5372,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R Z2861 u64 64),(R Z5770 u120 120),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3835,Z7103,(R (R Z378 u16 16) u24 24)⟩,⟨(R u93 Z1485 93),Z4655,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2326 109),Z5457,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3026,(R Z6008 u68 68),Z3026,Z3026⟩⟩,⟨⟨Z929,(R Z4034 u120 120),(R Z7514 u92 92),Z929⟩,⟨(R u49 (R u1 Z1678 1) 49),Z4807,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2523 49),Z5536,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R Z3237 u47 47),(R Z6280 u75 75),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R Z1119 u24 24),Z4360,Z7742,(R Z1119 u24 24)⟩,⟨Z1937,(R Z4885 u120 120),Z1937,Z1937⟩,⟨(R Z2676 u120 120),Z5660,(R Z2676 u120 120),(R Z2676 u120 120)⟩,⟨Z3451,Z6582,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3684,(R Z6844 u68 68),(R u1 Z200 1)⟩,⟨(R (R Z1356 u74 74) u92 92),Z4531,(R (R Z1356 u74 74) u92 92),(R (R Z1356 u74 74) u92 92)⟩,⟨(R u108 Z2173 108),Z5398,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z2942,Z5809,Z2942,Z2942⟩⟩,⟨⟨(R u14 Z478 14),Z3868,(R Z7162 u64 64),(R u14 Z478 14)⟩,⟨(R u29 Z1501 29),Z4688,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2360 109),(R Z5477 u120 120),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3049,Z6068,Z3049,Z3049⟩⟩,⟨⟨Z967,Z4256,(R Z7556 u64 64),Z967⟩,⟨Z1761,Z4824,Z1761,Z1761⟩,⟨(R u113 Z2555 113),Z5558,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3300,Z6416,Z3300,Z3300⟩⟩,⟨⟨Z1166,Z4396,Z7785,Z1166⟩,⟨Z1967,Z4901,Z1967,Z1967⟩,⟨Z2743,(R Z5698 u120 120),Z2743,Z2743⟩,⟨Z3496,(R Z6628 u64 64),Z3496,Z3496⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3506,Z6664,(R u1 Z10 1)⟩,⟨(R Z1172 u24 24),Z4404,Z7803,(R Z1172 u24 24)⟩,⟨Z1974,Z5316,Z1974,Z1974⟩,⟨Z2749,(R Z5703 u120 120),Z2749,Z2749⟩⟩,⟨⟨(R u14 Z249 14),Z3710,(R Z6850 u68 68),(R u14 Z249 14)⟩,⟨Z1362,(R Z4537 u120 120),Z1362,Z1362⟩,⟨Z2205,(R Z5408 u120 120),Z2205,Z2205⟩,⟨Z2952,Z5815,Z2952,Z2952⟩⟩,⟨⟨(R u15 Z530 15),Z3877,(R (R Z7214 u64 64) u74 74),(R u15 Z530 15)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R Z4695 u120 120),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u109 Z2420 109),(R Z5490 u120 120),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3056,Z6084,Z3056,Z3056⟩⟩,⟨⟨Z979,Z4264,(R Z7580 u92 92),Z979⟩,⟨(R u39 Z1782 39),Z4829,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u49 Z2576 49),Z5571,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨(R Z3311 u120 120),Z6432,(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3559,Z6704,(R u65 Z32 65)⟩,⟨(R u88 Z1232 88),Z4436,(R Z7847 u64 64),(R u88 Z1232 88)⟩,⟨Z2030,Z5337,Z2030,Z2030⟩,⟨(R Z2786 u120 120),Z5723,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R Z298 u78 78),Z3761,Z6895,(R Z298 u78 78)⟩,⟨(R Z1408 u92 92),Z4556,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u108 (R u76 Z2277 76) 108),(R Z5427 u120 120),(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,⟨Z2985,(R Z5863 u120 120),Z2985,Z2985⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),Z3990,(R (R Z7331 u64 64) u75 75),(R u80 (R u76 Z820 76) 80)⟩,⟨(R u29 Z1564 29),(R Z4718 u120 120),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u108 (R u80 Z2480 80) 108),Z5506,(R u108 (R u80 Z2480 80) 108),(R u108 (R u80 Z2480 80) 108)⟩,⟨(R u108 Z3092 108),Z6152,(R u108 Z3092 108),(R u108 Z3092 108)⟩⟩,⟨⟨Z1004,Z4308,(R Z7631 u64 64),Z1004⟩,⟨Z1830,Z4847,Z1830,Z1830⟩,⟨(R u113 Z2614 113),Z5587,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3331,(R Z6518 u92 92),Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z88,Z3613,(R (R Z6769 u68 68) u75 75),Z88⟩,⟨(R u29 Z1266 29),Z4469,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2047,Z5360,Z2047,Z2047⟩,⟨Z2831,Z5746,Z2831,Z2831⟩⟩,⟨⟨(R Z349 u103 103),Z3810,(R Z7058 u75 75),(R Z349 u103 103)⟩,⟨(R Z1437 u12 12),Z4604,(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u109 Z2315 109),Z5444,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3006,(R Z5978 u68 68),Z3006,Z3006⟩⟩,⟨⟨Z897,Z4016,(R Z7374 u75 75),Z897⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z4795 u120 120),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2512 113),Z5523,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3183,(R Z6228 u74 74),Z3183,Z3183⟩⟩,⟨⟨(R u93 Z1082 93),Z4341,(R (R Z7722 u64 64) u92 92),(R u93 Z1082 93)⟩,⟨(R u108 Z1858 108),Z4866,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2649,Z5638,Z2649,Z2649⟩,⟨Z3395,Z6556,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z151,Z3647,(R (R Z6829 u68 68) u92 92),Z151⟩,⟨Z1322,Z4510,Z1322,Z1322⟩,⟨(R u109 Z2115 109),(R Z5378 u120 120),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2893,Z5782,Z2893,Z2893⟩⟩,⟨⟨(R u88 (R u80 Z387 80) 88),Z3849,(R (R Z7127 u64 64) u92 92),(R u88 (R u80 Z387 80) 88)⟩,⟨(R u93 Z1490 93),Z4666,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2332 45),Z5462,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3033,(R Z6020 u68 68),Z3033,Z3033⟩⟩,⟨⟨Z934,Z4040,Z7523,Z934⟩,⟨(R u113 (R u65 Z1705 65) 113),Z4812,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2528 49),Z5541,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3255,(R Z6358 u92 92),Z3255,Z3255⟩⟩,⟨⟨(R u88 Z1133 88),Z4368,Z7757,(R u88 Z1133 88)⟩,⟨Z1947,(R Z4890 u120 120),Z1947,Z1947⟩,⟨(R u49 Z2682 49),(R Z5668 u120 120),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3458,(R Z6598 u64 64),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3524,Z6674,(R u65 Z19 65)⟩,⟨(R u88 Z1178 88),Z4412,Z7810,(R u88 Z1178 88)⟩,⟨(R u39 Z1981 39),Z5321,(R u39 Z1981 39),(R u39 Z1981 39)⟩,⟨Z2755,Z5710,Z2755,Z2755⟩⟩,⟨⟨(R u14 Z261 14),Z3722,(R Z6857 u68 68),(R u14 Z261 14)⟩,⟨Z1370,Z4541,Z1370,Z1370⟩,⟨(R (R Z2212 u44 44) u47 47),(R Z5412 u120 120),(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨Z2961,Z5845,Z2961,Z2961⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z3881,(R (R Z7286 u64 64) u74 74),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z4700,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R (R (R Z2457 u16 16) u44 44) u47 47),Z5494,(R (R (R Z2457 u16 16) u44 44) u47 47),(R (R (R Z2457 u16 16) u44 44) u47 47)⟩,⟨(R Z3074 u64 64),(R Z6100 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z984,Z4276,Z7589,Z984⟩,⟨(R Z1812 u103 103),(R Z4834 u120 120),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2586 49),Z5575,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨(R Z3316 u120 120),(R Z6446 u64 64),(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3572,(R Z6712 u64 64),(R u1 Z37 1)⟩,⟨(R u88 Z1239 88),Z4447,(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨(R u39 Z2034 39),Z5342,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨Z2792,(R Z5734 u120 120),Z2792,Z2792⟩⟩,⟨⟨(R u15 Z305 15),Z3765,(R Z6958 u64 64),(R u15 Z305 15)⟩,⟨(R Z1412 u75 75),Z4571,(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨(R u108 (R u76 Z2281 76) 108),Z5431,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨Z2990,Z5867,Z2990,Z2990⟩⟩,⟨⟨(R u80 (R (R Z827 u78 78) u79 79) 80),Z3995,(R (R (R Z7352 u64 64) u75 75) u92 92),(R u80 (R (R Z827 u78 78) u79 79) 80)⟩,⟨(R u29 Z1568 29),Z4727,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2493 49),Z5510,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z6172 u74 74) u75 75),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z1011 u24 24),Z4313,(R Z7691 u92 92),(R Z1011 u24 24)⟩,⟨(R Z1839 u44 44),Z4852,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2626,Z5598,Z2626,Z2626⟩,⟨Z3339,(R Z6528 u92 92),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3617,(R Z6793 u68 68),(R u1 Z92 1)⟩,⟨(R u93 Z1286 93),Z4476,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2067,Z5364,Z2067,Z2067⟩,⟨(R (R Z2837 u103 103) u120 120),Z5750,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨Z353,Z3823,(R Z7084 u92 92),Z353⟩,⟨(R u29 Z1472 29),Z4614,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2319 109),Z5449,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3011,(R (R Z5988 u68 68) u92 92),Z3011,Z3011⟩⟩,⟨⟨Z907,Z4025,(R Z7390 u75 75),Z907⟩,⟨(R u88 Z1641 88),Z4799,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u113 Z2516 113),(R Z5528 u120 120),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3206,(R (R Z6252 u75 75) u92 92),Z3206,Z3206⟩⟩,⟨⟨Z1101,Z4349,(R (R Z7729 u64 64) u92 92),Z1101⟩,⟨(R u45 (R u39 Z1873 39) 45),Z4871,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2653,Z5646,Z2653,Z2653⟩,⟨Z3413,(R Z6566 u64 64),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3654,(R (R Z6834 u68 68) u92 92),(R Z163 u12 12)⟩,⟨Z1329,Z4516,Z1329,Z1329⟩,⟨Z2145,Z5383,Z2145,Z2145⟩,⟨(R u49 Z2908 49),Z5787,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u88 Z395 88),Z3855,Z7137,(R u88 Z395 88)⟩,⟨(R u93 Z1494 93),Z4675,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R Z5469 u120 120),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3038,(R (R Z6028 u64 64) u68 68),Z3038,Z3038⟩⟩,⟨⟨Z953,Z4044,Z7540,Z953⟩,⟨Z1730,Z4816,Z1730,Z1730⟩,⟨(R u49 Z2532 49),Z5548,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3261,Z6388,Z3261,Z3261⟩⟩,⟨⟨Z1140,Z4376,(R Z7767 u64 64),Z1140⟩,⟨Z1951,(R Z4894 u120 120),Z1951,Z1951⟩,⟨(R u113 Z2720 113),Z5673,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3464,Z6608,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3530,Z6683,(R u65 Z23 65)⟩,⟨(R u88 Z1182 88),Z4419,(R Z7816 u64 64),(R u88 Z1182 88)⟩,⟨(R u39 Z1989 39),Z5326,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨Z2777,Z5714,Z2777,Z2777⟩⟩,⟨⟨(R u14 Z265 14),Z3737,(R Z6861 u68 68),(R u14 Z265 14)⟩,⟨Z1381,Z4545,Z1381,Z1381⟩,⟨(R Z2241 u75 75),Z5418,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z2968,(R Z5853 u120 120),Z2968,Z2968⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z3885,(R Z7322 u75 75),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u93 Z1531 93),Z4705,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u108 (R u80 Z2468 80) 108),Z5498,(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩,⟨Z3079,(R Z6126 u92 92),Z3079,Z3079⟩⟩,⟨⟨Z989,Z4288,Z7609,Z989⟩,⟨(R Z1817 u103 103),Z4838,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2590 49),Z5579,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3320,(R Z6499 u92 92),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3582,(R (R Z6737 u68 68) u92 92),(R u1 Z41 1)⟩,⟨(R (R u88 Z1249 88) u120 120),Z4451,(R (R u88 Z1249 88) u120 120),(R (R u88 Z1249 88) u120 120)⟩,⟨(R u39 Z2038 39),(R Z5348 u120 120),(R u39 Z2038 39),(R u39 Z2038 39)⟩,⟨Z2796,Z5738,Z2796,Z2796⟩⟩,⟨⟨(R u39 Z310 39),Z3773,Z7001,(R u39 Z310 39)⟩,⟨Z1418,Z4580,Z1418,Z1418⟩,⟨(R u108 (R u76 Z2287 76) 108),Z5436,(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨Z2994,Z5935,Z2994,Z2994⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4002,(R Z7362 u75 75),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1583 93),Z4785,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2502 49),Z5515,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6196 u74 74),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u88 Z1022 88),Z4321,(R (R Z7704 u64 64) u92 92),(R u88 Z1022 88)⟩,⟨Z1845,Z4856,Z1845,Z1845⟩,⟨Z2639,(R Z5604 u120 120),Z2639,Z2639⟩,⟨Z3355,Z6534,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3632,(R Z6801 u68 68),(R u1 Z102 1)⟩,⟨Z1304,Z4491,Z1304,Z1304⟩,⟨(R Z2078 u103 103),(R Z5369 u120 120),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨Z2843,(R Z5757 u120 120),Z2843,Z2843⟩⟩,⟨⟨Z366,Z3830,(R Z7094 u64 64),Z366⟩,⟨(R u29 Z1477 29),Z4652,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2323 109),Z5453,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3021,(R Z5999 u68 68),Z3021,Z3021⟩⟩,⟨⟨Z926,Z4031,Z7496,Z926⟩,⟨Z1659,Z4803,Z1659,Z1659⟩,⟨(R u113 Z2520 113),Z5532,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3211,(R Z6272 u75 75),Z3211,Z3211⟩⟩,⟨⟨(R Z1116 u24 24),(R Z4354 u120 120),Z7735,(R Z1116 u24 24)⟩,⟨Z1924,Z4875,Z1924,Z1924⟩,⟨Z2670,Z5657,Z2670,Z2670⟩,⟨Z3427,Z6572,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3677,(R Z6839 u68 68),(R Z167 u12 12)⟩,⟨Z1351,Z4527,Z1351,Z1351⟩,⟨(R Z2159 u44 44),Z5387,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u113 Z2928 113),(R Z5803 u120 120),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u14 Z466 14),Z3861,Z7150,(R u14 Z466 14)⟩,⟨(R u93 Z1498 93),Z4682,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2356 109),Z5474,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3046,(R Z6058 u92 92),Z3046,Z3046⟩⟩,⟨⟨Z959,Z4048,Z7544,Z959⟩,⟨Z1749,Z4821,Z1749,Z1749⟩,⟨(R u113 Z2552 113),Z5554,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3294,(R Z6406 u92 92),Z3294,Z3294⟩⟩,⟨⟨Z1161,Z4384,Z7773,Z1161⟩,⟨Z1962,(R Z4898 u120 120),Z1962,Z1962⟩,⟨Z2737,Z5693,Z2737,Z2737⟩,⟨Z3489,Z6620,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3538,Z6692,(R u65 Z27 65)⟩,⟨Z1200,Z4427,(R Z7841 u64 64),Z1200⟩,⟨(R (R u39 Z1998 39) u47 47),Z5330,(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,⟨(R Z2782 u120 120),Z5719,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R Z294 u78 78),Z3756,(R Z6876 u68 68),(R Z294 u78 78)⟩,⟨Z1385,Z4549,Z1385,Z1385⟩,⟨(R u108 (R u76 Z2272 76) 108),Z5422,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨Z2978,(R Z5857 u120 120),Z2978,Z2978⟩⟩,⟨⟨(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47),Z3954,(R Z7327 u75 75),(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47)⟩,⟨(R u29 Z1554 29),(R Z4710 u120 120),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u108 (R u80 Z2474 80) 108),Z5502,(R u108 (R u80 Z2474 80) 108),(R u108 (R u80 Z2474 80) 108)⟩,⟨(R u108 Z3084 108),Z6140,(R u108 Z3084 108),(R u108 Z3084 108)⟩⟩,⟨⟨Z997,Z4296,(R Z7622 u64 64),Z997⟩,⟨Z1822,Z4843,Z1822,Z1822⟩,⟨(R u113 Z2604 113),(R Z5583 u120 120),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3325,(R Z6510 u92 92),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3591,(R (R Z6747 u64 64) u68 68),(R u1 Z45 1)⟩,⟨(R (R u88 Z1253 88) u120 120),Z4458,(R (R u88 Z1253 88) u120 120),(R (R u88 Z1253 88) u120 120)⟩,⟨Z2042,Z5356,Z2042,Z2042⟩,⟨Z2805,Z5742,Z2805,Z2805⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),Z3795,(R Z7026 u64 64),(R u39 (R u15 Z318 15) 39)⟩,⟨Z1426,Z4600,Z1426,Z1426⟩,⟨(R u45 Z2299 45),Z5440,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3000,(R Z5960 u68 68),Z3000,Z3000⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4009,(R Z7367 u75 75),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1606,Z4790,Z1606,Z1606⟩,⟨(R u113 Z2508 113),Z5519,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3158,(R Z6214 u74 74),Z3158,Z3158⟩⟩,⟨⟨(R u29 Z1044 29),Z4328,(R Z7709 u92 92),(R u29 Z1044 29)⟩,⟨Z1850,Z4861,Z1850,Z1850⟩,⟨Z2645,Z5611,Z2645,Z2645⟩,⟨Z3372,Z6546,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3639,(R Z6810 u68 68),(R u65 Z127 65)⟩,⟨Z1311,(R Z4500 u120 120),Z1311,Z1311⟩,⟨(R Z2082 u120 120),Z5373,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R (R Z2862 u24 24) u64 64),Z5774,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3842,(R Z7106 u64 64),(R (R Z379 u16 16) u24 24)⟩,⟨(R u93 Z1486 93),Z4656,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2328 109),Z5458,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3029,(R Z6010 u68 68),Z3029,Z3029⟩⟩,⟨⟨Z930,(R Z4035 u120 120),(R Z7516 u92 92),Z930⟩,⟨(R u49 (R u1 Z1679 1) 49),Z4808,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2524 49),Z5537,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3242,(R Z6284 u75 75),Z3242,Z3242⟩⟩,⟨⟨(R Z1121 u24 24),Z4362,Z7743,(R Z1121 u24 24)⟩,⟨Z1940,Z4886,Z1940,Z1940⟩,⟨(R Z2677 u120 120),Z5661,(R Z2677 u120 120),(R Z2677 u120 120)⟩,⟨Z3452,Z6584,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3686,(R Z6845 u68 68),(R u1 Z206 1)⟩,⟨(R (R Z1357 u74 74) u92 92),Z4532,(R (R Z1357 u74 74) u92 92),(R (R Z1357 u74 74) u92 92)⟩,⟨(R u108 Z2174 108),(R Z5399 u120 120),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z2946,Z5810,Z2946,Z2946⟩⟩,⟨⟨(R Z483 u12 12),Z3873,Z7165,(R Z483 u12 12)⟩,⟨(R u29 Z1502 29),Z4690,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2361 109),Z5478,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3050,Z6070,Z3050,Z3050⟩⟩,⟨⟨Z969,Z4257,Z7558,Z969⟩,⟨Z1762,Z4825,Z1762,Z1762⟩,⟨(R u113 Z2556 113),Z5567,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3302,Z6420,Z3302,Z3302⟩⟩,⟨⟨Z1167,Z4397,(R Z7786 u64 64),Z1167⟩,⟨Z1969,Z4902,Z1969,Z1969⟩,⟨Z2745,Z5699,Z2745,Z2745⟩,⟨Z3498,Z6654,Z3498,Z3498⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36477 ok36477)
