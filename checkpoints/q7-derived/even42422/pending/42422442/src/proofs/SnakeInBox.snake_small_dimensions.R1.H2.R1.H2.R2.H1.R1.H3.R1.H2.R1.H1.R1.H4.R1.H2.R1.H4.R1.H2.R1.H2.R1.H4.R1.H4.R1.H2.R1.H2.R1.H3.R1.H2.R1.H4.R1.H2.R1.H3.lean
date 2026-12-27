import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1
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
private def s39603 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162407) (lf 1144050658485190732) (lf 57349)) (node (lf 103915460010125) (lf 954870334929666092) (lf 108856348950536) (lf 103915460010125)) (node (lf 130306155323589) (lf 9297969746852769595420) (lf 130306155323589) (lf 130306155323589)) (node (lf 136904835670185) (lf 8264961094718503436332) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 1946263563) (lf 3473755) (lf 138004547862536) (lf 1946263563)) (node (lf 134153036538034) (lf 1144013269854871604) (lf 7674737325460087685134) (lf 134153036538034)) (node (lf 1098999269653364932) (lf 6420241643651337650206) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 17248886993) (lf 7822284274044454305838) (lf 17248886993) (lf 17248886993))) (node (node (lf 10256632915856606773254) (lf 734173611149213724) (lf 17181925396) (lf 10256632915856606773254)) (node (lf 12953559197) (lf 954875276826345539) (lf 140750776483896) (lf 12953559197)) (node (lf 16980386013) (lf 1134993975838097438) (lf 16980386013) (lf 16980386013)) (node (lf 140204310421719) (lf 963869282075787316) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 8412526040113556504708) (lf 918821190502998046) (lf 1130533261996294212) (lf 8412526040113556504708)) (node (lf 56630687948871) (lf 139654620758083) (lf 56630687948871) (lf 56630687948871)) (node (lf 1597603) (lf 1116998271978962984) (lf 1597603) (lf 1597603)) (node (lf 141304359002337) (lf 9298059838636526469184) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 1335435) (lf 3178809) (lf 8265105231896812109908) (lf 1335435)) (node (lf 61026049777679) (lf 810743601377476654) (lf 114354578456584) (lf 61026049777679)) (node (lf 61028197556295) (lf 1116998271173656604) (lf 61028197556295) (lf 61028197556295)) (node (lf 68726792429613) (lf 1117002670293975084) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 112711552966797) (lf 3178857) (lf 747682759690207244) (lf 112711552966797)) (node (lf 104465887019174) (lf 136351656992822) (lf 1108015258624950292) (lf 104465887019174)) (node (lf 16711868629) (lf 7379481342685233922078) (lf 16711868629) (lf 16711868629)) (node (lf 9224480056519836713138) (lf 9298077843139431333934) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 85837127663780156267462668) (lf 819740898585133084) (lf 891802896575283236) (lf 85837127663780156267462668)) (node (lf 8523341879) (lf 117660831105102) (lf 9076734940747651481668) (lf 8523341879)) (node (lf 8523604047) (lf 6420241649148895789096) (lf 8523604047) (lf 8523604047)) (node (lf 141303956300009) (lf 1144050656874577972) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 6715398561535624495238) (lf 1134996726899245086) (lf 1130538759688732742) (lf 6715398561535624495238)) (node (lf 57729259986953) (lf 8264852999531353325596) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638241445) (lf 954855485617061928) (lf 15638241445) (lf 15638241445)) (node (lf 3187075) (lf 8265096213702441074752) (lf 3187075) (lf 3187075)))) (node (node (node (lf 78582687194285503361908741) (lf 3227973) (lf 9372081019704308629600) (lf 78582687194285503361908741)) (node (lf 532527) (lf 1008901980485607470) (lf 1107994367903711240) (lf 532527)) (node (lf 53331750395977) (lf 9371864809538799108124) (lf 53331750395977) (lf 53331750395977)) (node (lf 16980484269) (lf 8265096202707324796972) (lf 16980484269) (lf 16980484269))) (node (node (lf 783713206178758790) (lf 3342703) (lf 738675560569667598) (lf 783713206178758790)) (node (lf 516123) (lf 954868679756505152) (lf 936838887815708708) (lf 516123)) (node (lf 778333) (lf 7084369466302363254814) (lf 778333) (lf 778333)) (node (lf 139104933028021) (lf 1117015864567922734) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1581213) (lf 963856087936163868) (lf 891803996086911014) (lf 1581213)) (node (lf 1441187619047702584) (lf 136353670258772) (lf 9076861048134287851600) (lf 1441187619047702584)) (node (lf 15101321425) (lf 7379481348182792060968) (lf 15101321425) (lf 15101321425)) (node (lf 68727329366109) (lf 1117002670965063734) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 7046766629) (lf 918826693899681832) (lf 1130537662458789992) (lf 7046766629)) (node (lf 15638012101) (lf 9297915703657241051164) (lf 15638012101) (lf 15638012101)) (node (lf 7986798663) (lf 9371954888128416448552) (lf 7986798663) (lf 7986798663)) (node (lf 3178761) (lf 1117004871196311624) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11208351879) (lf 3408207) (lf 16844505096) (lf 11208351879)) (node (lf 1482805) (lf 98966985883700) (lf 936825693675880460) (lf 1482805)) (node (lf 14430134419) (lf 9298167905236374257692) (lf 14430134419) (lf 14430134419)) (node (lf 16040943791) (lf 7527082325669036064814) (lf 16040943791) (lf 16040943791))) (node (node (lf 3422724115) (lf 3416479) (lf 1071941932995690510) (lf 3422724115)) (node (lf 2056363) (lf 1144021520621748288) (lf 1098969576328593446) (lf 2056363)) (node (lf 1728667) (lf 9371810767442782191646) (lf 1728667) (lf 1728667)) (node (lf 69826975260727) (lf 864790089736650804) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 55528894275589) (lf 774708756708950046) (lf 138002668585016) (lf 55528894275589)) (node (lf 46734412128261) (lf 1135024766928781398) (lf 46734412128261) (lf 46734412128261)) (node (lf 942147) (lf 9297969753449839362088) (lf 942147) (lf 942147)) (node (lf 69826975227967) (lf 9298113876334496874550) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 90068884478223274941366282) (lf 1144006675268616232) (lf 140754334695542) (lf 90068884478223274941366282)) (node (lf 44535388872717) (lf 7084333436405832597532) (lf 44535388872717) (lf 44535388872717)) (node (lf 1621353597059760168) (lf 7084360466799689891884) (lf 1621353597059760168) (lf 1621353597059760168)) (node (lf 3440925) (lf 963882476215320652) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 548883) (lf 3326247) (lf 1135023662652096590) (lf 548883)) (node (lf 1062944631225090188) (lf 1008900885470511148) (lf 936838887815544840) (lf 1062944631225090188)) (node (lf 121509793800333) (lf 7822239228152575868956) (lf 121509793800333) (lf 121509793800333)) (node (lf 7315742763) (lf 7379562415175108132908) (lf 7315742763) (lf 7315742763))) (node (node (lf 5167489029) (lf 3375457) (lf 138005084798984) (lf 5167489029)) (node (lf 1499191) (lf 900827140072210486) (lf 9076861011850404134926) (lf 1499191)) (node (lf 65426781003799) (lf 7379472335485979164702) (lf 65426781003799) (lf 65426781003799)) (node (lf 140753462198480) (lf 9298023799943902789678) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 237595) (lf 756690503801831452) (lf 138002668584982) (lf 237595)) (node (lf 16980091061) (lf 1008918473160097859) (lf 140753058463800) (lf 16980091061)) (node (lf 16980353229) (lf 9298113863140357341214) (lf 16980353229) (lf 16980353229)) (node (lf 140204310323383) (lf 1144013269854961716) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 88859811120682653817520134) (lf 107212987547678) (lf 140750642249755) (lf 88859811120682653817520134)) (node (lf 98531217821732469624815622) (lf 1144052856904466556) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852597349) (lf 7822320299542938452008) (lf 7852597349) (lf 7852597349)) (node (lf 17249067233) (lf 7896125303430559924288) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 7158066364012550996100) (lf 3391803) (lf 9371954912317672259668) (lf 7158066364012550996100)) (node (lf 131403384938639) (lf 864786790463569966) (lf 891820483057057800) (lf 131403384938639)) (node (lf 100949364644900102929465414) (lf 900805692616146972) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13429788191944845393964) (lf 7822338316140471222316) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 918828892453707914) (lf 3309929) (lf 1130511268005314572) (lf 918828892453707914)) (node (lf 135252682399910) (lf 1144014371850010678) (lf 17180327958) (lf 135252682399910)) (node (lf 1761481) (lf 7895990176750040891422) (lf 1761481) (lf 1761481)) (node (lf 68727329300565) (lf 1008901980485697582) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 10551816850382935736334) (lf 878307490923020316) (lf 1130531060825522212) (lf 10551816850382935736334)) (node (lf 12953575607) (lf 16644595790) (lf 1153055658179723332) (lf 12953575607)) (node (lf 17114587351) (lf 7379472340983537303592) (lf 17114587351) (lf 17114587351)) (node (lf 17249018101) (lf 864791189248278582) (lf 17249018101) (lf 17249018101))) (node (node (lf 1384489) (lf 1144001175226966046) (lf 1044949473161969744) (lf 1384489)) (node (lf 57729796874249) (lf 6346436651858344083484) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443547845) (lf 1134999473396236328) (lf 16443547845) (lf 16443547845)) (node (lf 3260675) (lf 8265105220901695832128) (lf 3260675) (lf 3260675)))) (node (node (node (lf 107763146522757) (lf 3227975) (lf 16844546070) (lf 107763146522757)) (node (lf 532521) (lf 136352529498158) (lf 1098992666072973320) (lf 532521)) (node (lf 14027432137) (lf 136349911466012) (lf 14027432137) (lf 14027432137)) (node (lf 130307497500845) (lf 8265105209906579554348) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 95668115988614) (lf 3309941) (lf 85221681070094) (lf 95668115988614)) (node (lf 1548467) (lf 963877535526600768) (lf 7674737337554715590692) (lf 1548467)) (node (lf 104576584825608356753915930) (lf 8264961087021922041886) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 139104664461525) (lf 1144050656471924782) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 123158188507292) (lf 1008913529384468508) (lf 1044926383417786406) (lf 123158188507292)) (node (lf 1597507) (lf 1135023662652096579) (lf 1153056760107286632) (lf 1597507)) (node (lf 17248821469) (lf 8264925063722461151272) (lf 17248821469) (lf 17248821469)) (node (lf 14020088513050675216444) (lf 7822338321638029361206) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 3825541129) (lf 107213658636328) (lf 1130537662727225452) (lf 3825541129)) (node (lf 5302231115) (lf 6715389547731715719196) (lf 5302231115) (lf 5302231115)) (node (lf 16577798375) (lf 6641611587432091074604) (lf 16577798375) (lf 16577798375)) (node (lf 3457297) (lf 1008916274136858696) (lf 3457297) (lf 3457297)))) (node (node (node (lf 9740205152082650513412) (lf 3391829) (lf 137999849668616) (lf 9740205152082650513412)) (node (lf 64324987412501) (lf 963869282075574307) (lf 1153029266142167052) (lf 64324987412501)) (node (lf 64327135158341) (lf 9372080982320913285148) (lf 64327135158341) (lf 64327135158341)) (node (lf 140203773485231) (lf 1116991675311751214) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 46731190509587) (lf 3539325) (lf 140754333843470) (lf 46731190509587)) (node (lf 4362575925) (lf 963880284506996808) (lf 8560181054193896308774) (lf 4362575925)) (node (lf 1810525) (lf 1117002669354450974) (lf 1810525) (lf 1810525)) (node (lf 69826975031351) (lf 1116998272784269364) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 99517413531813) (lf 783715955963707422) (lf 138004682096696) (lf 99517413531813)) (node (lf 97926681115941660810297348) (lf 136354475016259) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990885) (lf 819747496393097256) (lf 1990885) (lf 1990885)) (node (lf 115457101795695841518534718) (lf 9371909859828724056118) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 11745452171) (lf 810742501865848876) (lf 1098955282677071880) (lf 11745452171)) (node (lf 100344827939109294114947140) (lf 7895990175650529263644) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1621353596925313064) (lf 7822230229749414133804) (lf 1621353596925313064) (lf 1621353596925313064)) (node (lf 3359007) (lf 8265096220299510841420) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1204357) (lf 3326251) (lf 1135024762163740750) (lf 1204357)) (node (lf 1433647) (lf 136350985904172) (lf 91263223513096) (lf 1433647)) (node (lf 8707800064226900869260) (lf 9297978754052024352796) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906726091) (lf 7896071249239915102252) (lf 15906726091) (lf 15906726091))) (node (node (lf 42333143932933) (lf 3514795) (lf 17181925384) (lf 42333143932933)) (node (lf 65424767508503) (lf 954863182198366262) (lf 891820483057057812) (lf 65424767508503)) (node (lf 12618104422856248672278) (lf 7895981169550786134046) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 7986913395) (lf 7896107279136445759534) (lf 7986913395) (lf 7986913395))) (node (node (lf 1286299) (lf 878296495806578716) (lf 138004682096662) (lf 1286299)) (node (lf 9298023808193998979228) (lf 136353133649996) (lf 7674737355146901635140) (lf 9298023808193998979228)) (node (lf 1826911) (lf 9298122870339612098590) (lf 1826911) (lf 1826911)) (node (lf 9372063017957968363702) (lf 8265105214304626065460) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 127005338443943) (lf 963857187447791646) (lf 936857584546742342) (lf 127005338443943)) (node (lf 8486466154191170060422) (lf 6641539521041959993372) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315693637) (lf 9371846801737359360040) (lf 7315693637) (lf 7315693637)) (node (lf 141304224751841) (lf 9371864829330008408128) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 2483101701) (lf 3375425) (lf 1117015867252277334) (lf 2483101701)) (node (lf 1071961176664260750) (lf 95668451000366) (lf 1098986069003108360) (lf 1071961176664260750)) (node (lf 100949364644899552838074382) (lf 9298059818845317169180) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 15906726061) (lf 9298077842039919706156) (lf 15906726061) (lf 15906726061))) (node (node (lf 2080497675) (lf 3244397) (lf 1130531059214909452) (lf 2080497675)) (node (lf 35737953558569) (lf 900827140743299136) (lf 140751447654422) (lf 35737953558569)) (node (lf 1843413) (lf 9371729702649489375262) (lf 1843413) (lf 1843413)) (node (lf 139104933028083) (lf 8265096203806836424750) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 86441664369572064459407374) (lf 918841536836894748) (lf 1130537657895387172) (lf 86441664369572064459407374)) (node (lf 12819292335) (lf 139646433083459) (lf 9076734941847163109446) (lf 12819292335)) (node (lf 1843297) (lf 7895981175048344272936) (lf 1843297) (lf 1843297)) (node (lf 2056315) (lf 1116998272918487094) (lf 2056315) (lf 2056315))) (node (node (lf 3825541159) (lf 783718705078321192) (lf 1071971070926241872) (lf 3825541159)) (node (lf 114912455614661) (lf 7084306414808068325404) (lf 114912455614661) (lf 114912455614661)) (node (lf 1892455) (lf 9298113868637915480104) (lf 1892455) (lf 1892455)) (node (lf 3350935) (lf 1117015865775882304) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2617319431) (lf 3195211) (lf 138005219033115) (lf 2617319431)) (node (lf 92487031301390908245950482) (lf 1135014320159031342) (lf 1108013059601661960) (lf 92487031301390908245950482)) (node (lf 1728595) (lf 1117009266290098204) (lf 1728595) (lf 1728595)) (node (lf 69826438324303) (lf 1117015864433705004) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 663567) (lf 3277175) (lf 891797947900542990) (lf 663567)) (node (lf 1564851) (lf 136352327270435) (lf 9002947946860493013028) (lf 1564851)) (node (lf 2056413) (lf 7379562407478526738462) (lf 2056413) (lf 2056413)) (node (lf 9298276040563618513108) (lf 7527091336166825705524) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 352291) (lf 136352529350684) (lf 1130534359494672422) (lf 352291)) (node (lf 680003) (lf 1144030866671910996) (lf 1153056760375722092) (lf 680003)) (node (lf 843877) (lf 6715425583125804515368) (lf 843877) (lf 843877)) (node (lf 141304224653533) (lf 9298077847537477845046) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 128104447402149) (lf 1008898686447255592) (lf 1130538762238869612) (lf 128104447402149)) (node (lf 15772262603) (lf 7822194192156302082076) (lf 15772262603) (lf 15772262603)) (node (lf 16040911047) (lf 783720898397323308) (lf 16040911047) (lf 16040911047)) (node (lf 3162391) (lf 1117009269242888264) (lf 3162391) (lf 3162391)))) (node (node (node (lf 2885804043) (lf 3359063) (lf 138001863180296) (lf 2885804043)) (node (lf 64324987297813) (lf 1008905283517022260) (lf 1153035863212032012) (lf 64324987297813)) (node (lf 12544308438262509879364) (lf 6715371534432717832222) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 17248936173) (lf 7379517380278345973806) (lf 17248936173) (lf 17248936173))) (node (node (lf 46732801122309) (lf 3441023) (lf 16844783636) (lf 46732801122309)) (node (lf 4094074925) (lf 136352864206915) (lf 9076861025044543668262) (lf 4094074925)) (node (lf 6510321693) (lf 8265060166213724373022) (lf 6510321693) (lf 6510321693)) (node (lf 13798700558169410289718) (lf 8265042163909842763828) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 125906229469349) (lf 810734798842003486) (lf 891820483057057819) (lf 125906229469349)) (node (lf 8412670172896167502018) (lf 1135030264486920288) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990887) (lf 1116992774420742184) (lf 1990887) (lf 1990887)) (node (lf 140203773386943) (lf 1135043457754038326) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1417261) (lf 864785697394393132) (lf 936826793187459080) (lf 1417261)) (node (lf 100344827939107644646129676) (lf 9371729701549977747484) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 136904835915977) (lf 9297969755648862617644) (lf 136904835915977) (lf 136904835915977)) (node (lf 3490079) (lf 8265105227498765598796) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1204359) (lf 3391797) (lf 1144037459110920270) (lf 1204359)) (node (lf 7449468967) (lf 1135014320024813612) (lf 1107976775717404680) (lf 7449468967)) (node (lf 44535523139655) (lf 864776895597117468) (lf 44535523139655) (lf 44535523139655)) (node (lf 9224444023324234301610) (lf 9371810775139363586092) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 112711552835723) (lf 3228003) (lf 137998104690700) (lf 112711552835723)) (node (lf 93696104730989123407855638) (lf 1008906383028650038) (lf 936857579513495572) (lf 93696104730989123407855638)) (node (lf 16577650887) (lf 9371720695450234617886) (lf 16577650887) (lf 16577650887)) (node (lf 16443662515) (lf 7822338317239982850094) (lf 16443662515) (lf 16443662515))) (node (node (lf 1286173) (lf 810733698323603484) (lf 1130494776941264932) (lf 1286173)) (node (lf 4362592287) (lf 1144026463994478659) (lf 1153030369411907652) (lf 4362592287)) (node (lf 6510338079) (lf 9371954882630858309662) (lf 6510338079) (lf 6510338079)) (node (lf 9372058511608756486326) (lf 1117015864970575924) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 100617059360903) (lf 1008913529518686238) (lf 1130533262130511942) (lf 100617059360903)) (node (lf 57729259987013) (lf 7526983236581629083676) (lf 57729259987013) (lf 57729259987013)) (node (lf 6778560549) (lf 8265060171711282511912) (lf 6778560549) (lf 6778560549)) (node (lf 17249018049) (lf 136352327385152) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 4630618117) (lf 3522881) (lf 1144050659156279382) (lf 4630618117)) (node (lf 4362461229) (lf 963865983540813870) (lf 1044943972181000200) (lf 4362461229)) (node (lf 5436465229) (lf 7896125283639350624284) (lf 5436465229) (lf 5436465229)) (node (lf 16980484325) (lf 1008900880974069804) (lf 16980484325) (lf 16980484325))) (node (node (lf 5301985295) (lf 3211631) (lf 1130537656284774412) (lf 5301985295)) (node (lf 516157) (lf 105564055650368) (lf 747687701855387684) (lf 516157)) (node (lf 1843401) (lf 8264952079822667284510) (lf 1843401) (lf 1843401)) (node (lf 139104664576181) (lf 8265105211006091182126) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 12953313437) (lf 954852741669879836) (lf 140748495216676) (lf 12953313437)) (node (lf 17114325167) (lf 963886881576763476) (lf 1153049061244076102) (lf 17114325167)) (node (lf 1585320401457348688) (lf 9371720700947792756776) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 2089211) (lf 900819986267308086) (lf 2089211) (lf 2089211))) (node (node (lf 57728185999399) (lf 878301994170105896) (lf 140751448268880) (lf 57728185999399)) (node (lf 128107132035271) (lf 7822176177757792567324) (lf 128107132035271) (lf 128107132035271)) (node (lf 7047274535) (lf 9298122875837170237480) (lf 7047274535) (lf 7047274535)) (node (lf 3482023) (lf 1144050657679884352) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4764852231) (lf 3391821) (lf 137998238859272) (lf 4764852231)) (node (lf 12282388627) (lf 878301994975412276) (lf 6124958620587021942796) (lf 12282388627)) (node (lf 14430150867) (lf 1117010365801742364) (lf 14430150867) (lf 14430150867)) (node (lf 13503584176538450182222) (lf 1144050656337707052) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 663561) (lf 3187075) (lf 1044920335231418382) (lf 663561)) (node (lf 1466539) (lf 1135012670153392192) (lf 9076861023945032040484) (lf 1466539)) (node (lf 2056415) (lf 7896071241543333707806) (lf 2056415) (lf 2056415)) (node (lf 9298262528114529304756) (lf 9297978767246163886132) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1400995) (lf 1144000075715338268) (lf 140754334040102) (lf 1400995)) (node (lf 1728707) (lf 136353803845699) (lf 1728707) (lf 1728707)) (node (lf 942183) (lf 7822230227550390878248) (lf 942183) (lf 942183)) (node (lf 9445872513899808129212) (lf 1135007169977630774) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 15570641062) (lf 1134999473395925027) (lf 140754334629998) (lf 15570641062)) (node (lf 1679437) (lf 9297933718055750565916) (lf 1679437) (lf 1679437)) (node (lf 15503777959) (lf 1116988376642601004) (lf 15503777959) (lf 15503777959)) (node (lf 3293463) (lf 9371954905720602493000) (lf 3293463) (lf 3293463)))) (node (node (node (lf 11476787339) (lf 3539287) (lf 138002668584968) (lf 11476787339)) (node (lf 134702322573477) (lf 136351522775092) (lf 1153012773601722382) (lf 134702322573477)) (node (lf 16443416787) (lf 7895963155152276619294) (lf 16443416787) (lf 16443416787)) (node (lf 17248936145) (lf 1116992774823395374) (lf 17248936145) (lf 17248936145))) (node (node (lf 47830836371475) (lf 107213926793251) (lf 138004279394324) (lf 47830836371475)) (node (lf 8389107757) (lf 1144024269602144328) (lf 1044942872669356088) (lf 8389107757)) (node (lf 8389369933) (lf 954849988058923038) (lf 8389369933) (lf 8389369933)) (node (lf 140204444672215) (lf 7896125296833490157620) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 125906229436549) (lf 864777994370547742) (lf 936856485035114564) (lf 125906229436549)) (node (lf 8412670172895966150788) (lf 138555109433468) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925315) (lf 864783492666884136) (lf 1925315) (lf 1925315)) (node (lf 9445881521099197104318) (lf 900825483825446976) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 3020201997) (lf 918841537910636588) (lf 114354578161672) (lf 3020201997)) (node (lf 130305886871749) (lf 810733700068573212) (lf 130305886871749) (lf 130305886871749)) (node (lf 136904835899561) (lf 7527091331768779194412) (lf 136904835899561) (lf 136904835899561)) (node (lf 3227941) (lf 1117015866581188684) (lf 3227941) (lf 3227941)))))) (node (node (node (node (node (lf 286725) (lf 3211559) (lf 9372081008709192351820) (lf 286725)) (node (lf 130303739076749) (lf 963864884028997667) (lf 127550328324104) (lf 130303739076749)) (node (lf 114912724033677) (lf 9371756723147742019612) (lf 114912724033677) (lf 114912724033677)) (node (lf 9150634525732254580904) (lf 1116992774689177644) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 3020005387) (lf 3490139) (lf 130852286480392) (lf 3020005387)) (node (lf 134152566751396) (lf 1144021519816441908) (lf 8560226076996030562318) (lf 134152566751396)) (node (lf 1761367) (lf 6641602572536254922782) (lf 1761367) (lf 1761367)) (node (lf 1153052362330144976) (lf 7896071250339426730030) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 10256777031044682629126) (lf 711654507528044572) (lf 16844783638) (lf 10256777031044682629126)) (node (lf 16980123837) (lf 954875284275494988) (lf 1044949469739221048) (lf 16980123837)) (node (lf 14832804045) (lf 1144001175227056158) (lf 14832804045) (lf 14832804045)) (node (lf 140204310421687) (lf 1008905279020580916) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1368103) (lf 918841536971112478) (lf 1130534361507938372) (lf 1368103)) (node (lf 47834057990151) (lf 139654621323390) (lf 47834057990151) (lf 47834057990151)) (node (lf 8929278100447367282850) (lf 9298023796645367906344) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 141304359002305) (lf 9371846814931498893376) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 1597579) (lf 3211577) (lf 1117010369559838804) (lf 1597579)) (node (lf 96218744414351) (lf 878300895061114926) (lf 127550328602632) (lf 96218744414351)) (node (lf 61028197556239) (lf 9298023790048298139676) (lf 61028197556239) (lf 61028197556239)) (node (lf 68726792233005) (lf 9298059827641410191404) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 774704907278172292) (lf 3211625) (lf 85221546852364) (lf 774704907278172292)) (node (lf 1107989974220161190) (lf 136352529563702) (lf 140753863868436) (lf 1107989974220161190)) (node (lf 1761493) (lf 7527055295275178770462) (lf 1761493) (lf 1761493)) (node (lf 2007157) (lf 9371864819434403758126) (lf 2007157) (lf 2007157))) (node (node (lf 14832345229) (lf 878301993364799516) (lf 1130512369127571492) (lf 14832345229)) (node (lf 4228243487) (lf 123151745400899) (lf 1153035866970128452) (lf 4228243487)) (node (lf 6375989279) (lf 6641602578033813061672) (lf 6375989279) (lf 6375989279)) (node (lf 17249018103) (lf 9372080995515052818484) (lf 17249018103) (lf 17249018103))) (node (node (lf 8486285992611741450374) (lf 1134993975838007326) (lf 140750777180230) (lf 8486285992611741450374)) (node (lf 57729796874309) (lf 1116979579475705884) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443613413) (lf 963862685006020648) (lf 16443613413) (lf 16443613413)) (node (lf 3195139) (lf 1117009268706017344) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11074117765) (lf 3293509) (lf 1144052860461236348) (lf 11074117765)) (node (lf 4362444841) (lf 1008913530592428078) (lf 140750776483848) (lf 4362444841)) (node (lf 5436448841) (lf 954848888547295260) (lf 5436448841) (lf 5436448841)) (node (lf 15906480301) (lf 1117009267363840044) (lf 15906480301) (lf 15906480301))) (node (node (lf 86871016292486) (lf 3482023) (lf 1130493675953225742) (lf 86871016292486)) (node (lf 1007679) (lf 954870336271843392) (lf 1044925280483213348) (lf 1007679)) (node (lf 761931) (lf 7379517371482252951582) (lf 761931) (lf 761931)) (node (lf 136905641205973) (lf 9298167915131978907694) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1843357) (lf 963877533110681628) (lf 1130512369261789222) (lf 1843357)) (node (lf 17248559295) (lf 136353669611587) (lf 1153055658985029712) (lf 17248559295)) (node (lf 17248821471) (lf 7527055300772736909352) (lf 17248821471) (lf 17248821471)) (node (lf 68727329366077) (lf 9298059833138968330294) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 31338833158153) (lf 918841537642201128) (lf 1130538761970434152) (lf 31338833158153)) (node (lf 15638077641) (lf 9371702679952213475356) (lf 15638077641) (lf 15638077641)) (node (lf 7986798631) (lf 1135043456814514216) (lf 7986798631) (lf 7986798631)) (node (lf 3211529) (lf 9298077857433082495048) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13355835527) (lf 3457359) (lf 90170355646472) (lf 13355835527)) (node (lf 31339638579221) (lf 107214463942708) (lf 7674584201973245181964) (lf 31339638579221)) (node (lf 16309182611) (lf 9371954881531346681884) (lf 16309182611) (lf 16309182611)) (node (lf 17114718439) (lf 810743595673223214) (lf 17114718439) (lf 17114718439))) (node (node (lf 5570207763) (lf 3441021) (lf 1130534357884059662) (lf 5570207763)) (node (lf 2056347) (lf 918844288233209928) (lf 140748628885542) (lf 2056347)) (node (lf 2056395) (lf 7527172388865490616350) (lf 2056395) (lf 2056395)) (node (lf 65428660084791) (lf 7822284277342989189172) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 88255274378863047984037892) (lf 774706001822973982) (lf 127553751547960) (lf 88255274378863047984037892)) (node (lf 55530505150469) (lf 1144031961552699459) (lf 55530505150469) (lf 55530505150469)) (node (lf 106994141370981130044981282) (lf 9371756729744811786280) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 14093884496544902529118) (lf 9371900852629469298742) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 11745468587) (lf 1144021519011135528) (lf 639588113840177160) (lf 11745468587)) (node (lf 59928820162573) (lf 7379481341585722294300) (lf 59928820162573) (lf 59928820162573)) (node (lf 13282128667113555558440) (lf 7379508371979579588652) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3473693) (lf 136353132691532) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195179) (lf 1144030862041055310) (lf 77978150488493595035746308)) (node (lf 1062952877763674252) (lf 1008900880973979692) (lf 1044925280483049480) (lf 1062952877763674252)) (node (lf 130305886822541) (lf 7896026204447548293148) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449960523) (lf 7527136367765052981292) (lf 7449960523) (lf 7449960523))) (node (node (lf 3020136461) (lf 3408225) (lf 135250333057032) (lf 3020136461)) (node (lf 65424767508531) (lf 918834390481076278) (lf 936838887815544852) (lf 65424767508531)) (node (lf 65426780905495) (lf 7527046288075924013086) (lf 65426780905495) (lf 65426780905495)) (node (lf 140753462165712) (lf 9371810776238875213870) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 253979) (lf 878294296783290396) (lf 138004279394326) (lf 253979)) (node (lf 12684992669) (lf 1008918479804039244) (lf 1108015258624950328) (lf 12684992669)) (node (lf 14832738461) (lf 9371900839435329765406) (lf 14832738461) (lf 14832738461)) (node (lf 140204310192311) (lf 8265096207105371308084) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 88859811120685952352403462) (lf 954852741804097566) (lf 140750642962500) (lf 88859811120685952352403462)) (node (lf 1035945575462789314) (lf 6198817663272125448220) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7047258181) (lf 8265042157312772997160) (lf 7047258181) (lf 7047258181)) (node (lf 17249067201) (lf 8265060184905422045248) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 1089541) (lf 3506491) (lf 1135043459767304276) (lf 1089541)) (node (lf 855780147877691534) (lf 878307492130979886) (lf 936856480001851400) (lf 855780147877691534)) (node (lf 100948774286038799349235726) (lf 7822320292945868685340) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 13429788191944442740780) (lf 7896125292435443646508) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 7527046286980775231620) (lf 3342697) (lf 891797947766325260) (lf 7527046286980775231620)) (node (lf 1107989974220161190) (lf 1144021519950659638) (lf 891820483057057814) (lf 1107989974220161190)) (node (lf 2040023) (lf 8264925058224903012382) (lf 2040023) (lf 2040023)) (node (lf 68727329300533) (lf 136351119425582) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 10551960965571011592206) (lf 900805692213452828) (lf 1130533259848810532) (lf 10551960965571011592206)) (node (lf 12953575599) (lf 138549404860494) (lf 8560226107782356140102) (lf 12953575599)) (node (lf 14967038111) (lf 7527046293573482151976) (lf 14967038111) (lf 14967038111)) (node (lf 16712114409) (lf 7822284278442500816950) (lf 16712114409) (lf 16712114409))) (node (node (lf 2751782949) (lf 1144021518340046878) (lf 1130531063778312272) (lf 2751782949)) (node (lf 12101424440460528091144) (lf 6420223628153316507676) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 16443547813) (lf 1144006672785195048) (lf 16443547813) (lf 16443547813)) (node (lf 3293443) (lf 1117010368217661504) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1105927) (lf 3293511) (lf 137999849668635) (lf 1105927)) (node (lf 1369129474180087848) (lf 1135002771930857507) (lf 1107999865461932040) (lf 1369129474180087848)) (node (lf 15101206733) (lf 1134992876326469660) (lf 15101206733) (lf 15101206733)) (node (lf 139104127393965) (lf 1117010366875484204) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 783713206178758790) (lf 3162487) (lf 137998239203342) (lf 783713206178758790)) (node (lf 1548459) (lf 1008911880586788928) (lf 8560226089090658467876) (lf 1548459)) (node (lf 1827037) (lf 1116992773749653534) (lf 1827037) (lf 1827037)) (node (lf 139104664461493) (lf 9372080992216517935150) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1335331) (lf 136349911113756) (lf 1130531060959739942) (lf 1335331)) (node (lf 565315) (lf 1135023667417153620) (lf 9076870070726705397868) (lf 565315)) (node (lf 17248821457) (lf 1116988376374165544) (lf 17248821457) (lf 17248821457)) (node (lf 14020088513050138345532) (lf 7896125297933001785398) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 7046897705) (lf 954870334661230632) (lf 1108015258624950299) (lf 7046897705)) (node (lf 7181295691) (lf 7084324429206577840156) (lf 7181295691) (lf 7181295691)) (node (lf 15638257863) (lf 6715398563727063498796) (lf 15638257863) (lf 15638257863)) (node (lf 3195157) (lf 136352864256072) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1006739467) (lf 3424597) (lf 10402332680) (lf 1006739467)) (node (lf 31339638464533) (lf 963869287243235380) (lf 8560226075896518934540) (lf 31339638464533)) (node (lf 46734814781461) (lf 6346436652957855711262) (lf 46734814781461) (lf 46734814781461)) (node (lf 140203773452463) (lf 9297969756748374245422) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 46732801122323) (lf 3359103) (lf 16844505108) (lf 46732801122323)) (node (lf 4362575917) (lf 1008916280780783688) (lf 9002947947960004640806) (lf 4362575917)) (node (lf 6510321749) (lf 918821190637289502) (lf 6510321749) (lf 6510321749)) (node (lf 65427854778423) (lf 9298023803242437673012) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 95119098552453) (lf 783713201077731358) (lf 138005084799032) (lf 95119098552453)) (node (lf 117111747322053) (lf 136354475827296) (lf 117111747322053) (lf 117111747322053)) (node (lf 1876163) (lf 7822239234749645635624) (lf 1876163) (lf 1876163)) (node (lf 141304358953199) (lf 1117015865104793654) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 15772016811) (lf 878300894926897196) (lf 140746883694600) (lf 15772016811)) (node (lf 100344237589254090412032012) (lf 8264925057125391384604) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16712016103) (lf 7896017206044386557996) (lf 16712016103) (lf 16712016103)) (node (lf 3408159) (lf 1117009269511323724) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1335429) (lf 3244337) (lf 1144031961552699470) (lf 1335429)) (node (lf 3154468879) (lf 136352529481772) (lf 891803990382395400) (lf 3154468879)) (node (lf 8707854109071898132620) (lf 9371765730346996776988) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040943819) (lf 8265006130714777223212) (lf 16040943819) (lf 16040943819))) (node (node (lf 42334217805837) (lf 3539297) (lf 698136016963354636) (lf 42334217805837)) (node (lf 65424633258007) (lf 954870335600754742) (lf 936856480001851412) (lf 65424633258007)) (node (lf 103367511432038389123694614) (lf 8264916051025648255006) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7852679251) (lf 8265042160611307880494) (lf 7852679251) (lf 7852679251))) (node (node (lf 1302683) (lf 783715955829489692) (lf 135250333057046) (lf 1302683)) (node (lf 1564735) (lf 1135019264605519939) (lf 8560181070686570725444) (lf 1564735)) (node (lf 6510338135) (lf 9371909846634584522782) (lf 6510338135) (lf 6510338135)) (node (lf 9372063017957968232630) (lf 1117010367412355124) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 100616656707719) (lf 963877533244899358) (lf 1130517868967493702) (lf 100616656707719)) (node (lf 1035945575395639430) (lf 6715326497336932417564) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7315693605) (lf 918826688195428392) (lf 7315693605) (lf 7315693605)) (node (lf 141304224751809) (lf 954868679756595264) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 4630585349) (lf 3408193) (lf 9298167937122211463254) (lf 4630585349)) (node (lf 1071961176664227982) (lf 107214061289518) (lf 1107993268392067080) (lf 1071961176664227982)) (node (lf 1712209) (lf 9371846795140289593372) (lf 1712209) (lf 1712209)) (node (lf 139104127639757) (lf 9371864818334892130348) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 2080497671) (lf 3309933) (lf 1130533258238197772) (lf 2080497671)) (node (lf 35737953542185) (lf 918839888039215168) (lf 140753058463766) (lf 35737953542185)) (node (lf 16711852233) (lf 6715425577628246376478) (lf 16711852233) (lf 16711852233)) (node (lf 136905641320661) (lf 1117009267498057774) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 14966579343) (lf 85767142006812) (lf 1130538757407031332) (lf 14966579343)) (node (lf 12819292319) (lf 139651063988302) (lf 1153035867104346182) (lf 12819292319)) (node (lf 1585320401457348688) (lf 8264916056523206393896) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 1024123) (lf 9298023804341949300790) (lf 1024123) (lf 1024123))) (node (node (lf 2751782921) (lf 878297596123529256) (lf 1130534362313244752) (lf 2751782921)) (node (lf 13490512069) (lf 7379454319987958022172) (lf 13490512069) (lf 13490512069)) (node (lf 7449944167) (lf 9371900844932887904296) (lf 7449944167) (lf 7449944167)) (node (lf 3391749) (lf 9298167925027583557696) (lf 3391749) (lf 3391749)))) (node (node (node (lf 4764803079) (lf 3244363) (lf 85221546491912) (lf 4764803079)) (node (lf 12282405043) (lf 1144009973803499566) (lf 140753058463752) (lf 12282405043)) (node (lf 5839167571) (lf 9298113862040845713436) (lf 5839167571) (lf 5839167571)) (node (lf 69826438324271) (lf 9298167914032467279916) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 106505) (lf 3309943) (lf 1130512367651176462) (lf 106505)) (node (lf 1564843) (lf 136352328081472) (lf 9076734923155465437220) (lf 1564843)) (node (lf 1810587) (lf 7527136360068471586846) (lf 1810587) (lf 1810587)) (node (lf 9298276040563618513076) (lf 7896026217641687826484) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 417827) (lf 1134992876326379548) (lf 1130537658029604902) (lf 417827)) (node (lf 1614019) (lf 1008923970718318659) (lf 1614019) (lf 1614019)) (node (lf 876645) (lf 7084360464600666636328) (lf 876645) (lf 876645)) (node (lf 9445872513900345131228) (lf 9371864823832450269238) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 11342758052) (lf 1008898681950724136) (lf 140754334613612) (lf 11342758052)) (node (lf 13758980235) (lf 7895981168451274506268) (lf 13758980235) (lf 13758980235)) (node (lf 16040911015) (lf 7822203208151649861676) (lf 16040911015) (lf 16040911015)) (node (lf 3211543) (lf 1117010368754532424) (lf 3211543) (lf 3211543)))) (node (node (node (lf 5033287691) (lf 3408215) (lf 108862053597192) (lf 5033287691)) (node (lf 93091568025198314593337380) (lf 1008905279020490804) (lf 9076861010750892507148) (lf 93091568025198314593337380)) (node (lf 12544200348022960848916) (lf 7084306415907579953182) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16040960209) (lf 819750794927980590) (lf 16040960209) (lf 16040960209))) (node (node (lf 10182981046450943836164) (lf 3473791) (lf 107762541953044) (lf 10182981046450943836164)) (node (lf 4094074909) (lf 136352865214536) (lf 1153055656166457382) (lf 4094074909)) (node (lf 6241820749) (lf 1117004868377739294) (lf 6241820749) (lf 6241820749)) (node (lf 140204444672243) (lf 1117002670830846004) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 125905424130181) (lf 878300893987373086) (lf 891820488761327684) (lf 125905424130181)) (node (lf 7822338331541218279556) (lf 1144037461594194016) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892547) (lf 9297978760649094119464) (lf 1892547) (lf 1892547)) (node (lf 9445881521099734106334) (lf 1144050657008795702) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 3020251173) (lf 878307491996762156) (lf 140747017928712) (lf 3020251173)) (node (lf 100344827939109294114897932) (lf 6715425576528734748700) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 136904835915945) (lf 9371756731943835041836) (lf 136904835915945) (lf 136904835915945)) (node (lf 3522847) (lf 1117010369022967884) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1335431) (lf 3424565) (lf 138555109113934) (lf 1335431)) (node (lf 7449468943) (lf 1144008874291871788) (lf 140748628738056) (lf 7449468943)) (node (lf 61028331806791) (lf 7822284264148849655836) (lf 61028331806791) (lf 61028331806791)) (node (lf 1941613) (lf 900814488709169196) (lf 1941613) (lf 1941613))) (node (node (lf 95118293049477) (lf 3260771) (lf 85221546573836) (lf 95118293049477)) (node (lf 93696104730988573316399126) (lf 1008906378532118582) (lf 1044943972181000212) (lf 93696104730988573316399126)) (node (lf 1108007568553951430) (lf 6641611579735509680158) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16577880275) (lf 7896125293534955274286) (lf 16577880275) (lf 16577880275))) (node (node (lf 10478164980977407000588) (lf 810733699330375708) (lf 137999715598372) (lf 10478164980977407000588)) (node (lf 8523358271) (lf 1144026468625399884) (lf 8560226106682844512324) (lf 8523358271)) (node (lf 6376054863) (lf 1135043456143425566) (lf 6376054863) (lf 6376054863)) (node (lf 141303956300021) (lf 9298167918430513791028) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 127005875364007) (lf 136350381883422) (lf 1071965573368102982) (lf 127005875364007)) (node (lf 40136939708425) (lf 711654508266242076) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906709733) (lf 1117004869048827944) (lf 15906709733) (lf 15906709733)) (node (lf 17248821441) (lf 1135012667535769664) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 2483200005) (lf 3547567) (lf 9372081014206750490710) (lf 2483200005)) (node (lf 385069) (lf 963877534318641198) (lf 1062958370958917640) (lf 385069)) (node (lf 53331750412361) (lf 8265060165114212745244) (lf 53331750412361) (lf 53331750412361)) (node (lf 15906676941) (lf 136350985207852) (lf 15906676941) (lf 15906676941))) (node (node (lf 43433863667727) (lf 3244399) (lf 1130538755796418572) (lf 43433863667727)) (node (lf 499739) (lf 105558351306816) (lf 7674593222366639472676) (lf 499739)) (node (lf 2040033) (lf 1116991674238009374) (lf 2040033) (lf 2040033)) (node (lf 134706483601589) (lf 1117010367009701934) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 15100797085) (lf 954848888547205148) (lf 140754334023716) (lf 15100797085)) (node (lf 17114325151) (lf 1008922875703066708) (lf 9076861042636729712710) (lf 17114325151)) (node (lf 193520556818512) (lf 6641611585233067819048) (lf 193520556818512) (lf 193520556818512)) (node (lf 2056435) (lf 7822320307239519846454) (lf 2056435) (lf 2056435))) (node (node (lf 57727112241161) (lf 864783498371137576) (lf 140754334384208) (lf 57727112241161)) (node (lf 15638012103) (lf 7895963154052764991516) (lf 15638012103) (lf 15638012103)) (node (lf 7986864231) (lf 9371909852132142661672) (lf 7986864231) (lf 7986864231)) (node (lf 3514795) (lf 9372081002112122585152) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2617434119) (lf 3457357) (lf 10402037768) (lf 2617434119)) (node (lf 16308953267) (lf 864790095440904244) (lf 7674485122781442850828) (lf 16308953267)) (node (lf 16309199059) (lf 9298122869240100470812) (lf 16309199059) (lf 16309199059)) (node (lf 13503584176538450182190) (lf 9372080991117006307372) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 1225023080049508360) (lf 3219847) (lf 1130531059349127182) (lf 1225023080049508360)) (node (lf 1466523) (lf 1135012667535679552) (lf 891803990382542886) (lf 1466523)) (node (lf 1826971) (lf 8265006123018195828766) (lf 1826971) (lf 1826971)) (node (lf 9298276040562678857908) (lf 9371765743541136310324) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1466531) (lf 1144021518205829148) (lf 107762541953080) (lf 1466531)) (node (lf 1613893) (lf 136353804738646) (lf 1613893) (lf 1613893)) (node (lf 843843) (lf 7896017203845363302440) (lf 843843) (lf 843843)) (node (lf 9335178535360133824700) (lf 1144014369366589494) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 15570641060) (lf 1134999476013858856) (lf 1130538762775740532) (lf 15570641060)) (node (lf 59928551710789) (lf 9371720694350722990108) (lf 59928551710789) (lf 59928551710789)) (node (lf 9076870068535266164902) (lf 9297942734051098345516) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3326231) (lf 1135043458961997896) (lf 3326231) (lf 3326231)))) (node (node (node (lf 13624270987) (lf 3359067) (lf 127553751547912) (lf 13624270987)) (node (lf 134702859460773) (lf 1135006073083625524) (lf 936826793187803150) (lf 134702859460773)) (node (lf 14832804037) (lf 8264898036627138740254) (lf 14832804037) (lf 14832804037)) (node (lf 17248919785) (lf 9297978763947629002798) (lf 17248919785) (lf 17248919785))) (node (node (lf 47830836371463) (lf 107214463729699) (lf 138004547862548) (lf 47830836371463)) (node (lf 8389107741) (lf 112155421147203) (lf 140750642249784) (lf 8389107741)) (node (lf 6241755165) (lf 963857187447881758) (lf 6241755165) (lf 6241755165)) (node (lf 140204444672183) (lf 8265060178308352278580) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 8412526040113757855906) (lf 878307491057238046) (lf 1130517868833275972) (lf 8412526040113757855906)) (node (lf 1630279) (lf 138555109113923) (lf 1630279) (lf 1630279)) (node (lf 1925283) (lf 7822284270745919422504) (lf 1925283) (lf 1925283)) (node (lf 9408965512754617893054) (lf 7822320312737077985344) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 7315234853) (lf 107213927071788) (lf 127550328307720) (lf 7315234853)) (node (lf 112713566560397) (lf 7896017197248293535772) (lf 112713566560397) (lf 112713566560397)) (node (lf 16712016073) (lf 819749695416352812) (lf 16712016073) (lf 16712016073)) (node (lf 3260709) (lf 9298167931624653324364) (lf 3260709) (lf 3260709)))))) (node (node (node (node (node (lf 548871) (lf 3260711) (lf 963886874261880910) (lf 548871)) (node (lf 846771849111306380) (lf 963864884029186092) (lf 90163711868936) (lf 846771849111306380)) (node (lf 130306155323533) (lf 7084369465202851627036) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449976939) (lf 9297978762848117375020) (lf 7449976939) (lf 7449976939))) (node (node (lf 42333143932939) (lf 3539291) (lf 138004682096648) (lf 42333143932939)) (node (lf 1098981675319574692) (lf 864791188308672547) (lf 9076734911060837531662) (lf 1098981675319574692)) (node (lf 65426781003847) (lf 6715389548831227346974) (lf 65426781003847) (lf 65426781003847)) (node (lf 140753462198504) (lf 8265006131814288850990) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 10256777044238822162438) (lf 878288799225069596) (lf 138001863180310) (lf 10256777044238822162438)) (node (lf 12685058221) (lf 963882476215304259) (lf 1098992666072973368) (lf 12685058221)) (node (lf 16980353237) (lf 8265096195010743402526) (lf 16980353237) (lf 16980353237)) (node (lf 135805995245751) (lf 136351522078772) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 30239724216359) (lf 89620801503262) (lf 1130537660042870852) (lf 30239724216359)) (node (lf 98530627489893313900199942) (lf 1144052854756982908) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1876069) (lf 7527172394363048755240) (lf 1876069) (lf 1876069)) (node (lf 17249067257) (lf 918839882334961728) (lf 17249067257) (lf 17249067257)))) (node (node (node (lf 1335443) (lf 3277113) (lf 1117015867118059604) (lf 1335443)) (node (lf 131403384971431) (lf 819750800632234030) (lf 134148203675656) (lf 131403384971431)) (node (lf 61029271330887) (lf 9371810766343270563868) (lf 61029271330887) (lf 61029271330887)) (node (lf 13429788191944845590604) (lf 9371846803936382615596) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 918820095354028164) (lf 3228009) (lf 137998104985612) (lf 918820095354028164)) (node (lf 135252682399922) (lf 1135007169977434147) (lf 936838887815544854) (lf 135252682399922)) (node (lf 1843415) (lf 783713201815928862) (lf 1843415) (lf 1843415)) (node (lf 68727329415253) (lf 954858784151945262) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 990895282651873420) (lf 864780749122306076) (lf 936838892849070116) (lf 990895282651873420)) (node (lf 8523341871) (lf 123158389325902) (lf 1153049061109858372) (lf 8523341871)) (node (lf 8523603999) (lf 6715389554328785485864) (lf 8523603999) (lf 8523603999)) (node (lf 16712130793) (lf 7379562420672666271798) (lf 16712130793) (lf 16712130793))) (node (node (lf 8486322021408760414342) (lf 1135014319085289502) (lf 140750776918086) (lf 8486322021408760414342)) (node (lf 44535120437257) (lf 9297870667660967264284) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906676933) (lf 1008898681950814248) (lf 15906676933) (lf 15906676933)) (node (lf 3219847) (lf 9298113881832055013440) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221601413) (lf 3342661) (lf 16844546056) (lf 13221601413)) (node (lf 368681) (lf 136351119163427) (lf 1044949469739221000) (lf 368681)) (node (lf 6510223437) (lf 963856087936253980) (lf 6510223437) (lf 6510223437)) (node (lf 139104127590605) (lf 9298113870836938735660) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 95667109314694) (lf 3178869) (lf 747682759824424974) (lf 95667109314694)) (node (lf 94905178124558540946620442) (lf 963875879145439267) (lf 140748494667812) (lf 94905178124558540946620442)) (node (lf 778315) (lf 7527091324072197799966) (lf 778315) (lf 778315)) (node (lf 136905641205941) (lf 9371954891426951331886) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 15101075613) (lf 1008895937198424092) (lf 936839992360697894) (lf 15101075613)) (node (lf 17248559293) (lf 136353670520916) (lf 1153056758496673872) (lf 17248559293)) (node (lf 15101305041) (lf 783718699374067752) (lf 15101305041) (lf 15101305041)) (node (lf 14020088513050675347548) (lf 9371846809433940754486) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 57728185999397) (lf 92364211552291) (lf 140754334580840) (lf 57728185999397)) (node (lf 1044949476249747652) (lf 6420241642551826022428) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 6912794663) (lf 1144050656069271592) (lf 6912794663) (lf 6912794663)) (node (lf 3293449) (lf 9371864833728054919240) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13356032135) (lf 3162451) (lf 137999715434504) (lf 13356032135)) (node (lf 64325255864371) (lf 954862082686738484) (lf 1153011673955860492) (lf 64325255864371)) (node (lf 8929188018558074372242) (lf 1135043456009207836) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16040911023) (lf 7896017207143898185774) (lf 16040911023) (lf 16040911023))) (node (node (lf 115460667555987) (lf 3473789) (lf 1130537656418992142) (lf 115460667555987)) (node (lf 9224227824150015983770) (lf 109964249645128) (lf 7305793449980110340134) (lf 9224227824150015983770)) (node (lf 1663131) (lf 7896107270340352737310) (lf 1663131) (lf 1663131)) (node (lf 69826975162455) (lf 7896071253637961613364) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 88255274414891845003001860) (lf 878296495940796446) (lf 138004279394360) (lf 88255274414891845003001860)) (node (lf 97926681115943860034904130) (lf 1144031966183538774) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1892581) (lf 7084369471799921393704) (lf 1892581) (lf 1892581)) (node (lf 14093884496544902398014) (lf 8265105215404137693238) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 11611234443) (lf 783720904101576748) (lf 891789696731021320) (lf 11611234443)) (node (lf 59929625468997) (lf 783712102304301084) (lf 59929625468997) (lf 59929625468997)) (node (lf 13282128667113555558440) (lf 7527082324569524437036) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3490077) (lf 1135019264605536332) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1106053) (lf 3244331) (lf 1008923970718318670) (lf 1106053)) (node (lf 8707709974640019669132) (lf 1008913530458210348) (lf 1098968476816801800) (lf 8707709974640019669132)) (node (lf 8707854109071898132676) (lf 8264961085922410414108) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7181262891) (lf 864785691690139692) (lf 7181262891) (lf 7181262891))) (node (node (lf 5167620109) (lf 3473761) (lf 138005219033096) (lf 5167620109)) (node (lf 31339772698647) (lf 918841538581725238) (lf 91263223513108) (lf 31339772698647)) (node (lf 12618104422856248672326) (lf 774706002561171486) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 140753327947984) (lf 7527172397661583638574) (lf 140753327947984) (lf 140753327947984))) (node (node (lf 221203) (lf 774708756574732316) (lf 129752774836246) (lf 221203)) (node (lf 16980091053) (lf 136353133387852) (lf 140753863868472) (lf 16980091053)) (node (lf 16980353181) (lf 8265105202209998159902) (lf 16980353181) (lf 16980353181)) (node (lf 135805189939383) (lf 1117009267900710964) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 100617059377319) (lf 954849988058832926) (lf 140750642700356) (lf 100617059377319)) (node (lf 963880284776317062) (lf 6346391615862070296604) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7047258149) (lf 1117002670025539624) (lf 7047258149) (lf 7047258149)) (node (lf 141304358772929) (lf 1117004870659440704) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 872488965) (lf 3522875) (lf 1144050659022061652) (lf 872488965)) (node (lf 1071961176664260774) (lf 900827139535339566) (lf 1044942872669356040) (lf 1071961176664260774)) (node (lf 100949364644900102929465358) (lf 8265042150715703230492) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16980484331) (lf 8265060173910305767468) (lf 16980484331) (lf 16980484331))) (node (node (lf 918828892453707908) (lf 3178861) (lf 936833944040112140) (lf 918828892453707908)) (node (lf 35737953558581) (lf 900825483422728227) (lf 1044943972181000214) (lf 35737953558581)) (node (lf 15101239497) (lf 1116988375703076894) (lf 15101239497) (lf 15101239497)) (node (lf 68727329169461) (lf 1135002771931119662) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10551960982613777399830) (lf 900827138327379996) (lf 1071946881670430756) (lf 10551960982613777399830)) (node (lf 12953575583) (lf 138546787237955) (lf 8707800060372300988486) (lf 12953575583)) (node (lf 17114587295) (lf 774711500119310376) (lf 17114587295) (lf 17114587295)) (node (lf 17249018089) (lf 7896071254737473241142) (lf 17249018089) (lf 17249018089))) (node (node (lf 31338833174565) (lf 774711505823563816) (lf 1062963871671484496) (lf 31338833174565)) (node (lf 12101532530700077023240) (lf 6641584557038233780252) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 15369543845) (lf 8265096200508301541416) (lf 15369543845) (lf 15369543845)) (node (lf 3318163) (lf 9298122889031309770816) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1006706695) (lf 3342663) (lf 138001997414427) (lf 1006706695)) (node (lf 1466419) (lf 1135002774548742190) (lf 140751447654408) (lf 1466419)) (node (lf 15101206729) (lf 1144000075715428380) (lf 15101206729) (lf 15101206729)) (node (lf 9298226494919463764140) (lf 9298122878036193493036) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 122893) (lf 3211639) (lf 882790748645785614) (lf 122893)) (node (lf 1548443) (lf 1008911876090257472) (lf 8707800041680603316260) (lf 1548443)) (node (lf 1810643) (lf 9297978755151535980574) (lf 1810643) (lf 1810643)) (node (lf 139104664330421) (lf 7084369478396991160372) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 303139) (lf 136350381867036) (lf 1062940781927301158) (lf 303139)) (node (lf 581699) (lf 1144030864524427348) (lf 9076897092324469669996) (lf 581699)) (node (lf 1843409) (lf 9297942731852075089960) (lf 1843409) (lf 1843409)) (node (lf 114852565098911132447113276) (lf 8265060179407863906358) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 7046766601) (lf 963877533915988008) (lf 1108015261108060268) (lf 7046766601)) (node (lf 5302214667) (lf 7527046286976412385308) (lf 5302214667) (lf 5302214667)) (node (lf 15638257831) (lf 7084333445201925619756) (lf 15638257831) (lf 15638257831)) (node (lf 3277077) (lf 1144024264971239496) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2885787659) (lf 3473749) (lf 16844783624) (lf 2885787659)) (node (lf 64325255864357) (lf 963869282075697204) (lf 8707800028486463782924) (lf 64325255864357)) (node (lf 64327135158293) (lf 6420223629252828135454) (lf 64327135158293) (lf 64327135158293)) (node (lf 1144045712696983726) (lf 9371756733043346669614) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 29139004465157) (lf 3383707) (lf 90170355646484) (lf 29139004465157)) (node (lf 4362575901) (lf 136352864206883) (lf 1153035864956862502) (lf 4362575901)) (node (lf 6510321741) (lf 7822338308443889827870) (lf 6510321741) (lf 6510321741)) (node (lf 13798732086116386390102) (lf 9371810779537410097204) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 125905692598437) (lf 878297595452440606) (lf 138005219033144) (lf 125905692598437)) (node (lf 125908377247941) (lf 1135030262339436640) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876131) (lf 7896026211044618059816) (lf 1876131) (lf 1876131)) (node (lf 140204310388959) (lf 9298167919530025418806) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 15771984011) (lf 819749701120606252) (lf 738668406630367240) (lf 15771984011)) (node (lf 100344827885064449117683724) (lf 1116988375568859164) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15638257865) (lf 8264952087519248678956) (lf 15638257865) (lf 15638257865)) (node (lf 3440927) (lf 9298113888429124780108) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1597573) (lf 3195187) (lf 136354475016270) (lf 1597573)) (node (lf 7449468971) (lf 1135001675037114412) (lf 936839987327189000) (lf 7449468971)) (node (lf 8707854107422429315212) (lf 7379562406379015110684) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040943787) (lf 1116998272247398444) (lf 16040943787) (lf 16040943787))) (node (node (lf 95118293049483) (lf 3162467) (lf 85221546557452) (lf 95118293049483)) (node (lf 65424633159703) (lf 963870381587324982) (lf 1098986069003108372) (lf 65424633159703)) (node (lf 14430134471) (lf 1116987276191432734) (lf 14430134471) (lf 14430134471)) (node (lf 16577896691) (lf 1117002670428192814) (lf 16577896691) (lf 16577896691))) (node (node (lf 1269907) (lf 783712101566103580) (lf 138005219033110) (lf 1269907)) (node (lf 4362592311) (lf 1135019269370642508) (lf 9002902928456405270596) (lf 4362592311)) (node (lf 6510338127) (lf 1117015863494180894) (lf 6510338127) (lf 6510338127)) (node (lf 9150697582724241866934) (lf 9298122882434240004148) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 127005875314855) (lf 1008895937332641822) (lf 1130531063107223622) (lf 127005875314855)) (node (lf 1646665) (lf 7084261378811794538524) (lf 1646665) (lf 1646665)) (node (lf 7852564549) (lf 7822338313941447966760) (lf 7852564549) (lf 7852564549)) (node (lf 17249050849) (lf 963875879145553984) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1409392645) (lf 3440961) (lf 9371954913417183887446) (lf 1409392645)) (node (lf 8781505959233624260750) (lf 954858789453594670) (lf 140750642249736) (lf 8781505959233624260750)) (node (lf 44535523156041) (lf 918820091125661724) (lf 44535523156041) (lf 44535523156041)) (node (lf 139104127639725) (lf 954857684640317484) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 3154370575) (lf 3342701) (lf 1130534357749841932) (lf 3154370575)) (node (lf 11511056563710617616424) (lf 918839882200670272) (lf 1108015258624950294) (lf 11511056563710617616424)) (node (lf 1745097) (lf 7084360459103108497438) (lf 1745097) (lf 1745097)) (node (lf 136905641320629) (lf 9298113871936450363438) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 999903581552459918) (lf 107212853329948) (lf 140748494503963) (lf 999903581552459918)) (node (lf 17114325175) (lf 963886879429279828) (lf 9003056051943247773766) (lf 17114325175)) (node (lf 1585320401457348688) (lf 1116987276862521384) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 1040507) (lf 9371810780636921724982) (lf 1040507) (lf 1040507))) (node (node (lf 7046766631) (lf 810740302842593320) (lf 1130537660848177232) (lf 7046766631)) (node (lf 128106595147973) (lf 7527028272577902870556) (lf 128106595147973) (lf 128106595147973)) (node (lf 7986815079) (lf 8265105207707556298792) (lf 7986815079) (lf 7986815079)) (node (lf 3416479) (lf 9371954901322555981888) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1543626759) (lf 3293515) (lf 137998104625160) (lf 1543626759)) (node (lf 12148170899) (lf 1144021519413788718) (lf 1108015258624950280) (lf 12148170899)) (node (lf 7718215763) (lf 9371900838335818137628) (lf 7718215763) (lf 7718215763)) (node (lf 69826438291535) (lf 9371954890327439704108) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 5435924489) (lf 3342711) (lf 936833944174329870) (lf 5435924489)) (node (lf 1564827) (lf 136352327295040) (lf 1153035864822644772) (lf 1564827)) (node (lf 1827027) (lf 864777995108745246) (lf 1827027) (lf 1827027)) (node (lf 9298276040563618382004) (lf 8264961099116549947444) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 1351843) (lf 1135014318951071772) (lf 1130538757541249062) (lf 1351843)) (node (lf 1630403) (lf 1008923977362178134) (lf 1630403) (lf 1630403)) (node (lf 827459) (lf 7379508369780556333096) (lf 827459) (lf 827459)) (node (lf 9445872513900345131196) (lf 1008906378532208694) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 127554691580068) (lf 1008913530189774888) (lf 1130537662861443182) (lf 127554691580068)) (node (lf 15772246155) (lf 8264916049926136627228) (lf 15772246155) (lf 15772246155)) (node (lf 16577781959) (lf 7895990184446622285868) (lf 16577781959) (lf 16577781959)) (node (lf 3227927) (lf 1117015866312753224) (lf 3227927) (lf 3227927)))) (node (node (node (lf 9597722763) (lf 3424599) (lf 138001997414408) (lf 9597722763)) (node (lf 93091568025198314593337364) (lf 1008913530995081268) (lf 7674584203072756809742) (lf 93091568025198314593337364)) (node (lf 12544308438262509879316) (lf 7379454321087469649950) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 17248936169) (lf 7822239238048180518958) (lf 17248936169) (lf 17248936169))) (node (node (lf 10182981059645083369476) (lf 3506559) (lf 138001863180308) (lf 10182981059645083369476)) (node (lf 8389107765) (lf 1135017070347386952) (lf 891820483057057848) (lf 8389107765)) (node (lf 8389369941) (lf 9298077834343338311710) (lf 8389369941) (lf 8389369941)) (node (lf 136905775538359) (lf 9298059832039456702516) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 99517413499013) (lf 819744752982736926) (lf 891820486613844036) (lf 99517413499013)) (node (lf 8412634141899923931268) (lf 1144037459110920259) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892515) (lf 9371765736944066543656) (lf 1892515) (lf 1892515)) (node (lf 9445881521099734106302) (lf 9372080996614564446262) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 7315234859) (lf 900814488306286627) (lf 107756703088648) (lf 7315234859)) (node (lf 114912724082885) (lf 7084360458003596869660) (lf 114912724082885) (lf 114912724082885)) (node (lf 16712016101) (lf 7084369473998944649260) (lf 16712016101) (lf 16712016101)) (node (lf 3178789) (lf 9298122895628379537484) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1597575) (lf 3359031) (lf 139654620758094) (lf 1597575)) (node (lf 25841409253391) (lf 1144008871808360492) (lf 107756703383560) (lf 25841409253391)) (node (lf 44535523106831) (lf 7896071240443822080028) (lf 44535523106831) (lf 44535523106831)) (node (lf 68726792478797) (lf 7896107278036934131756) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 112710479093893) (lf 3309923) (lf 137998104707084) (lf 112710479093893)) (node (lf 135801968418983) (lf 1008913531129298998) (lf 1098992666072973332) (lf 135801968418983)) (node (lf 15101255893) (lf 6715398556030482104350) (lf 15101255893) (lf 15101255893)) (node (lf 16577880243) (lf 8265060175009817395246) (lf 16577880243) (lf 16577880243))) (node (node (lf 10478164998020038606868) (lf 878300893853155356) (lf 882795697320525860) (lf 10478164998020038606868)) (node (lf 4228309039) (lf 117658683621454) (lf 8707800059272789360708) (lf 4228309039)) (node (lf 8523604055) (lf 1144050655398182942) (lf 8523604055) (lf 8523604055)) (node (lf 136905775554793) (lf 9371954894725486215220) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 127005338427527) (lf 136350045593630) (lf 1130534361642156102) (lf 127005338427527)) (node (lf 57729796874311) (lf 7822131141761518780444) (lf 57729796874311) (lf 57729796874311)) (node (lf 16443580645) (lf 9298077839840896450600) (lf 16443580645) (lf 16443580645)) (node (lf 9482770506747171569856) (lf 1144019866924728384) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 4630683653) (lf 3178821) (lf 1135043460572610656) (lf 4630683653)) (node (lf 4362461225) (lf 1008901980485435427) (lf 1071965570347876360) (lf 4362461225)) (node (lf 5436465225) (lf 1117004868243521564) (lf 5436465225) (lf 5436465225)) (node (lf 15906676909) (lf 1135001672419491884) (lf 15906676909) (lf 15906676909))) (node (node (lf 96217938911371) (lf 3285391) (lf 140754333827084) (lf 96217938911371)) (node (lf 1007677) (lf 107215269249088) (lf 8560036937906308562980) (lf 1007677)) (node (lf 2040009) (lf 9297969747952281223198) (lf 2040009) (lf 2040009)) (node (lf 139104933028069) (lf 9298122879135705120814) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1581215) (lf 954870333855924252) (lf 137999849816102) (lf 1581215)) (node (lf 1581121) (lf 1008922871206674499) (lf 1153055658313941062) (lf 1581121)) (node (lf 193520556802128) (lf 6715398561528040243240) (lf 193520556802128) (lf 193520556802128)) (node (lf 2056427) (lf 7896107283534492270646) (lf 2056427) (lf 2056427))) (node (node (lf 3825541157) (lf 878307491728326696) (lf 1130533264412213352) (lf 3825541157)) (node (lf 14027399365) (lf 8264898035527627112476) (lf 14027399365) (lf 14027399365)) (node (lf 7449927751) (lf 1117015864165269544) (lf 7449927751) (lf 7449927751)) (node (lf 3547567) (lf 918844280381472840) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4764917767) (lf 3490125) (lf 16844488712) (lf 4764917767)) (node (lf 16308920467) (lf 878307492533633076) (lf 1152999579327774732) (lf 16308920467)) (node (lf 14295916691) (lf 9371909845535072895004) (lf 14295916691) (lf 14295916691)) (node (lf 13503516619794991923246) (lf 6715425586424339398702) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1204243) (lf 3375485) (lf 1062934733740933134) (lf 1204243)) (node (lf 2056371) (lf 1135014321366990912) (lf 936839987327336486) (lf 2056371)) (node (lf 1728715) (lf 1116998271307874334) (lf 1728715) (lf 1728715)) (node (lf 2023543) (lf 7379562419573154644020) (lf 2023543) (lf 2023543))) (node (node (lf 1351717) (lf 756694358199435294) (lf 138001863180344) (lf 1351717)) (node (lf 46734412161093) (lf 1135024764781297750) (lf 46734412161093) (lf 46734412161093)) (node (lf 942187) (lf 8264952085320225423400) (lf 942187) (lf 942187)) (node (lf 2089087) (lf 8265096208204882935862) (lf 2089087) (lf 2089087))) (node (node (lf 1400875) (lf 1135014319756378152) (lf 140753864188020) (lf 1400875)) (node (lf 59928551710733) (lf 6641611578635998052380) (lf 59928551710733) (lf 59928551710733)) (node (lf 1908841) (lf 9371729710346070769708) (lf 1908841) (lf 1908841)) (node (lf 3375389) (lf 1144050658216755272) (lf 3375389) (lf 3375389)))) (node (node (node (lf 7453250302387237781643) (lf 3391835) (lf 138004279394312) (lf 7453250302387237781643)) (node (lf 103366241173668) (lf 1144013269854748707) (lf 7674728318260832927758) (lf 103366241173668)) (node (lf 16443482325) (lf 1116985077168144414) (lf 16443482325) (lf 16443482325)) (node (lf 15906709713) (lf 7527136368864564609070) (lf 15906709713) (lf 15906709713))) (node (node (lf 47832447049751) (lf 98966985793588) (lf 138005084798996) (lf 47832447049751)) (node (lf 12953559221) (lf 112163272900684) (lf 936857579513495608) (lf 12953559221)) (node (lf 8389369885) (lf 1008893184392675358) (lf 8389369885) (lf 8389369885)) (node (lf 136905775440055) (lf 1117004869854134324) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 8412490009117514285188) (lf 900827138461597726) (lf 1130531062973005892) (lf 8412490009117514285188)) (node (lf 47834058006599) (lf 138555109695612) (lf 47834058006599) (lf 47834058006599)) (node (lf 1990851) (lf 7896071247040891846696) (lf 1990851) (lf 1990851)) (node (lf 141304359002361) (lf 8265042170506912530496) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 7315234829) (lf 954857689941966892) (lf 17180033032) (lf 7315234829)) (node (lf 130305886871693) (lf 8264952078723155656732) (lf 130305886871693) (lf 130305886871693)) (node (lf 16712016041) (lf 7822239236948668891180) (lf 16712016041) (lf 16712016041)) (node (lf 3309861) (lf 9371954907919625748556) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 286739) (lf 3309863) (lf 136353669611598) (lf 286739)) (node (lf 1062952877763674276) (lf 963877534184423468) (lf 891802890870751240) (lf 1062952877763674276)) (node (lf 130306960629957) (lf 7379517370382741323804) (lf 130306960629957) (lf 130306960629957)) (node (lf 7315742795) (lf 9371765739143089799212) (lf 7315742795) (lf 7315742795))) (node (node (lf 1946263557) (lf 3318163) (lf 134150821412872) (lf 1946263557)) (node (lf 134153036538020) (lf 878307492667850806) (lf 1153035863346249742) (lf 134153036538020)) (node (lf 47834326425623) (lf 7084324430306089467934) (lf 47834326425623) (lf 47834326425623)) (node (lf 130857723298000) (lf 1116998272381616174) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 1269787) (lf 756694358065217564) (lf 138001997414422) (lf 1269787)) (node (lf 12685058205) (lf 1008918477656555596) (lf 140751447654456) (lf 12685058205)) (node (lf 14832803997) (lf 1117009266424315934) (lf 14832803997) (lf 14832803997)) (node (lf 140204310323415) (lf 1135006070466002996) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 88859811084653856798556166) (lf 86866653634590) (lf 1130538759554515012) (lf 88859811084653856798556166)) (node (lf 98531217785703672605851654) (lf 1144052852273938499) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315726437) (lf 900812289685913640) (lf 7315726437) (lf 7315726437)) (node (lf 141304358969537) (lf 7822338327135587500096) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 1597587) (lf 3359035) (lf 9298167936022699835476) (lf 1597587)) (node (lf 131403384971407) (lf 864786790262095907) (lf 17180327944) (lf 131403384971407)) (node (lf 61028197523471) (lf 7527172387765978988572) (lf 61028197523471) (lf 61028197523471)) (node (lf 13429720636300764741676) (lf 918828887218683948) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 918828891447050372) (lf 3260777) (lf 882790748511567884) (lf 918828891447050372)) (node (lf 135252212596902) (lf 1135007172595253302) (lf 891803990382395414) (lf 135252212596902)) (node (lf 16711868617) (lf 7822203200455068467230) (lf 16711868617) (lf 16711868617)) (node (lf 68727329415221) (lf 963865983540903982) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1302559) (lf 864776894858919964) (lf 1130517866685792292) (lf 1302559)) (node (lf 8523341855) (lf 16643637315) (lf 9076861041537218084932) (lf 8523341855)) (node (lf 17114603743) (lf 7084324435803647606824) (lf 17114603743) (lf 17114603743)) (node (lf 141303956283625) (lf 7527136373262611120182) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 8486322024707295297670) (lf 1144003926154002462) (lf 140754334302278) (lf 8486322024707295297670)) (node (lf 57729259970569) (lf 9371657643955939688476) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906676901) (lf 136350716772392) (lf 15906676901) (lf 15906676901)) (node (lf 3227907) (lf 9371900858127027437632) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13221798021) (lf 3162439) (lf 85221681618958) (lf 13221798021)) (node (lf 532525) (lf 136351120121902) (lf 1062963868517138440) (lf 532525)) (node (lf 6510223433) (lf 1008892084881047580) (lf 6510223433) (lf 6510223433)) (node (lf 139104127590573) (lf 9371900847131911159852) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 95668115988618) (lf 3195253) (lf 1130494775464869902) (lf 95668115988618)) (node (lf 1564861) (lf 963875879145463872) (lf 7674728330355460833316) (lf 1564861)) (node (lf 680011) (lf 7822239229252087496734) (lf 680011) (lf 680011)) (node (lf 136905641074869) (lf 1135043457217167406) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1843393) (lf 1008892084880957468) (lf 1130517866820010022) (lf 1843393)) (node (lf 140750441922748) (lf 1135023665269669972) (lf 9076861061328427384936) (lf 140750441922748)) (node (lf 1843421) (lf 7895990182247599030312) (lf 1843421) (lf 1843421)) (node (lf 14020088513050675347516) (lf 918834384776822838) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 57727112224777) (lf 92369916117032) (lf 1130534364192292972) (lf 57727112224777)) (node (lf 1663051) (lf 6641602571436743295004) (lf 1663051) (lf 1663051)) (node (lf 16040927463) (lf 9372080988917983051816) (lf 16040927463) (lf 16040927463)) (node (lf 3326217) (lf 954873077803106376) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4899282953) (lf 3375445) (lf 91269867290632) (lf 4899282953)) (node (lf 64324987412517) (lf 954870335466537012) (lf 7674728317161321299980) (lf 64324987412517)) (node (lf 1744981) (lf 1144050655263965212) (lf 1744981) (lf 1744981)) (node (lf 17114718383) (lf 8264952088618760306734) (lf 17114718383) (lf 17114718383))) (node (node (lf 29139004465171) (lf 3506557) (lf 1130538755930636302) (lf 29139004465171)) (node (lf 1548349) (lf 954873085252239432) (lf 7674728331454972461094) (lf 1548349)) (node (lf 9224371956932425629850) (lf 8265042151815214858270) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 69826975162423) (lf 8265006135112823734324) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 88255274414894044026257412) (lf 783713199668355102) (lf 129752774836280) (lf 88255274414894044026257412)) (node (lf 97926681079912863791333380) (lf 136354475565152) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925349) (lf 7379517376979811090472) (lf 1925349) (lf 1925349)) (node (lf 14093884496544365527102) (lf 9298122883533751631926) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 15772000427) (lf 878297596391964716) (lf 936825693675814920) (lf 15772000427)) (node (lf 59928551661581) (lf 7822203199355556839452) (lf 59928551661581) (lf 59928551661581)) (node (lf 1621353597059530792) (lf 810742496161595436) (lf 1621353597059530792) (lf 1621353597059530792)) (node (lf 3522845) (lf 1144026463994495052) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1138821) (lf 3309867) (lf 136353803845710) (lf 1138821)) (node (lf 1062952877763625100) (lf 136350984929315) (lf 140748494503944) (lf 1062952877763625100)) (node (lf 8117504253868195217548) (lf 1116992773615435804) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040960235) (lf 7822284272944942678060) (lf 16040960235) (lf 16040960235))) (node (node (lf 5167751181) (lf 3490145) (lf 17181138952) (lf 5167751181)) (node (lf 65424767508519) (lf 954863187500105782) (lf 114354578456596) (lf 65424767508519)) (node (lf 12617996332616565440534) (lf 7822194193255813709854) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 1990771) (lf 900815588220796974) (lf 1990771) (lf 1990771))) (node (node (lf 221195) (lf 774704902311346204) (lf 138004547862550) (lf 221195)) (node (lf 16980091037) (lf 136353132675139) (lf 140753998102584) (lf 16980091037)) (node (lf 9298167940976408625308) (lf 1117010365935960094) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 9372063017957968363734) (lf 9371900851529957670964) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 96218610196615) (lf 954870333990141982) (lf 140754334285892) (lf 96218610196615)) (node (lf 1035937878814244998) (lf 6420178592157042720796) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7852630117) (lf 9298059825442386935848) (lf 7852630117) (lf 7852630117)) (node (lf 17249050873) (lf 9298077853035035983936) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1409359877) (lf 3350935) (lf 9372081013107238862932) (lf 1409359877)) (node (lf 1071952929991475342) (lf 918829992434565166) (lf 1071964470836232200) (lf 1071952929991475342)) (node (lf 100949364644900102929432590) (lf 1117002669220233244) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15906726093) (lf 1117004869317263404) (lf 15906726093) (lf 15906726093))) (node (node (lf 1171471) (lf 3195245) (lf 1130517865075179532) (lf 1171471)) (node (lf 31339772813353) (lf 900825483422752832) (lf 1098992666072973334) (lf 31339772813353)) (node (lf 16711950549) (lf 9297942726354516951070) (lf 16711950549) (lf 16711950549)) (node (lf 13724904574675183108148) (lf 1144009971320078382) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 10551960982613777399822) (lf 918820090991370268) (lf 1130534359360454692) (lf 10551960982613777399822)) (node (lf 17114341567) (lf 138551552344142) (lf 9002947965552190685254) (lf 17114341567)) (node (lf 1144037465621446814) (lf 7822194198753371848744) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 1153058410315284712) (lf 8265006136212335362102) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 22542605918217) (lf 878296496611885096) (lf 1130533262801600592) (lf 22542605918217)) (node (lf 12101532530700077006856) (lf 6715371533333206204444) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 9003074085041038983332) (lf 1117009267095404584) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3326211) (lf 9371909865326282195008) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1543577607) (lf 3457353) (lf 138005084799003) (lf 1543577607)) (node (lf 3691421747) (lf 1135002771931029550) (lf 1099005860212703240) (lf 3691421747)) (node (lf 123159329734856) (lf 8265096193911231774748) (lf 123159329734856) (lf 123159329734856)) (node (lf 1957999) (lf 9371909854331165917228) (lf 1957999) (lf 1957999))) (node (node (lf 122889) (lf 3252619) (lf 1130511268139532302) (lf 122889)) (node (lf 2056381) (lf 1008913531800387648) (lf 8781587017975575740452) (lf 2056381)) (node (lf 1810635) (lf 9371765731446508404766) (lf 1810635) (lf 1810635)) (node (lf 134705544077493) (lf 7379517383576880857140) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 319523) (lf 136349911375900) (lf 1130533259983028262) (lf 319523)) (node (lf 614467) (lf 1144030862041055299) (lf 1153055660864077932) (lf 614467)) (node (lf 2105569) (lf 9371729708147047514152) (lf 2105569) (lf 2105569)) (node (lf 141304224719085) (lf 1117004869988352054) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 57728185999369) (lf 1008898681950502947) (lf 1108015258960576620) (lf 57728185999369)) (node (lf 99740291179273090748661770) (lf 774704903049543708) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16577847527) (lf 7527055302971760164908) (lf 16577847527) (lf 16577847527)) (node (lf 3326229) (lf 8265096218100487585864) (lf 3326229) (lf 3326229)))) (node (node (node (lf 5033271307) (lf 3539285) (lf 107762541953032) (lf 5033271307)) (node (lf 64325255864341) (lf 963877534721294388) (lf 9002947933666353479692) (lf 64325255864341)) (node (lf 64327135043605) (lf 6641584558137745408030) (lf 64327135043605) (lf 64327135043605)) (node (lf 16040960233) (lf 7084369475098456277038) (lf 16040960233) (lf 16040960233))) (node (node (lf 46732801187861) (lf 3408255) (lf 137999715434516) (lf 46732801187861)) (node (lf 8389140541) (lf 136352864952392) (lf 1153049059096592422) (lf 8389140541)) (node (lf 8389402717) (lf 7896125284738862252062) (lf 8389402717) (lf 8389402717)) (node (lf 13798732086116386390070) (lf 900818886755680308) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 99517145063557) (lf 810737553727979550) (lf 17181925432) (lf 99517145063557)) (node (lf 117111747289221) (lf 1135030259721961539) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925351) (lf 8264961092519480180776) (lf 1925351) (lf 1925351)) (node (lf 140204310257855) (lf 9371954895824997842998) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 8633859947400709554314) (lf 878301994438541356) (lf 747675606019325960) (lf 8633859947400709554314)) (node (lf 100344827939109294114947084) (lf 9297942725255005323292) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15638257833) (lf 1116991675177533484) (lf 15638257833) (lf 15638257833)) (node (lf 3473695) (lf 9371900864724097204300) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1138823) (lf 3277107) (lf 1135030259721961550) (lf 1138823)) (node (lf 3154436111) (lf 1135001672419401772) (lf 1044926379994693640) (lf 3154436111)) (node (lf 8707854109071898083468) (lf 7527136358968959959068) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15772246187) (lf 9298023798844391161900) (lf 15772246187) (lf 15772246187))) (node (node (lf 112710479093899) (lf 3195235) (lf 76974068498444) (lf 112710479093899)) (node (lf 93696104730989123407855654) (lf 963877534855512118) (lf 140750642249748) (lf 93696104730989123407855654)) (node (lf 14967038151) (lf 9297933719155262193694) (lf 14967038151) (lf 14967038151)) (node (lf 16443662547) (lf 9371846805035894243374) (lf 16443662547) (lf 16443662547))) (node (node (lf 1269899) (lf 878297595318222876) (lf 17181925398) (lf 1269899)) (node (lf 4362592303) (lf 1144026466477916236) (lf 9076689904751377694788) (lf 4362592303)) (node (lf 8523620447) (lf 9298167906335885885470) (lf 8523620447) (lf 8523620447)) (node (lf 9372063017957162926262) (lf 9371909858729212428340) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 127004935774343) (lf 1008893184392585246) (lf 1062958374113345606) (lf 127004935774343)) (node (lf 44535120453701) (lf 7379409283991684235292) (lf 44535120453701) (lf 44535120453701)) (node (lf 7852564517) (lf 7896125290236420390952) (lf 7852564517) (lf 7852564517)) (node (lf 17249050817) (lf 1008911876090347584) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 2483134469) (lf 3506497) (lf 1135043459901522006) (lf 2483134469)) (node (lf 3154485289) (lf 954870335063883822) (lf 936857579513495560) (lf 3154485289)) (node (lf 53331750412365) (lf 7822338307344378200092) (lf 53331750412365) (lf 53331750412365)) (node (lf 130307900154029) (lf 963864884029276204) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 5301854223) (lf 3162479) (lf 1098963530625744908) (lf 5301854223)) (node (lf 1405154423445291048) (lf 918841539252813888) (lf 140753863868438) (lf 1405154423445291048)) (node (lf 2040021) (lf 7527082316872943042590) (lf 2040021) (lf 2040021)) (node (lf 139104664576213) (lf 9371900848231422787630) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1302685) (lf 954848888546943004) (lf 140748495478820) (lf 1302685)) (node (lf 12819226783) (lf 963886874261880899) (lf 9076843028238220197958) (lf 12819226783)) (node (lf 193520556818524) (lf 9297933724652820332584) (lf 193520556818524) (lf 193520556818524)) (node (lf 2072827) (lf 7527172402059630149686) (lf 2072827) (lf 2072827))) (node (node (lf 31338833174537) (lf 819747502097350696) (lf 1130538760359821392) (lf 31338833174537)) (node (lf 14027399367) (lf 756690504540028956) (lf 14027399367) (lf 14027399367)) (node (lf 7047274567) (lf 1117010366607048744) (lf 7047274567) (lf 7047274567)) (node (lf 3449251) (lf 1135043458425126976) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2617368583) (lf 3375437) (lf 85221680726024) (lf 2617368583)) (node (lf 16308936883) (lf 819754099167117364) (lf 140753863868424) (lf 16308936883)) (node (lf 102158438002440724053245970) (lf 8265105201110486532124) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 69826438094895) (lf 1135043457082949676) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 663565) (lf 3449251) (lf 1130517865209397262) (lf 663565)) (node (lf 2056383) (lf 136352529645632) (lf 1153049058962374692) (lf 2056383)) (node (lf 1827019) (lf 7822284265248361283614) (lf 1827019) (lf 1827019)) (node (lf 9150688575524852891828) (lf 1116992775226048564) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 1368227) (lf 1144003926019784732) (lf 140748628738075) (lf 1368227)) (node (lf 1663171) (lf 136353804476502) (lf 1663171) (lf 1663171)) (node (lf 827427) (lf 7527082322370501181480) (lf 827427) (lf 827427)) (node (lf 9445872513900345000124) (lf 136351656296502) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 127554691580068) (lf 136350717468712) (lf 1130538762373087342) (lf 127554691580068)) (node (lf 1053954476615417994) (lf 1116987276057215004) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16577781927) (lf 8264925065921484406828) (lf 16577781927) (lf 16577781927)) (node (lf 3277079) (lf 9298167929425630068808) (lf 3277079) (lf 3277079)))) (node (node (node (lf 13624254603) (lf 3490135) (lf 114359611817992) (lf 13624254603)) (node (lf 93091568025196665124454420) (lf 136351521865763) (lf 7674593210272011567118) (lf 93091568025196665124454420)) (node (lf 14295916741) (lf 7527028273677414498334) (lf 14295916741) (lf 14295916741)) (node (lf 16040927441) (lf 8264961095818015064110) (lf 16040927441) (lf 16040927441))) (node (node (lf 30238650327059) (lf 3539327) (lf 138002668584980) (lf 30238650327059)) (node (lf 4094009373) (lf 1144024264971190339) (lf 936856480001851448) (lf 4094009373)) (node (lf 6241820701) (lf 9371864810638310735902) (lf 6241820701) (lf 6241820701)) (node (lf 140204444672231) (lf 9371846808334429126708) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 125906229502117) (lf 878301993499017246) (lf 1130512371275055172) (lf 125906229502117)) (node (lf 8412670170696942895236) (lf 1144037463741677664) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990891) (lf 7379562412976084877352) (lf 1990891) (lf 1990891)) (node (lf 9445881521099733975230) (lf 7527172407557188288576) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 59926403964941) (lf 900827139401121836) (lf 108856348934152) (lf 59926403964941)) (node (lf 114912724082829) (lf 7527082315773431414812) (lf 114912724082829) (lf 114912724082829)) (node (lf 15638241449) (lf 7379517379178834346028) (lf 15638241449) (lf 15638241449)) (node (lf 3195173) (lf 9371909871923351961676) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1204363) (lf 3424567) (lf 1144052852273938510) (lf 1204363)) (node (lf 61026049810471) (lf 1144021519279570988) (lf 108856349229064) (lf 61026049810471)) (node (lf 61028331806735) (lf 8265006121918684200988) (lf 61028331806735) (lf 61028331806735)) (node (lf 68726792478765) (lf 8265042159511796252716) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 112711552835717) (lf 3342691) (lf 1130493675819008012) (lf 112711552835717)) (node (lf 135802505322663) (lf 136351656099875) (lf 140751447654420) (lf 135802505322663)) (node (lf 14430150857) (lf 7084333437505344225310) (lf 14430150857) (lf 14430150857)) (node (lf 16309182643) (lf 1117004869451481134) (lf 16309182643) (lf 16309182643))) (node (node (lf 10478164998020038606860) (lf 819744752848519196) (lf 1130511269615927332) (lf 10478164998020038606860)) (node (lf 4228309023) (lf 117653516173379) (lf 9002947964452679057476) (lf 4228309023)) (node (lf 6376054815) (lf 9372080983420424912926) (lf 6376054815) (lf 6376054815)) (node (lf 16712130805) (lf 1135043457619820596) (lf 16712130805) (lf 16712130805))) (node (node (lf 127005875298439) (lf 136352529367070) (lf 1130537660177088582) (lf 127005875298439)) (node (lf 44535120453641) (lf 7895918118056491204636) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638241477) (lf 9371864816135868874792) (lf 15638241477) (lf 15638241477)) (node (lf 3162371) (lf 7896161332227578953792) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630814725) (lf 3195205) (lf 1144050659827368032) (lf 4630814725)) (node (lf 385065) (lf 1008901984982138926) (lf 1098987168514752520) (lf 385065)) (node (lf 6510223439) (lf 9298077833243826683932) (lf 6510223439) (lf 6510223439)) (node (lf 16980484301) (lf 1144008871808450604) (lf 16980484301) (lf 16980484301))) (node (node (lf 96217938911367) (lf 3309935) (lf 85221680775182) (lf 96217938911367)) (node (lf 516147) (lf 954868685058244672) (lf 1153012775078117412) (lf 516147)) (node (lf 1117015867253227720) (lf 9371756724247253647390) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 139104933028053) (lf 9371909855430677545006) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1843359) (lf 963856087935901724) (lf 1130511269750145062) (lf 1843359)) (node (lf 4362592313) (lf 1008922877850550356) (lf 1153049061915164752) (lf 4362592313)) (node (lf 1843423) (lf 7084333443002902364200) (lf 1843423) (lf 1843423)) (node (lf 2072701) (lf 8265042165009354391606) (lf 2072701) (lf 2072701))) (node (node (lf 2751766537) (lf 900827139132686376) (lf 1130534363923857512) (lf 2751766537)) (node (lf 128107132035269) (lf 1116985077033926684) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449927719) (lf 9298167911833444024360) (lf 7449927719) (lf 7449927719)) (node (lf 3383707) (lf 8265060189303468556360) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4765048839) (lf 3359055) (lf 10402054152) (lf 4765048839)) (node (lf 8929043885775664726162) (lf 900827139937992756) (lf 738667307118788620) (lf 8929043885775664726162)) (node (lf 16309215443) (lf 1117015863359963164) (lf 16309215443) (lf 16309215443)) (node (lf 17114718443) (lf 7084360467899201519662) (lf 17114718443) (lf 17114718443))) (node (node (lf 1543675923) (lf 3391869) (lf 1130533258372415502) (lf 1543675923)) (node (lf 1400987) (lf 1144019866924638272) (lf 1044926379994841126) (lf 1400987)) (node (lf 2056403) (lf 9298023791147809767454) (lf 2056403) (lf 2056403)) (node (lf 69826975260759) (lf 7527136372163099492404) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 29140078370853) (lf 878294296917508126) (lf 138001997414456) (lf 29140078370853)) (node (lf 55531042086981) (lf 1135024762163740739) (lf 55531042086981) (lf 55531042086981)) (node (lf 876611) (lf 1116991674909098024) (lf 876611) (lf 876611)) (node (lf 69826975227999) (lf 1117009268034928694) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 3154485291) (lf 1144006672784883747) (lf 140754334679156) (lf 3154485291)) (node (lf 59928820162629) (lf 6715398554930970476572) (lf 59928820162629) (lf 59928820162629)) (node (lf 1621353597059760200) (lf 6715425585324827770924) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3391773) (lf 954875276826361932) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1155085) (lf 3440987) (lf 129752774836232) (lf 1155085)) (node (lf 1098981675319574692) (lf 1144013272338382900) (lf 1153029266276384782) (lf 1098981675319574692)) (node (lf 16443416773) (lf 9371702681051725103134) (lf 16443416773) (lf 16443416773)) (node (lf 17248919761) (lf 864786791201767470) (lf 17248919761) (lf 17248919761))) (node (node (lf 47832446984199) (lf 116559171977283) (lf 17181138964) (lf 47832446984199)) (node (lf 12953559213) (lf 954875282128011340) (lf 1044943972181000248) (lf 12953559213)) (node (lf 15101305037) (lf 136350045683742) (lf 15101305037) (lf 15101305037)) (node (lf 136905775308983) (lf 9371864822732938641460) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 8412526037914533249156) (lf 918823944785068062) (lf 1062957274601717828) (lf 8412526037914533249156)) (node (lf 43435608825863) (lf 139654621061246) (lf 43435608825863) (lf 43435608825863)) (node (lf 1990819) (lf 8265006128515753967656) (lf 1990819) (lf 1990819)) (node (lf 17249067261) (lf 1117002671636152384) (lf 17249067261) (lf 17249067261))) (node (node (lf 95119232770189) (lf 954857684640227372) (lf 91262015422472) (lf 95119232770189)) (node (lf 121510062301381) (lf 1116991674103791644) (lf 121510062301381) (lf 121510062301381)) (node (lf 15638012073) (lf 7896026213243641315372) (lf 15638012073) (lf 15638012073)) (node (lf 3326245) (lf 1135043459230433356) (lf 3326245) (lf 3326245)))))))
set_option maxRecDepth 524288 in
private def p39603 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xdd41bb802908120fec22e94c8834f055c2e494a10d1208a4a6381a6a943449489385f70bfe532c96394a900a619d42a792cf0b7a5282a65c07506a601141ba837708120fec23b94c989ce04cc06154c780ea0634062429f8de6160a14ec29d053e0b92a62c82f11a9530e46d88970ac5210e0ab81a48f5b1eb442148cb91b2232a1dac5cb076a167c30154c183924b02a5fc14f00a2512e2e1944aa97b086432e54bb869600cc1b454b98d2a1d3c36852d58cf64b52a5bc7df0fd552d60f582e4a967172c1aa83bb071d52c60a785c5031152be39692d4a95b0d34a4992a4a957181432d54a9805e4a2aa53c217030d1c8639092d4a92b52544045481851a09bc4009480a94b003400e85a908fe0ddaa51c84711b21f0403454a180d20d2c3e187c711b620bc41f884d06d20e242338483097d527e26b840ca93b17941c3942d1141526e10c8186a93309bc07a53c780ca4f1a41cc3531071525e14a9480a92b20bc45585e0a92717042458388a92351cc029948f9152523603482a9910e1f12153c2a705a20aa2a45c59d0e56180aa12c14d2849522636882570da952060a79480a90f19b43c28776a90b053c0db8187290750fc03454818b72016c0c4438b86aa0e2aa3fc14f01be0a340c487d7820a201445e87d6a8fb018c1c7428782de0a0e14382c905054ebe03293aea8f751e477582f91bc151e617782e905d637c2a3bc4d109960cd43bb54758df64fea36dc0b7017231b236ac6db0ad21b52a39c5b70bc951c62d68180a8df01d4051546d8d2a1b4aa35c08f24d951a619882a0a8cf20bc45554658d2a5162a31c075014d518639c87370f391c5e34a86d68e271c4c2b88716a8bf0cac9e0545d818a079403a820c905b0b1441d882ca8b70a64478881f91ae207aa2cc5cf0ed61c42a2bc207041e0794052545580ea0292a29c11702220292a28c45b0d41231e46d88c6a89f01d4061544d82b20794014544b851e0622a24c01b0b05511e2e28387869a0e1aa22c34d00be0e22a21c25305c951060ab85d30b0550fe06487c08fef1fdc46d87c29027233c409543d8bc6061ca1dc0c911414fd600c93f4a8730ea41ce9074a86f078c1155435a2d609ac87e486b91ae21aa46fc5830e761a6c27347b591be1ed4a19c88b0a6d50c6277874486cf0d2c1b3542f8fea50b646c8846a8570a3c6b34163829a058a3a3c7330e8d509e39d9426a8530d2c2c583a306cd509e34b84e6a84b09ac2c6803b02c9200615b880111b22082a11c6cd0ead50861e484ed07d5507e2958134815b14b419d8778815302a400780aca83b1ce4294870b0eed506e0858323017604baa0cc5fb08921a32a0bc6c90d6e160aa0ac2f90c461d2a3c6c88f112220da3acc739065e149c3c687770b9e0c0c28087590c1e1e921f9c52728290fb61f684c307e5505639c878d28270cbc3bc541189221edc3f6540f8a121d623d2c7370eae1d6434a85a30b051e8e00587a50f45503630983d6a81701dc1fb80a6a8131ce4379877709aa1a82a03c5390ece50164758888a8070ce43bd54018b3e0dc29ffc5b30bcd4ff62c68162a7f70cd43ba53f989320e429fbc53102914fd600f80c2a7e711dc23d84e6a7e3096c17253ef8a06104a9f6c25305454fae9ee8822a6af4d5c61e808f17ad1dee39c877a904b22f441253e986a605540238028a7cf16942038370a7cb4f8c2f247cb91b61f2a45bc8d9116d232617e81488f5b1eb446450e1a1c6438427353e3a7ba228a9f0c5ad008e0dd29efc88710854f7646d87f68fff172c9ec47b18f621ffa03ec11700f94e8e03d80c28fd34e8c3f453db86aa0e329ecc355071d4f5e2e893d58bb208b29e3c355278d4f4e13c85ab0d321b629e8c5190a4638e29e1d3c30fd14f3e3278230a79b10ac9e5c7b90fdd4dae33f83468f7f1efc3f447458e661d12431d36b10c54f2639c81a70ba6175c3bd53c78bb20e3a9e2c157034d4f0e4768888a783078c118485f8f7e217a9dfc35507254ef69d28538a7770d542ec8392a773116424053b791da217a3e6c8bd0f9922c646788b0a76b1a5436853b38e6e1d629d8c8db107d4ebe2ec81a4a75b2224438c8ed10e14eae327842ea7531f7c44547b98f72218a3dfc7bf274f222429c53a5a6ce222a9d1c8ed11b921de44888768f6f1edc43a53a18282334a9cdd39b19c205045d3539b827a4e6a9cfc2ff27094e7640d88d70fc14e6e09b8c248eeb1ce43ba53998bca4e5e41f88db11454e56089811701854e4e40d88d711c54e460f1822ca71f078c324816d040d4e362b28710a7171eec473538980fe186c9c2538782b2056c172538583c6082a9c1c2cb04594e0639b830d0c961d6a44ac73311294dfe9b68340a6fb20cc3efc8e10fbd4dee18281e302d24de42028206a6f305a418282049033238440c537786ae0d64273537584a64dc29b9c2ef05da30c29b8c1e3060a0b929b7c10909fa04729b6d3671065225627e8748907316a41bb40c991b22002063c0c7002e03223dec7bd10711e863d088950ac54dae46188f2a6d305bc0eb536791c2237a9b2c83126c723b43f4536191ea1fc644887f091d723b4475535f80fe082a9aec305040d4d6e47588ed10614d6628a851919fd1eee3dd87e4a6af022c0468e2ea6ab145429c5353821213c4176811c8a7b042c28c8319025914ee29e84c10a75) (ReplayFast.packedGroup 6 0x205a407c8e1101d0106470804090b3238442c482b91da20aa40ec8ed1039203645e880c90fb22f446843cf919e0f3a405c8cf1015205646d881484a3236c12847b391b61eca22bc8d908ad1e7e46c879e8ac7227c2b1487b913a158a432c89b0ac5215644c856289932214264485390fe1322428c881099120ae43d84c89053220c264481790fa132222bc86508ad0f3e42983ce902b21441e7481190aa0f3a162c82b0589203e41482c484a32054128480d902e09420f0c80f03c1202e40681e08f67202c0f047a990220782020c7b30081002e3d4800a8f4f1e9c005479f8f3e002a3d5c7ab00151ebe3d7800aa8a317441c5544b80b2512aa23c05f296150fe1aa947ca87b0554a3854258e765142a0fc05f288d5076089941ea81b0d5ca06540f8e6e503aa0dc5232835504e0e29424a80f1ce4a0953e786a64f9aa00c3532801039608a80e48d431cec35041ef82b207ba3b9c7390ee51dde39c87768ef31ce43bc41a382ae068a1ebc35707ad04960888124830305540c0417f82aa05fa0bdc15502f505f60aa817c8343055c0d0437386a60dca1bcc35306f1186639e86188eaf1cdc3ab47558e6e1d523a9c7370ea50e461aa839084bf056c12f446586b2119209ac11302691d6e39b875a912b0bec44a437586a60dd21b8c35306e14f8619a941c815b1ce4056538186a64f829bac50927014b4e2018374a5a30b6416982a2841f00a42b981a2831316e40a792a50311082610482cb041d0e361aa848307194b1e0da92c6a59f17449ec44098b4a1022965c33126e91f963f282c5112220aa404c82f10114b260e585e29157173c45552c7829e0864a1e52c18a52500a43ac1b929011246264887509214aee0dc8721254b50ec2f2528b88e249d6445886991c221a2931c03300d10da61a58368a413053c0c448ab8ed61c3a3e2c5a329711a3e01780688727053ca4d41a5872612ac1c9868f24124a2c25e802f25820d540d281cd0bba4a9402787c5074e4b1c96483910bb2174495d948125a21ca434547c586aa06940e680690f8e1f1441788871156201c9ff9263259e17441c85263834a019403192bb28fe49d21c9d209034a0e4c1ca868f24c6073496092cb09324b4c95282911ae24f1c15352cba41206941c983a7258e0e543479263039a4a2c9608355254a4b241c885d50bb24b4c15382911ae14b260d28065294a4aeca4092d087274824931868f251606940e6943f254a00bc0d281cd009e01a43e3882f11560e4c96992cb1b190e4e01781a5039a013c03483550baa4b2495d8065072521d643a88d710fd4b2e0d281cd25954b260d285b90f8a221c4039407259151fe2dc94a6a8cf01dc273543f89523632a03c063277d4eee2c585b30bc54b26a5392748d1f4b2490481a50742073434787c7105e22ac0d285b70bcd1a3e02981a50742073434753af80ca4eea965c1a507664b1c2c583950b6a178a931c1a50bba076a1c7d4670f8d06960d2920886ef0d541c741a586ee069403194c6912f19742b188b911b6225a423c05b28fd0e3e1ca838e8f9f06dc02885c3108d06961bb81a5072a1ffc96543fb8a2e501a003c5bb000d0dde90487cf07f6003400e92c9034a0e54965839b258e167c25b83768f9f1f3c90451278c0a1972457c8db115d1f3e96483fb275e1f3a1fdc3fb295e4b2a892c59508de1aba466c1b710030a3c40087209177233c45d482783fa16441f394c88fb7014c06f87d7852a122c3eb94b087f74b241fd92090f9f4b040d2839525960e6c0e992c70b3e180c2e492d30f9e4a921fdc3fb2959041647688270589001e30286f1119a235446d882f112e1f6c2b1800702091f3e24585c1034a0e54965839b29524b1c1a9859f0f9e0ddc02294ca8f9f0a4423f912525a21f3c348882f11aa1bc21fdd2cb034a0e54904839b258e167c1fd512588ce11fc94592d101be52621fdd127224a034c1fd9262834b0694a1f8063295b49d40679208a87f50fc0d254a7829e06cca5354a18d2a1c3aa25c5bd084e0e1aa1fd2a524124b24960804b29524ebc95d81b727f301a4a1f92cca75f0184a6352cd851a52c20d2c1a5241123060ab93ae908f1c8434886f1298a20223e8c6ff054d196e1a983768aaf23643e841a5a59652cc0d243c18aae15441468188834b196c0d285850e564b442c78595259a4b1c1e094cb08130d4c02284088cb7530496481a5019e034c93a926300ea014c2a894a900d21f1c3e093f9105e236495d884d11821f44a5692d301860314093821104524a9432d82890202037c945465ba59e15542a883890906154c389875d0cb50696a6081a48e43053ca2541a5a94206943908846a997034c93154c98c0a189a0d2d4c10349531e0679274834b0694a50d4b325914fe60a787c5110e201c9fc41a5834a211e9698053295a211c46c87c12952520e0298068907f20fc46d92d58f8601a2204c40b06e9069696a8409034a4aeca5480512582520ca58828d25494fe60c38211018906960d28409a592069e1aa85c907764fe20d2c157259a172402981a70346069414492a508121a3ea54806888130844029834d0b921f0c3e387c111b620bc46c8897109a23043e880cf01a649d49318229259e18142de865b07121d74241944f0e1e049c3478101000e158a0d3c0cf01a649d40d3926287f701d40ab8353008a)) (q (ReplayFast.packedGroup 6 0x53ee1e4842ca9f3018401454f78c824ecaa7ac85d0a6553ce193876529df4d8409754ed8baa0e2aa75d4270dad533e32b8766a9474e4c13a48638ece218c216549d85b2081aa47c2d3040d50ee4358470a81b0cac118447988f2139a9f5c52106fa1ba4229848ca6a31ba43b2426784ce04129a6c2f109e6024c090c0ef02414d2e42d87e290ef21dc47a53478dba1d92417c82f11cd4cee2d5817aa6170f5c27352a791ca216c1f752a18dba0a92944c18d045549563dc842aa3ff16840bd47cd8f9a495402f805d23fd49563e6921300b648023e6c04f00a2014c95343bfa9d209b49f540dd8f9a03721bbc5c5030d037692a94ef077e4cec9a380dd0ba253ac031837724aa4a84017930b055222a494443bfa4aa53b41df52d380c24b4a1dfd255268e0e8498582a911524d1c92a83a10b6e0efa985d30b00d249529a0c063259d16562378594a64f1ee4428488f8b5a0ef444748d780c2235a978c28d05694b66021817c877316b41dc47cd8f9a037295ac1a32596210a944d255039a1542439c87309190dce0228372a4e716b40238378a39b01dca0651cb876e4f623e6c67526a1179e30a81ee8aaf15dc2b386d6806f16342d993e5006d0efe98585e681bb037493980d324a90ee6023865a82cb125c24a84e681bb0ee49a3930b24aa03741ca83a907420e9c9a0933b264e011420191d127020dcc2c285a925b2119c9a6803125424ad413880df0f9a059206ed25529de0ee49a380dd25b21634978934b0b664c2c8e6925481bb4bc4985925501ba4a24026806901ba4a241df933b26960ee49a385b326161f0415488b711524aec2f193270aa61614a4091d1083e4d0206ec04302aa4bc41df933b06aa0ee49a3930b24aa01d4031802901ba513c093943b00d21f0406485572396120c08192b4a87753bc92a51cb80c6495406293bf042217648e552f1877e4cec1dc9255006200cc96c93270b5a1a1c8e8c3b1111d473e2c591cda91e178a8e5c41725e120fe2c594f2877f4954a7683bf264e472c41f9340a3974954029934b07724d1c2d9930b0836528c1c3483f877a1534201844e8f8716cc20d949c877f4954029930b107e0ee49a3858b24aa014c03f934b0b664c2c8e591cf00d21f04a16838707121084212841b29e50ee692a80d926820f0c92a80d92682034c93983bf264e00cca7583b92676533c98587c300864b642cc91cd06ce0f642a6844ea39b495401994cf00a620fa3e1d25501b24d040699273077e4c9c01994eb07724ceca678053261601a492a80d92682034c93983bf264e00cca7583b92676533c029807526164d2c8e891cd0f861f049d893dd01920e4c9788061299a4b642cc943a877f167c1df888f808a223aa79c36906ce13cc22983ef29e3216c42854ef809e4ad2a66c1d129990e4e2df8392a9d753ac94454ed805e4a82a74c26d29d153ae06792548773172c1dc54e98b2e0592a73c3d10c31539612982a4a7d74fac15b47cd8f9a03d2a67d255299e0e6c022932687730ee4a1f54e38bb2068aa67d255072a0e7c1cd94cea6174c2c0e49254a9c30e742f15399a7320d9a01bc03703f2058aa6fc03d04d60592a6ec05b051a4822a6dc5ab02fd536612983310549535e2b293d8a9ab15940be54d3860a4e12a68c5a102f9533e9a093270b3e223aa66c5cd0b42532e42181a302fe4b2c0be54c78b5a05faa62c2d304151fee2d6817c8f9b1f343fd543b82c60d9c0f8943aa59b16e496644178b7206ec0c344118822133c20b54c18c861a1a969c2290ba64f1246bc22911ad238696988e0a9730ccc15254b18e3252be231869d01c952b606f8100a953222429b54a786520d1aa4dc537102e222aa4cc25304f9524e2eb81a2914f1bc443e88a6a92307ac2c1548581ca00a2a40c21b0cb922160d88884a8530f7ca14547f8a021d4a2efc5870bbd51f62e893bea59b4b3402b54718d2a1c6c455543b87b2029aa11c5890bc9238601c88e08b2b16541b45421a72e0d9246cc58b113d17a646c92c3036a4ae22a8c5e90aa2179aa0ac7150e1e0ccc9fec52d02694f26092814880fb0f4c03e52d3a72e4aea966d43b25754b1e95d858b007a228c9d88368a57b16dc1c3405780ae085c2dc8186a577162c2f148ed8ba20e42470c3e12851236e2c485e88bf317e4392872b0d42160a46cc1cb03624af246bc5d30345002e3e6800a91a317641c848cf8b960e42466c4f10a6d230e0289484917b0e84a48489f8b724b1a44ec5872591226e2dc92ba9133014446647d780be1f5a448c1572791223e1a992d28f9f0a3c3e743c180b60f02443c34d2925221602f92cc910705349fe48818e66505243fc73728451d663ac83f2907710dca10411d82120472094c10b025104be085812e8e9b1ccc3a64167829a059a0b2c14d02c9047e084811e82430424090411b8212046a1b2c34b06c904c60858130825b042c096412b821604aa0c5c14f03150e261a68388830f053c0c347698e6a1da23b2c7350ec91d8e39a87628e931ccc3a44385869a0e123a5c7330e951d9e39a87668f8b1c6c3e247f390761fca3f3c83b0fcd20a6448882890bb2244447482f912221723d4c82f0f511ebe41787ae8f8f20bc3e34811910e20423d5c8870f55212e443884a8fb3221c3ec485b9186216a427c8c3109d1f2646187c89037235c40d481791c2) (q (ReplayFast.packedGroup 6 0x20c85b80432182019416f82d5272a411a860c0652b86571486a50bf819e42fa823c23103b6414a272c4e509b6134c270939521c1220e089944e8f63162c083c5b90bc50136041907f020e01340158033006200bc3d8840b21e51ec608881170156080c876404da24a41fc0888117009a036405290ab0146220c0f88203108a1ec40d2488387b2459c8bf404da0fe44940068883208e0f6402693b122ce03648bf48838086003489281f1009a4f7444180cf272a4302026d2d5022e044c0298051009a4504ae090d0a08f044405447b18f62220a083c08320fe139426d84d309c2033c06c9121020e43848d890ab107f00349ca4425910650bc1c341078b6e449483f8111020e45fca2980a90056011402181f1223a16349f241078b6e014c03f9125020e044c01993bb0b16228c45093b1285a0d9c1c3838907b210942109453107e0034a279046a243449483f81112336464420290ab25e202a4015804322e607c489093bb27c6220a8bfc405081645e28b3c58b06cd44b6860944b22591006339907e87630ec42005163a77a1d2a200c4012701449683f9125229a44940d4808320f644340e09062a29b07348b151378e4a180a892d1250352020c886c04322194496aef81bf0cf644da3ebc7d720f6419c0dc906aa2271c2c15547ad8f5a4492886c5a7040605f286ec0ef129142ae2029452a0ff41fc8bf90ab235a4bc4041507fa226443483f806121b94436a71911320fe00cc9b2910d229a41fc8cb81b300964fe48b35365a6ca41faa71d07f0736465c9b2d11300c64372978c0450806514a939c2df059a044408b80a50152010c103514987360e1a889d07f272a437606790dca16f045408b815700ca00a2855c0d920fd429e25a9272a14712e4252838aa1431494097509b80c656ca84ac4fd05f61d2a849c0fd0dd2444a843d3650681414e03294e2910b13f43a548258222201608981488faf06cc0e691488f971f9c474874a81eb0cf40a4400b801603d215ac281030103ce08288888107020c06680cf20a5020ead4808320a6424caea806300c242ac850909b0366428c4428805100e209415490a300960444089854d02920cf484a92f1005e09bc03490b7072a0e6ca5290a68107034c82b80d32b520184833814f00c641cc1a6905f01ae41dc02582df059a044416a82db02261534ae8814920b641ac150833d01be00d40d8828d110a1f5c401880521161f2c3d188250102020c15a80f3179209bc233820b0f8a421aaf7c5c5108d57b665480b919f557ae2db92baabd31bfc15255e78efa1d5aaf2c5b7073a2382af1c26d1a45578635886a0abbf19ec84751638392458aaeec2ad068157661ca92cf2bba0e9c1d095d8abbb41cc1cc906ea1ab033c86a55dbabb60e9c1d49178abb741dc1d1906ea7ab0b7c16a81170226032c9ea943eabb357148b955d78aee1932aeac0d901a642b2ae9c67f2ba30b3408882d5022615341a38148ab9f19c484755cd80a60e22ae5c60f288157262d283bd08020dd2ae3c1c300d156a6ad49053272a033482b5473873251caae2c5d1239556a606995a8ab87045c08995c18452032a459c8b327be0d9aadfc0c3046156f628c9574ab7712dc71755b98b9a068aadbc499054956d610c90e0ab67045c08980caab6317fc1e255af86320d02ad6d5ad07c60f7c85355ada15a0f9c8bc55ab83f256aa9f2d3e5110556ae4fc808d122156a608b8113019e030c849487f8a0a0c2443f55a78126047aad2c18d03b118ee317863b0b0554c63c79530ab471e3c187850d2ac24ecc3589594906b06442ed481f903e20d2ad0c73d0c26139aacfc15902ae08aaacec5170e6a04242788816ab3707a4118559986a60d5c206559789da0fbaacac6390c5a160aac9c6b90d96160aac8c5130a2e3ebaac7c5710aca1b5aac6c63f0829562e0c6946903b20b6433a822cab1313c4ab8558789e255c4ac2d3a90a6d560e21f85152b0313c4abfd5712afb4ea429c557b816e10fc09793c30a7555e62d4865b2aef02740925575825e55ce9e18536aae30bdc045811eaadf145c28c8ce0aadb4c6c922839b265555ae1cb83a5243d55a61d283a324a5559e991923507524c92ab2c18d045d558e0c982a6aac30c3c3ab555fa39a139aaaec50d2a61556e031849aaab3063c0e955578326074a119c6f90a521dda117c23305a608ba440c4ed277a2202aaac63f0819554e229882aaaa3063415347898f12553e3339546aa9b1c2c1524f419de60ab47a0554b831a5526968822caa8f0ce43bc554591e21d92aa1c5ab02f9550623080e4aa7f0c0c9d95525aa4a238aa9ec3270a4a1d9aa9dc5a702f94f3e05793ce82f7169c0bd55398df61dda9c9d39304e554de0c6822caa6b16ac2d3875aaa67188c27c874caa630c3c9d9552f89f22202a51c6ad294554b63c2952b8cce51d2a94c5fd03b50fbe1e483eeaa4f1b043ab552590d611d2a91c19928d154863d5887aaa3f18f43188582aa3b0c6c3b2551b85ea1ab43a4550b861a542aa8cc1e3067208c2a8bc16904f954561298280aa274db43a454a385ea528c3a45511903e1fb2a85c5012a15543e3338339045a0184118550d91d61d9a22ec45d01c921be3f3886eaa171e54a7b5509a6ce1d22a83c2052a0b169c0bf550385f613f430d874aaa0305a413f54ff8d460a02a7ec185052d) (ReplayFast.packedGroup 6 0x57fe05b8523025d5756296833b0ef557463358582ab83538cae08f18ab871c0c2c155c19dce5704ae8861b14e229d478d87852b86575482f87eb0de61bdc78188592a3e18ec6f68efb09f257f604783ef88720fbaae0cee70bf61e14ae055fb83ce539a9bfc31526fd57e63de8340abef091c6f655f58a3e04baaf9c2491ab957c63ef9062abbf0c2c050820aabb719a4a7355d9861602849c255d58cce0ce489087791e0632e428895d3816e04baae8c2411ccd573e3338684ab870c5c18c8e67224232e2ae0c2410d0a199c73354e3a9c63c72ad9c33305c9569e0b49597a16e09f2a71d4e3207d56362ff94e0aaf303f428f812ca9c73ed42fd95792b1a09246e0861b16ee2dcc120824700563b1472a86310c7a538aac6cb7716e61ad41248241048e37047628e5502d2547cabdc19103a955e6a988fb4aac305c40ed554d89fa55c2a99d48d0d0954c61248241048e37047628e5502d2078c9ae551b8b0653cc0cd82a2aa0305c42c1420d85b20832a7cc6a5298553ce37a86fd0b05538e9f182d1228952e612994b8a9c305a40ed54df860a05dca59c1e3040d523633086650b050fee39a83faa1db0cac87654498a2a55ea3e1c39d0f8550f62db94e091c30e8c470519b8b52466aa17c5b30bbd45260299148a8230cd4aa653fd886e565a9fcc5092b194fa629294f2a7cb0c1c14053e3860a540201bc1c1006d115e1a88456901b054c406425182a609420f0c15103c11ea60a887a89017054440547b382a21eca1e7c34f079d20561a7881490230d3c40853d585ee4b32944c525251146a619091a8a1830c24860508b85f6422a1bbc05f06ed4e0e2869530a6d713d4a8d4595807a16529b2c2f92a65015e0da8056910f01744435127884e16f410d91268ff7011c3fd53518a1a5582468c06511a14bc6023943ca5ab0ce4335819127214b3627d95a6a54b4e042048204a5130c9c3b251eda6ce53fc44a51b186121b3414051ad831a51a28d4c51d26a1466e1b8850b2af1465e27b9570a32314949b188eb025a0a443b2506389f6418a8bfc5170a6d45ce0f1830b040a026c04a9559005145168a085830e76095c9b85141832219949c85137850609f434c82550b061994855512d8f16501a892c51311994486333878501594476a08812ca1e70b1c103400b80d600d400550eda7060d1a86ac53721a350143b250cd86624a22864c52d06761dda862c333054143063608754a16f0b641648169040d42ae116823100ea53e284dc305293a09fa847c30502d25274a80508b89fa047a841c2d3058e41be321820aa0cf192ca075063811a047a82fc3390cce1dd214fc6f7053d416e19d852d015a1ddc331829ea08f05a414148eda8c246ea203c33b27f90fe61fc840709cd23662d195ca917b00cc2c588bc913f00c42c688bc882f014420b48838bae210a2ccc5c9226d13968f781ab23d910966a582411b01101608a8117113d100624c8712830f4a940c34189851a062216ac6bf0ead00ae015912505aa0e5420083b320de0eec83d8355080a42dc041905b0086418c21290832776228c9ee8598884b00acae7907e880b0ecc83783bb20f60e5483385b9259a4aec82b88a10192426c108818700b6417a16ac2d50056020c83f84090802101483d95d32bb51016041904711050b560158083080241fc202907b09ca411c82b95d320ee0d5416f82d5216e419c11582170cde420c20f8e8e880b00ac83f8083081241bc2009125084a162c00688d911464eec2f190830b6a23b424c908a880341fc166811105aa044c200854d26d60522200c02b0802101483f8083081241bc2c590730b6e449483b94e11146109446cd3dd0086416c8318599a82641aa212c083110641fa202d08f005641ea200c395211e00ac83f8405010641cc83d906700be1004978867320de23648414401a11e020c83f8401078910161ca908f0056449483f8111010641cc83d85b7084a4bc4202888320de02a402192bb03e2418c45193dd0b31109683d90730b6e055c1ca912520fe04540888117078a41dc1a98045081600a4055804b00c207c4101905720b6418c20e803b0849166601f859902c5423e83f867b0056423a441c111022e028c41fc643014913960318882805700ac83f8083215643b4041883f09ca044c85fc061289d20fe16f82d5022608b406384e581b24352026c01d289100ae00695a900860114015804d224a41fc27290ed219a20fc8688053218242fc86280690ffa1f04a16912ca183033c86447fda18252343fe50d1819e4342876c04d0cde41fa86cc4db05aa1e043bc50cd801a56a4022867d219a0e6c1d29190a19b45cc1cf9178a1831664a6f5047801a1ffa272c04d001a52ca026d07f010601341ca840909ca0e841d395db22e6411c00695d927aa4312823d0ab20fd227e0aa80430051013602684e58106044c272800d019e513c86c44e5a0fe036485591a8880301142059452809b036404184e5208e1004041804d01b213948238355113e42dc02290cc913f020c02680d909ca411c83f8115022e43349f490c1034a46c48a2858d113d43369ca90c5819e4332860c5a523a1411e83f917f001a514a272c0d9009a020c83f84e5001a018c85590d489cb0364272840188024e5486a44e5a08e162c9ca80cf218a139444fc051113d411e06c804d06aa)))) (q (q (ReplayFast.packedGroup 6 0x124cb5582530cce46b412993e5060e09f42d5966b002a05f2249c7a900da23c439f826129c65aac09b8667048e380470f8e5119264f4471c95d30f0a4b0405b87ef0fda417c72487b90f6e1b7424955d399264f44ae948f180da1ea4478969384a646b4b0d5675a6c204b2b2cd2a1251123c60a4806d2d36091c70088f10fba23ac9f5d1a91c9212ac72848f18f520cdc036969b2cea091c5ea84fd1c022824506875d05de1cfc831908b1c5a01fc06b80d32d625a4c72896972cb24fac478565991ba23acb5953eb8e96590430d828302de5ae4b2548f1a83a5964b5988f10f6e4fac25b8e40ad73095422e80e52d6f0ee4b5ac4cd09ba1052b59d1a909565962b58c449249a12f43ce569b80da5a6cb55c2471ca95a6e3d4806d048e5a6c0a456a38bfa1a12b4dd1211ca159de12a845caceb01b4b0d5659ad36315ab12c15b2c754d1e0f183390cce417cb1485d7272144de33380ac80db589418287a9049201b4088913704a60cc496593e504fa1cec39e85ab02aa05a44ea8583291a066c9c851378636078c18282ef268e05a49bc96590506081c13e809b11ba23a42d1863102b60b443de913706822a748c8813713314d1e182962b05de35bc6cc84f9026e31ecb1e8749268e1a8c16893e4ac7b0c6cb515347860a58ac6cc84f913a21d2c3a4861b0d46537c9f282dd04ae58f2036c31b05de01b412991ad04a62ef4b3288ef268d4f3ea9e93cf21414d1e19893471b4901b618d81e3060a0bbc036816926f2081c03f861b0c8618c431e802b2c7e1d2c46e88e711d21eec3de908b2cea0d044a489452322451419b8ba080db0c6c10882ef177a35bc0369665068223bc8d48db5095659dab1ed65913aa5aaca46861b2c794d1e1528521268d5abe03f96ad8e964e2c8455665a6ce1f7c27e908b0e9601fc30d94d2ac4b1ea41829665022258945b98b77049254c46e086310c7a05a48a2965b85a209f2b12c3052c56044417787390672199cb2a965b2c7a4e1c30d86310c7a04dcb1282492d5623a43de83412cee2dac8a256ab8e96596427c8d98accb0bbcb328c6309fa54c430d86430e963ff447387bb20c559963d481e305de1ce419c86672a325a1c9c881570492596cb3296ab11ce0c54b1287bb153a35bcb3a964b013e4de2b55c66706724e440ab965503c60c14177966511ce23a43dd87bd068259dc0b49379040e01fc30d86310c7a422c015894922895996b32866706724e440f195d50bae5964b1456a98e7a079c17256a7860a05dc362827e8f531ea4b115609ac124282b09c5252c255a963278686ad472374474968da32257e23d4c2411d825a3cb01406d89fa0c140f888332d1a1f7c9b3908b20c622543a5806d0b1e1ea2b2cc30502d25962b15c0a12c555a8612b827cad3f05dc3628282ad3b1e14a3a449381fa5a541be84c709255a6eaa68e48ad33375caa68beaad2f38e4aa68c46ad2b10f41be842aad2730b4aa68e1ead23113c344565984fa0a0c85b86a32cb15a3e2fe94e0916b31ecb408db48f5318243d488b50c4d5a3641988310e6604248f6824d02095a2e191812ead134d9c3a55687822a09549b8564b817e592aafec175050520bea97882f2bf95a162858f8aacd7094c088830727ca09f42d5962702fa500c021966aad0758b47095681816a0c8cafa567f82920cd439c8113218a0b9420381e52cfb01840625679a7162252ae0c23f1d09538eae094e32cf159ee0578406acf3588cac69602acef36f41588f6aaceb30348318f4cace72fac8318e9cace305d4a2a5669860a557e0ff827c8247048c050955eaccf47b43f556618da20a02b1ed4df2c79538eb3084bd29c65704b3496672cdf091c72856678cce0ce418281e32a32599ca878149280659b6a27966b89960492b34c6672baa0ce41238e512ccf078c9c885d72b1a58a2b32c66703c65464a87944f29a64de430d86431b32582c6d28bbd2c7e1f8c046885b07dd5986a7195c12cb65982b31c30727ca049413e809d2a855986b0d965f8bfe5692b2ec36b0821596e129866706721ce40f193712a32543c9ca55d39926574c71c56598c361d1aafec4f90c4657f2b2bc46f258d59563c2905f0dee199ca3a91210672078ca8c96292a1e594ea279378aca3183c103489191220184203564f80fe422ab26c2d905960b7ca48564b817a00a2b24c2d905960a02b23c2570d411eb63d68594ac8b28245068582ac87095c35a9408ac831a8c3638749112a13d4627563f89f213f461d52c18df24b02b1ec1e3060a4e4411894d3040e055c03a806124e605a40ba94cb26e215ccb1dc255005158e60bb8206ac6f04440a456358d8a1cbab19c30526e24e1c12b8582ac63384c11d8e848f970be427e87cb2a9958be1f78f96ac5b09146bf562b8a160492ae1c7092b8558a6116961d0461589e19c87390e121c0ca48d38729220b92b12c319062a3322b11c2412c43091c6eb561f808651baae9c3192ba558760308842ac3709241238d32ac333a1411f8d7eac2f01342c180230189585612b82e4ac2702d4097412981fa04a2b08cc4f20c63fa2b07c5690aca1c52106c20d05091fe645887f8ac1b0b949c381e70b055826b048ea9016e32aab05cd9920c62ef2b04c0b5017233f236dc6db1b49581e1208ec0ac0b01141bc5603849209046a4469b8d36160ab00c07903dd) (q (ReplayFast.packedGroup 6 0x2b3c83dd6372dc141deb6e87d7159e2b2c36d939102265b8280cd2530382483a3ebc7d70db6596c80c96af02ae05044a481e3060a05a4103861b00565b7a80cc13d060a1b6c1a387d702ae596c0a090190332066ca6f878b20ae26644a48b77164a0c9c2929076a0af5b8c39d873d0b05406636d8141027a0c141a3965b20ae1e2c68c8f6f203259946315077816e5c443f5812ea0d7453483d81cb20d5415eb2d86db027a0c141a381412e0e5c543eb815703c65c3400e8061046219d433c96e1229a41dc0689056ae1b0504421866528be02bc68a832721421facb888c5eac4f0e6491b47d7ae1a0c1436d8347027a078c11593912e2e589c00e801b0f1619d4b7087d71b815c1e63d8d6f177a3694b32c31f05f657fcb3287eaac4f589c9ca9706ac4f078c182873901864e54a278023040a05dcb135717a7225bac4ca899918f619d43eb96e0add70c9cb755715860a5c4e3cc8346ae230becb32570f84a60a82b83cb7716e65b82b56c2fb09fa5ab2b82c8e90e9920fe41f8204adff237447591a88db75b7436d96ff2c3205a45658acf060a09f40ed8257216e1734a8f56ffae1a5b74b0c86dbacb60c14b8386db02d25abca4c8169060a0d1c0ed85cd278a0504b7f93e30e4e317ab7fc00d002e0b6412b90b726f2166c052863700991b6eb2d813d0db55bce83681cb20f91b6e182834702825bcc12982a50dba1b6c5f58cab23da23bc944878b1d891b6e182834702825bcc12982a5047e1b6a45ac3052dfd1b6e36e8253116a1b6c63d870b27d23702b79d7051d821e1c25596f2ae0f5c1cb86c16903a55abe0b4830504fa13f417d82d9216e4de430d96aeae1717bc2c148b5977a599c45a564189fa0bec18287dd11ba422cb20874b00fe0a0430d82d904155c262e4877aae0f0c141a397070f323b02b83c305068e5c1611f87991b795c0e09e80c6ae031f7c84556ff82ee167413f56fda2de47140e2913aadf745bc8e281cf21215be62eb806103455bde2e48710adeb119427356f39cee3ae47628cab2ceb147c19391a901fa59d2b78c0fd2ddf12ac7d452bfa5c6486c0e192beaddb094c37d82a2adcf06640cd96e30e761cf4a6f8582adc74b2cb4381170056020c014861b013e49cab2dd65b2dba3ecc18296e706565b8c1a356eb83c608ac9c880af0c9e5b6c85056e98b9a08b2b73cdbf047e3b0ab70d4df0cc21994b70948cadcb1e2c1a3565badba3eccb2d96e38f3240f2b70c73b2c650a6ea88829aacb705a4b6e8fb3060a596c1a356dfa9be18c48a256dd867a01b2b6dd3612a79589e19c9626adb31bec86456d7866e4dc2a6fc63d29bd5b5604d8204ada70cdc333967f2c515b462838124ad9f13e41f1874a8f53094cb5392cb0e761ea2448c52d06762242acbc2ef0e910896385877a80db091c112806d2b2e3944b65c6c12d871e3c9a8559784924b0436083092b2e36f2b34c1910bde07629f5cc932c26375a960c3092d8518ae088966905c9089603682250c56091cb11961b17aa4b04b658e2d20c61f7447593eb1c025b3612991acad970c24a07878f1ca14b0617682eb17a918ae03683092b2e551c9604629a96e584a2a9c62b0aa618a2b64c641216d1ea612992cb06621cf4a8d406d80da1ea4b5856c78c5e539ab4dc7fb05051ea63d4806d2d355b162e78718ad370924b478dbead2f1b743278768aca705a410447a980da40f2112c2250f52594cb4b969b2d555b0e2868283024a080c3ad569b844a594caa3c78f2a8d5a5e18486c10efa1d5c265954eaca71ea4112806d20820ce4b2982532cd71bec152565380da5ac403690410f52594c03690410f0a0892b13c66b0cd258ca8b9c77d0df651dc3ab47a98f52588c8b982250efa551e32090c0aa631b149e8c171050545ce0369696a0b702b432f905a844b01b4b4d93d102220c1c8b9825327ca09f42d596c3259608942868125008646b40be422584a60444183969b06620b94965827d27ca16ac8208b712c4e0a8c0c682252cd545ce9e8806d2d8645cca9893512aba1ae432096ab0cce417caa385290e2a175c2e481d92c3554c682096532d6145ce124824722e61dfca9886411ca945ceb4d904116da2dc46df8e53067205a4b439172ad874f4403696232d2e1904aae877f2a615b0609b8d16ad7f0cc408990c505ca088c20356bda96e418a45ac8b51a915ae69bb87a4ad6705bc13e567f867219ac11694cf8bae57529e8c06d2d36533c9e8967f2d725acab4dc7390e6e4102b3fd62327a2533c12983052cfe1cdc32087552d261ae4365969aacff0c1403694cf04a659fc82053d1a99e01b4a3093d12d725ac43bf96aaad77063486256b9900a4b2ab4dc1490226431419982e5054a175c0f3804d03455a5e1208ec2a99f533c03696972d365aceb55913702915a6eb29969b2081594e0f191370cce4d1ca8796532a315a5e0369696ad63091c729569b8c8254c2b4bd03f0efe40f2b49c3092b2f05a43209596a81f18fca0755d38c86081aa67d4cf2c45538e1769062a99f01b418293d1029209047628a3f14863b0c05686410eaa197c3319592a7a301b41208ec50efe3b0a960c2491b7923c629094ce8f5309047624493863257fa036c06d0f525a4c24947edabf223da249c49311e201b409b82471c0239446498e39016e4fa437484ab1c91124e478806d0f52) (ReplayFast.packedGroup 6 0x5c1c1458307101618a403681371c26590c333950f04623e5ca27882f2d0a0492b32c5d70e29590eb83806d1e5e0a2c09b8cdb0c52384ca84825505b2056cb86880b1f6a590cb32864f1f2e5b6cb8856659e5e04dc66d831f159e0c1cb7887eb26ce54bc7c5850b2aee42ac09252c18bd64b02317c6850d1618bc2275643ae0e5c52a84d7072dce0a2cb83970d2a125c5418381110e724e1c40588b50f0a590c03693e5159e5992a84d7072a125c560368fb0aa135c1c14581372a11544ea898340aa1318a40368f2f19b63ed418f9508ae1b5c1c145880b05a20c4c19b833900da336c0368fb30c523ed47d895099c260be49f286a30d8e3e8427a96f12a121faab78c5251e5e5bc409656638a16598ab83c14105155bbe0ac815704595b9618392d92da153bea9e83270a4a53ba85fc231217e08b2acfc0c32b3d53fe13e96e102f952d60c8822e8ed31ba43b4514d84a61b1435a951a916b1cf4a5a47cb91d622d439a831f02164d8c47590a12e1a02bc08281dd04610a2e405862929fe05240368e13183e09146bf828b1e5e0a4e12996ba851718a40368e131f6655343ee88eb02120be4399880b0f9607d47cb828b1f621e148a68fb4851723ac89b8fb506421484082876505160a4c95454ffae0e0bf4405832b068e1e64b72824504a6202c19582fd29fe202cb77818d2e1d5c4618f95feae1b0c842929289052604b2b83d70d2e0e0bf4405832b068e1e643c5903d05f2317c3e5954d03ea1f7462f81090e660bf4140824d020a40fc1908f6aae1b18a417e880b06560d1c3cc8e50ae0f0bf4405832b068e1e64b7286a32e0d585639d9614ae13010c141570798be59e481e56efadde36faaf3c2310456174c42145e786121b04af3407980f2179ab0cc50d02225574b0c860f01595c16360877d26a155de28583072aed5bf63ef9570addf59e45de538d8d2a4e34368487790ee1232b6ac3072d65202e40596d4adcf01b47d9542785025b84a1386d0abd30cccaf44b07960e2c2c01456e38d8e4f9296cd6e125b209f2b2cc8eb2cb154e619a9538adc309f42d58280ac63216443483eb098e11c2ad9c2532b65588eb119630aa034f9414182572a015b7e3f882c4ab8317ec341480b8282202cb7153eb8a124faa405d5c110165b7aae0c80b2dc14fae31f875a9017202c18496e704765a64b7395c110160c243cb875709d21d5430d940f0c52395419296ef0fd604f49f556ef8c5238b4046885907de38e2b73d5c110160c243cb875709d21d5430d940f10fe18a46eb8e9d011658243f1885b07de3aa2b71c62917aa08ec5f556dd8bfe0762405d6dd0c5258c417e969910165b8c11d96e58c523942b71d5c12dc5202e314813d10155b8e3cc82fd068e0b4414056e180da3a12b6fc23b0c5201b470955c1ab825b529b6d36d11295b56314806d2c61599e11d8e12ac23140c20655c1827a599cb6a823b2b81582617b91972c215706b6a86cd05fa3ac4ae08beb232e1f749b18cab1d8a0c9cb0456d58c521b0472856af8bae1c42b33c13d05fa5a64b335679acf25532b4cc32f2dc9599eb4c82fd0c52599c1a3879904763942b33c2fd2d5e0b4411d9666ad8f17f434656678c52394c72a8bd52cce4faab4cc6a30c525a62b5cc7e72e095a667618beb2cf25a62b57c323064a3462b00d60105c95a4e08487e4accb1b142c1829f0cc61dd2b2ac65f2d8d202e7628cab064e202ab17c7dd064a4d8cb09480b9d863b14655880b2d3157f632094b2a6fb14b49bb53718b8e5c22960c5d70e5d44769be834090c7186cb17462b88a6147c88e46298c525a4c31548058a42218a36dc8b1114918aeb2a806d15962b3c36d86290e6e5994b4381e30c564b04afe8149100a592cb7082308c5718a436d96650e6e4dc428686410c554dc6b2a81e30c521cdc182880526e209e43208206accb1b6cb2a862905a20cdc0a4806d27ca1b047d8462b860a5994315967385b209e41035665860a0492b0cc737219202b429685cf2d71580eb019618acab0c14314965502d21e5c320948fa91e0d1ab2dc30502ea5b52b2ac629060a1b6cb20c32b2c171e5c1a355c1865e1e0c1a346db8c521b6caa38dbca5bf1e5c32086848db71b6c314507b811a046a36dd547047e3b02314c6db0c520cac19b81490db618a4b6e832b1f2e596c36d862906565b7419b96371f1613e416893e506723ed466d852502160c4c39995ff07921fac40b8fb10d8e3e8422996eea0ef0bec8315057839207340d992de916b193ca9e46298db60b4418295172dba1b6c314832f1afe5b7436d8629065e5702314c6db05a20c14a8b96dd0c5258623ebc2fb26dd18a636d82d1060a545c36d965b060a0cb418982d302821f5c11f8c7b1b8218a445a47d79d8a32ac3eb880b8fba4d8cb0447a790161e9a3ebcbeb05f6422c3eb9672916b2ef417d908b2c161f5e03f906e8f5358dc0a446db8db61f5cb6e87a92caa3ec23d4d0772dba1f5c5658acf0db65b9c3eb96dd0f522b2c56786db20f61b6cb6e87d71e5e3ed43d48cdb064e14940f18231015e04bc3f888f5229a3ec23d4c7d72dba41dc5658acf0db6044cb2082530332066c0c696e30f52415c6bf946102ee22d4b7e56418fae5b747da965b1e5e3ec409b8c1f2c8223ac8a6d1a92ddd41deb6e87d70db641dc8a65637860a58aa8a6d3911596))) (q (ReplayFast.packedGroup 6 0x485c0d89222afff142420656f584aa5bd2aebc5692bad5bd616e82572de95ff6183962505015fee285840cab5b0554ad657f98a321efc09557f782de0122bfac24704822792072c25501c95fce367827e987f13bc27884ed187d11f635d942488f311f423c560d860a5832bf8c4ef09e213ac62957ef9f1a38549ea8c20ab5b055c0e9507fab5a41fabf6c5a506e158162d29604afd70cd4381978685d70bb417582ef17b15fa607e9572afbf4f0c09655738a3255cc09657d9afb25f7abf3c0612e1d31ae1238c6aafcb13bc2768cf4afc708ec74157dd9a425f72bf0c4ef09da3e3ab1dd3872c760b92befcc870476327abeed7dd047e08ec69357dd9b9a091469f57db8b3a1a1aa44c5710aca1b42639d489050531b66398241049231b2639cc9f047e31cabecc24704823202bebc51906325f5629c93c3025d5f4e6398245190d31de2228c76afa331b41588c9caf9f0c8cade57cd93062594a9789a49d1b111c2228e8ca9fb11146c2431d863a53f2be5c4ef09da13ac7f657c9888a3e22abac519063255d2be3c2810d2a5986b7096609a43091c12082491a415f16289848caf87373417c8e88af8315f42b987148d875c9ca5b95788d671acc36157bf8afa15ac36b574d8a0a5d32bdec31b06323462bc8c505282e1d5a442c2fb0fbe4d9c845888500fe5e42bddc24f2f3d5ee69fa97aaaf6f06540ec52d18b561b4a3fec0330ff91fde03487f702c54a160c692d1219949de942927b051e49dab8ad7151ade35741568d7eac330cec0888739061e4e1cb0c574b801e5d2abdac00f001a030a34dd3770d36139a38bc7170eed5ece1598fb0af63097c17257af8c8e1af43aa57ad82de074abd5c69d04bd0a66127831f0531419e29080b920cd048617984f702415ea62298816ae5b1b1c140545b81fa516ab15c30b2c551da61908768ac270c94b09533b86625cb20bdd33b02f61d52bb3c30306525d9a13ac24f04e95e9e18182d4af4b0bbc3a548df8baa237abd1d3cf11b95e8618f83271edd5e7e0ef82f1101d577e32195dea0cf195cbb2474d85ea1d3240fc30d20cd0a5e12783152e46207c14b56bdad7a57faacfc0210036567abcec64f2f055e6e18682e4af3305b40ea570b8bee5c2abcbc5fd03b109d617982752e4d0306010801b018101ee03d83d6af2b007c00c80c4af270bfc1a357918c360822bc7c24f0fc95e361978787068d1a7e34f846104bd5e2e186864b2d0a4dd2bc4c6412d0a1d52b95c32b05fe5caabadcfb12eb63daabc3c25b05455e160c683312dd509ce1278272af070634198939088c7118c35057818e461ca4350577f91ee1d9abbed77901ae03648f55287a50e5dee067924caef349c4069924c8fb7493494f92ed268a4ccc3ed92b0aeef1cec12e82e4aeeb007c00880a4a79f4d8c47593ceaee71474290900c8ed314743b457718d7e4dd2bb7d72727164daa47bc2fb11ed5db60b581da8db71b6c313576ba71641da47bc8ef11ee57e6a8895f8aed305540ab81d4aecf1e4c1a342d58a0a0b52bb2c3c9087210b213ac0ef04e95d8e0b5809f04115d860628134aebf0964152575d8c7e1d4abadc2ad1e315d6618a831b1edd5d5e1a983572e2e4fe2ba9c5092ea55d5627d83eeaea71914ba8c6bd0ea5089619a8224ae9f172c2c157298d465ca2ba6c6bf0ea55d2e00680c4ae930ccca0e57478d2a563c38852cd849e1f94966574586620634ba287f111ea4a24a9e86dd0c9e5522ba2d0a1015e5cfeb9f90ccae87186c3425741845a5cfe16c91acae7b394c1238fb2adb31e14b6c573b855a3dbaa88c2fb2a21089e12c91ac80f3089c03c41f383e60412a2dc3210dd2516c8d457398f1644dab9bc19904555cd602197338b4205fab98d0bf27095cbea5b90a0ae5b4d8c475965905b24f3ab95c1e3271223bc3f593ceae530574139565d8c3610423d3c4492cb9182630487a6a6df4dbc962827111295c9e17984f701de0472a51c4fd01de528ab92c8332e470c541a0538985f613f43ef936727114f3e19393ceaaf30c7cabc5389a1164e243a557218fbe0472946c2712519531e02394c6aa231f7c9b3936f04de225214cc0fd0a3e0a64a88812cae3716743695715ae2a3b541598f2eae2b0abc1588ee6a73b0cac1a34275a73a09d2361c6c30b055ae627e82fb2d72422ab42c20b040e010ca6d560b8042004c05245e98bd2582cb34c1c1037e488ab05c1bd0bd15826021827caba31dfc89b480b9ed619a681f86e9206118a6366971b2de10a2e33495d080db01b4b05828b0f1e5c52036d6850c52582c0368acb159e0a2c405955d26a21ae4b3495948c53582c036828b0c52218e3c78fb08c53202cb42960b0c5201b47098c1f01160524145830910fe503c7d08f8b2c1213dc3f1885b2e42218c3aa57218612503c7c5887f1f422b3c19b873702264e1c35c86cb1f2e0f2421c83ef07d6186c1ae95330bfe3df2b42d60b0c525a12b8fd44f00c60f12b8ec13326ee592ab8dd10d05055c6600b800d014d5c5e011801501455c36292832702595c1ea2795e6ade30c2436685050eb546461939190a1430c9c850560b90160cac14583092c155b9e281841509ba1202b6dc5a10b3a0a0ab42d61b2d05590e32780af045d54262bb856f0e290a2eb83828b101618a40368e13048a5b346bf428bae0e5b9ca8482d92e1a) (q (ReplayFast.packedGroup 6 0x1cf439c85d30cda08a486d841d2356427633c91c4917b1cf439d87390bae629c3888483031a57342de866d237d223e1ec864c805b06a41d085510c0222f446d85d703520e84450942d11520aa406c805300d200b444790bb110e4272447d109110e223c8db5109911e442245ec3a10b6e06a445e988d22ba45acc52816f02d24aec01988a32762459c1ec80d3019e4294a3190cab11b62341d091cf80a6473ac52c5ab0e761cdc36c846728e64e5cc50588d874216dc02981a9314a6234ae658a5909a1f1c034802f21e9623645e91850c020e8488284830e761ce444391870e3e629245ec3a10b6e18040d4873b0e7222f4a1188a1285a573424180d32152033c867806100ea0314882818d0322221cc4648bd835222f2c53c73b0e7262962eb870eb1470e642ca58a18b160e9ca5d55c987b2169c101864c80af015c1c995c8808f011c97855c9a366464c9a090d6808f011c17082cf2b91467e2c38589239246d41d8919eb13f1cf417082d70e7217449a0822b0cd9572644795c9041547462d680d32162474406c91aa9e833d047bf589d874a464cc4dc681234d62663409090ae9f1cf439d83552e9d625e39e84e305c61364268918722ee0d5446f5495a92a52fac4ac5cb03b1211ec2b83b8871b003487c838d108d624e23f86d0a4c7451c89f91430762453a44dc051113544561d39262831301441aa873d0e761ce40aa88db0b061614c4998953122062488a58958e761ce4c4a58938e761ce4c499895b122470ac49c73b0e720e9c8c3989189321c62c47c3a1074e45dac46c719230d45562c385e08c0307642f78600952f469c3e7d18f07364242300c15505ba0b5c15081d90b42622c39e873b09b2137c46d858306aa126cc47872b0e5a18048aa988d3122469c54b839b220a45748c2848b0f9d2a5e8369061051e122c54b588f83b20d5416e82d7054217fc8aa988d311e624684691a10736461ac47caa3051e0a54881588da0d2450c1cd913ea2ab136426f835509360b7416b82a10e722a245748af90dd245b48aa828d2229622e39d87390b921c9438858898e7a1ce42e8866ca7ff1c8c8e248db8e7a1cec0aa83530b5a160a3d8c8db227a1ec48ae48db86aa1cf439d815511b6160c2d885d125764ffc8c15887a38e4eec8c048db8b4e16acc4385b911b6454ac43c89d28464722c42c671231d620e8ca917d073641f2c40c799273951ce2c59472b0ff0e5c1ef8591070e00041b3587d8e3a51b23d6c26f0f59061e2dc8186b0f745fc3c69722b0f30bfc9c45445816e10fcbeb52bf906e165e42e88cc82cf00cc2c88368807700ec2cb81668fef07ec0df87f6a39f00cc0e785b7239d15660d892f287830a3415b88210ab203241e045599046208446380c90ab106b695f81b7035a483a459c1a900d1209e2e2944480730f9c01c88b3104d1566357855929b961de28184148fdb1fb4a8e54f58a2e53d4a8e50d18a2e4342c3ac1a5268609b4983548f85fe523ac19c2fd30660d1ac39c3030ea908361828169041961c627e8533274a2252b2ec88b0fbe4d9c845909500fe5972c1ec6c1307961be31f9868b0db0c0c3cb940eaf4f1e4cbd3586b86721dd2c34c78f2e9918ce31994e6b0cf1914364875aaa4b4dac3569524af5f0bcc08e4131864e04c292cc325242d47be92c80d323dd41ee27d907a913f071c44f5773861a5eba094c31f025158fe28b9772a8cb1c6ca3255db83d6576a478c4ef2c7d118e19288f084bb0974231586585be00ac30d82cd04155dde01881a4a1575bbc85545f98be617e2ac5c3312b154476176911c822b0454bbb550d8a2e543429b586385f21d22c30c5170a3231fac2fc25305020b1c152585d998246a46704391897a12ac1c8420f82ae083a88ed11d023d616e28b85190a26344ac2cc3b3097d615e23f8280af9f02d4be75855a71654bac29c7df211601fc182820b05b247b2c28d1ed21160b649af50d58a320c9c86a584f9cde3a2cb3a8e82ad1702d4b4551e7819e033406891e6a3c7036406b91e2b09b005c00680a2afbf5f7c29c584b8bb2160ac24cdf52cea3842c23c5190fba1f7c9b1888b308b04bc0688538ac0b0c9c1fd440b88165812c21c4ed09d636520f6c1ed0c31610690e8399243d60fe0e681c925f34be41cd92feaf03095cbc0583d86121d6aa7ad4f511e943468688538aa1b5434444583b84763862c1cc5172a3960de1209835848e3772c19c2d1058e09fa0d5c1ab037e4852c0dc155303559c618282072ce2082ac18c50d0eb560be18d83fab05b13bc2768d9cb05713bc2788c30b0530b641299628984f11142238c26b04f0c1cb68549d814a05d4a4e960888fb095c23e55b3822656cac12c6412de1608e1018282ade75bcc0e481cd22c960863df90a0b03f0d642be85730e22126ac0ec2ed023d606e0ac8206b03313b42758f86afa713b42758e9898d75f4c1248c6ab02f5c24a3140e588c20392c0ad815179609045e25815848e08ec5f05813864e56f2c08c1fb034949b60fd81f924d953f622394fcb01f4e041b885a9050560362ce85a104fd602e2cf865ab01313bc2758fa4b00f1ba47d55805984a02347c8580389e213b42758c36ace70c14b39580189da13ac58149bb935a091c4dd54278612564c3ad52178a2e4352908d6f5284d415e82b9217036a072c9085217a0ae) (ReplayFast.packedGroup 6 0x1d7e02b92c922d51d0e6c78d890d5a35523a0c06d1ab90436086838d005a16b48b286dd06f6136416b82dd09be442c24d82a509160a446b645ad871a5bca086c741071a5bcc2e0805725762284a168887021a440a087cd91089a3702086c5c100ae4aec4508433069a00b439887390b5a36444ef8dc50892113425384b31b3e36ac6e08dbb1b6613cc1b083c90a2a12141c18535111220ac086810f0f3d16b602b85ad239e42422d6c5c100ae4aec450942d110e1d0c3af8433069a19fc2a591cf00ae4aec451858b005a1cec16787310e6e1ce416e9045210200e42d690552112010c2d5872902fe4174b308467258d1d0e88b867922211d068ae918f071a45f42e080570cfe460444e88a1285a221c88245ad8c0a1a44a61815102a6277c4e789d90ec216b236dd1df231e628c88045ad8e821d0c079c0f30a650e361e1838c876306dca5f438db1320ec401685a10cee015c39e82e10e760b5c0aa86810b5a26fc2c185cd045a0e348ac45ad8d0216b42e686af836645622d6c5a100ae1cf439d82cf05ae05542c1834704922ac21d8c6770d0247621c6c2191a81015e1ca838d07624e0402b85ad0d021f3a2d6c5ad073e0e6c8bd45ada0f20e5c8384057872a0ec49c08057071a41d4c4e917687630e3402b839507620ee42d685e1805a138c268840f221a10321d8c38d005a0b3c16e83b12e6a615c1c6802d0762443402b84e309a210342d6c681152d0ec601684e309a20ec43fd840f0cfa10521d8c2e1059e41ba1c6c38d00ae0e5401682cf05ba620c42394c6871b015c1ca802d0556531c1dc82ab059e0b74c2b42abb11e41d41cc9070831750e483c83a12325015e155818b0b86015c8be85c323a1015e0c5839507520e340e6835506f600b439e84e305c61364268815511321fec2d694c711b64e041dc81f10c4a237c13085b10ba20f6423386db00ae475c23f91d50d221abc46280c901bb525c888405791b616c42f0805127020f6401687fb03e2228c45088af019253241bd805709b20d540aa84d10e7a138c17185ad11be0ec406e9497221d1b6e93191510c0a1b6c8aa4899805a22648c288b3227e230403288d105124b3c24184992306461c2d985e10d22229a459c5b900a2178445080c924120a240b99105052a461a44cc35506f600b439e84e305c6136416b84d105ba05542d5862511be625c151915d227e0a3c6b88729231d0e360c5837b072a161c1c6917b0c03460433f918e871b0ee423f919e8557062c2e18395005a41f483887fb27020aac2c3864321010aae0aa818b20e216b4312906909b20d54268873d09c60b8c46f908d0b8641f41ca83b908ce236c2d8802d298e098423f90890d221abc46388a3036a17820c5c38d074e05540c5862520d21cec39e83550b06174426c84d109c60b8c46f908d005a0b5c16e906105560a54110d08520d20b8416b822d036a16120c5c38d074e0e542d585a70aca162c1a582d705ba50fca6b804b00ca41848349081211241642dc989f210a1814110818b211a0a840b9418b829e1a4414a85631012062a1c6c5c3071a41f22e1c1550b425d3a2c2c2191a790e361ca9165005a0b5c16e910b005e452c15081b7051a05cc8e185c3071a06dc39b802d1ae635c444c84b704c235aca6d86ad238105ce39d87390baa6242017c8c12b6e2342016c60102e60e549e38173005a18040e89075232a0ea41d39193005e45da1dec679234d05ce0b9802d0c020ef40e891950b0a06a42a888a905522136447910682e716141de860103a206a416e84df02aa0d5403286250b5605cc45980d3019e42c442690da91670d5406980cf11660b7426f90b9109a4392459c551114622a49d882a90b2a43ac447c04f222916162c283bd005a18040aa917700ca18940b9835505ba137c06980cf2152433c426c075290916162c2802d0c0205542d68625005e464a3d6c6910f59189639e873b06aa612a2c2c0d9077b00b430081d103521cf4271873b09a2055483e907506aa176403288db0b0641c42c285a70b5605b40b8834b210242242a888a3115e4ec41de90852b8a41e4206942907be000c1b2884d0c4a1f0c35685b521223bf4391908c909b1cdc42683911ffd2136356861f1bc91f0e45794f90c490ef632791cb0d0d011e33c9090805b011c30081d1005a41f42db906d077a41c43e19079109a212c454889d210219fc848484d805a4184023860103a200b483e85b700ba221c1c4908d0906629c39190908f8718040e8802d20fa162c02385b7035250f447088a3114241549d8942d0f864214447987f109a169c840488f8ba61cf439c841d0cda08a482c484d8b6e1cf439b92bd30fe0004840884d22cd1f0e30081d1005a41f42c581a9287a2284a1688a3276216dc4709055008e1cf439b841b0f8661fc00090812b92459a426c203111d0ef6023860103a200b483e81a911b6175c8468551114250b44439060805f0b3c16e83bd005d011e30081d1005a41f41bd82cf05ba0e541cc943920e241e4017c047077100b61bd860103a20b3c16e802d005e0e541cf9883077246ac023c47f0502011a017c60103a200b402988bd109a1f1c459802f21f122f6016860103a222f446d85d7221122f630081d1005a014c8be803311661f0445e942d2216221c9ff91c2917b1f04a1688bd2213470c443910aa177))))) (q (q (q (ReplayFast.packedGroup 6 0x41a2125c1b5007901a686d88d7229606c48b2405980b2036484240598072178402c806904960164016910d06d200f41bb83e1039642921bbc41b007217841bd8057078a3ef21b4c0d72161092e01c85e100b201a4343410d87c22bf2034c41b00ae1cf439d81550b4201a42c18ae50bf62ca2034c41b0b9a168402b873d05c21cec16b81550bda04341ef83e100d2453c11682191d1d01a6016838c80b301a48be8059230219ec8c74059807245ec02c9183083601648c185bd00ae092c45f884b070e014c838405980b200b446b913f007a06c48ae424b80d245f42d080390bc2015c016873d0e760554086824b0b62171c2e69183227e1814a5e424b8e7a1cec39b8583009a2cbc30e918f0cea460c2de865d04220864adc913e821b3ef457e85ac80b301a48be85a1007245ec02b90cf083a0164086884880b3016439e873b0e72507c1c38385289644fc2d885c10906460ca20918715ca17ec387410d9176449c8c18675231d01a601e81cb22b900f601c803d06f6015c0168155049646042d3810d00d20f12086d885021a45ea125c039007a178402b802d0e7a1cec39b873902aa186c125917d0b6e161c2f188a1084226fc6c78d850c4634a4343849106ee51048c38369227d124602b802d09a21cdc26f85ab02ee12043a191848843092c01c837b07890da6a1680c9069a053ca2388270dc61ba43d08dc70c3a367a125c03d0072015c01681550b4201a48bd873d0e7626fc2c185c7021b460c20d8d8680d345ec39e873b0bda463c2c186752306106c4e4403d8072178402b802d0e7a1cec0aa824b0842168408684210b42092c2c88069007a00e402b802d02aa1244256846706d221143e3948320f112b639d87370e561b42248c73d0e76134426f8481236a124423789cb0b5910861258069007a00e42f08057005a134426f84210b56120425685b7095e595c8da44afa8524e5caf544ada35647041ef846f1b29108612585910c3601a401e803900ae1cec39b84210b6e178c96388a308ce11bc9d8868d285246d439486d08843092c01c85e106f6015c01691ab07be0f146c2424b80d200e402b873b0e6e092c8d785a7084246ac2db92c708ce11bc8da86d10e5246ea125c0690072178425684af0c0217c401683e11b2a11bc8e4824b0cde4702300c5b711c201a425684af0b6e015cb2b8600895f1cec39b85ab0da21ca439591c52bca474c016910d217912b601c85e100ae00b4347802d00ae12b421b86da895b12b46c684af1b1512b625984ad1b791b6e6d384b31b0d1a3e25a8d848c0300b48e4910d217117c60168389221a0364840410d87be04346c245ad8bda160a086c9c3021912466c6872d2375108633d91ba871b443433d90bc8713036482a424ba3aa106c6c9410d8b0617c46cd406980d200e487b83890bc200b426884df08ce120412590f9021a43c21c4c02d07be0f8487d910d2131092e3958d9a821b16dc08688e1213104362c58057005a443487d83df28422272034c0390bc243dc034873b0e6e043436887292201043601c90f7005a0b3c16e828102fe010c82e80d5213101a601682cf09a21cdc16e84df0b4e16acb7090fb21fa12041ef8d951b3a1ab46ab405d839a420201cc05d0072043402b80690b5a42442c485b72846228c45088a9276250b41254367884220aa125d18f05521cc4447904906cd01a6034803900ba1624086838d00ae00b4398854b04961c8c82891870c024234a3988a3114222a49d8942d05520d9a125c58908665184224833d2de616dc2f188a510261cdc39c8dbd1b3637146e184ef0a2e220492c824a80d3017401c810d0866015c01687310e6e1ce4034854b071218043918fd51fba12447ed4601a2da073c84644918b1216dc1a684ef0a2e14cc444888b11d64d9ca8e87650ec60ae416083250e961814a1788a1116e1974210882b0d261e84576879915590e266c78d911b1613bc28b8533111223aca8e8d770f323632034c38d2df6017401c85890b6e1a8c02b85e511464ec436d405d821a0e348e193ff021a0e348e1917d0e760b5c39c82dd0922159438787110906442c150907d00ba015c01996f300d21f04a168389070a16f485d91be892304341c691c3007245948be86a3005a1cf439d82cf09a20b7426f81550502120487c817f04de11bc00a8d590b0641f42eb81b7229500e6086838d092245948e091c3007218048a581b720f9180639b85ab0e761d8201cc491071a470439b85ab0e7604348e1871f0da218048de92d1005a45f402b846721f200f42c883691082204c41e942d0e3e0b3c16e91c50a96518433c833d237e00e4a2590b121b64b640f8824b04220864b7c914a8c0319fc8e244918922162c2c386008923043402b87310ebe228c45088a9276250b4154868f22d6413c8c281cb21120d9e2db80332976223cae6914906ce114c28d83c909e61242347c10d00ae211c44390f520e2014c3474377a85a032439e873b0e7226fc6c885830bae173c89f9183283e195c1bb48878b56015c39d8737110e1b442338369314200f482e48878e521c7c8f0475f8b6e015c3af85e3108f16ac2db810d00ae1cec39b884722da4574878871f007a1b442338369107a50b444398a72206120c02e8388910f44f40dd906c908f073c0dc90690b561cec39b908d0ec31c7c36884a3314d) (q (ReplayFast.packedGroup 6 0x2ca450983e10a2a0f2429c8889111620ac3ef885926ce22143eb83e9112a05fc30e846d0d2609849b390950c3622542c787df0fae0da41b5816716d6000427e81090e660f841f1803b00af614c4fd403b86aa0d4c988917922f615e42b9856b069215f428a882b01c600ec0d2805725ce053c02f85c52a4100ee071814d00761fd43cf838308ad0f8e2b5801502fe22144f543e186aa0d4cad8436b86d60da40b38b6b000213f484587df11160f7629c85130a2a12a4590436b811a00042248b1082cf059c1a9932322f645e41b543bd8a9e4c8a1b4c00109720da41c6c4bd16d50da627e838d06ca222c2548368871b13f41de888b06d2129c1c643bd88660d4c3ef93672116425403f861b082212f458843b7887e2bf21c6c4b909fa2dac29b83878a2a2ca21b4c3690a6d0e1618d834086ef01b453a436b8a8615249bb43698a2a144c590436585f61f7c9b396cf21150b8e21f898884972be4850897c836b0f841ef96ac830f1f7c9b387d708de2252000c2fb02320054011800115c6061c052808d20c61f7c3f3888b11d2449484a8aeb0a9e0d4c93483df0a9a49c20c4c7390a4e4dda0c3c00115c6061c27e81090e662ba42528aeb0a6e222c3ef93670fae422c44a909507ba205c23684a315cd061e0c38ae9094a06220c3c51b15c9000600081870a9a06220c3c18709fe0626575851515c9000627e81b5086600042a68aeb0a6e61c40c4888b0a061f7c573846f0fad062627e835306b214dcc38888b0d461f7c3eb846f09022b9a000c1b509fa0d4c000818905b60b348c5854b22b62bac29b888b23da544452f4001886613f41a982dd059e00048c7911f0a962bac8ae853730e2222c13691ed14bd06d627e8353030e13fc575965d0a6d06260c48aeb02cf152c2a28166831310cc1a9853b30e2222444586a326c61f7c9b3908b212a01fc30d96e715ce5dbc52f8af309562ba40c4897d2af22a241298281060a07f44fb4189886661c4351853b11161f7c1a99367212a186c845807f2dce2b9cbb78a5f0312034c90e4189827a2ac41209587145a27dc9bd92cb137e0ac4544418786ae0d4cacc840f0c3601fcb56416786a6462c8c7854126ed043e2c987f680d30694bbb94e880bb013c01895c680af055c2c1804d002a532a023c6cd2a2900f60de9302807342341478220805f107420d90e2805b00e425e8001007200bc01694c709c60b8c16784d909a21cdc01e836b242100f600090a700730b3c00083b908fe00b4a6382dd050100be00084a909460ee2000c00101b200ba000c039008e00e400090748007107c8694001805e00b40aa800120fa4204838910d0b4e00f482a86250b66000c834403d86aa00bc016873d0e76055488685a70c4a160c2d885d1216a4544001c1b511c1000601e861b06aa00bc21985e100ae00b439e873b02aa41f484290710b0e17441a583df0b0616ac844805d0bbe228c45093b1119650a41b2800300021f0c2ae806920d206d40c38211311101a62e888c100ca0a249df848309321bc4846405da0fa16d484696f31b361c8c346405987c607f4a64403d8c36193c01784330d0d00be01c802f007a41f4023c5c320e900f6017803d0072011c8ca80393135011e2e1802f008e45f4019803d00ae01a48b291bf229616fc10c88c2808f00bc2e1909d007900be087803d005e011c842402f821e00f40178039077a4672017c10f007a01642c383b700ba0edc2ee8057005a0b5c16e9169039e059c01782a1222245446b382910311059e2ec85d522a2226c8eb410f807a092c2d980590b0e015c0879071039a178c45080c902ce01a489f41678432105a087c10f00ae1774b7993bb11464ec401e85b300b2059c963905c821f015c2ee96f32776228445b803d049616cc02c8605005a0b8416b810f06d252ac32e83b706ed0da6108821920a641a2087c0572776228445b88a327620d2c01e824b0b6601643028587007200b439887390066459c1ed83e5019e0da44ef94ab0cb21e84087821104321454215845520a6412c9934369805a015c01e80592776228c9d8803322ce092c06783e507b622841a585b30c0a161c01c836905c20b5c6c383778c9e195c9e3822d1a810da639b844d06ee148421583690f7236fc446853886ef22dc39889c50cba36943d082110432145c29c845520a6222c825881686d3148421588610f724d9c446936b0a721d02125c03900ae45dc12593bb11520aa44269074849700e40e5915e80b300e402c91990cfe469a02cc02d0b8601648de910d2162034c83e405986aa1cf439d815500b217442c185a70cf2474a02ed3c7313d01660aa805901ba18942d3805c81bb06d41b4405980ae055402c98870b4e18943d84059914203241aa873d09c60b8c26c84d102aa01648e385a70c4a237c8a880dd23ad016645080c900b201a61db93c680b3016433f914f0432105c8404059a2b2086420b9090807b00e48c985c3235645840e5803d236a45ec02b855111464ec42ca90f6807b00e48c985c323560d548bd873d09c61cec17184d909a205542d5862511be160c2d891b7228e162c8b081b9292a41e201cc059007200f48b081c920f1016601e802d00b201a433a80d121d2235c357909080d3016401e802d04960344034424b80b200f412580d1039a4162125c03d005a235c1258369839a) (ReplayFast.packedGroup 6 0x540118491160e09845b8814d0ad615f41a984bd096e2bac59f86d906ba1ab494a449186ae0d4c32184908a8b28342a28247159d15161ee854486d313dc1b4460184a616522f8c56b0afa1b4c36b85e18a0a16463cb86412a7d0f761ee8b710606164452185e114ea0bcc0a686010f2e19043aa953f09d2141408e97bf0fba4d8c2f84601941a164452181df07ba2dc418185e114ea0bcc084879730da5a641a38b0b16ee0c4c19493d50e6a5e3c54e45f18f325a641a38b77065a584c4cc43dd8e7e0f722f1c667046116461ee83030b224e722f0c26106ed177e3cb887e8b871cb499145c1861e04922dfc507090116c60be82828b5b00ec4a445958d820c24140459384a60cd4b354587b0820e841d392f4871b1414240414d8b0e2b3c1c6814d048e28320a6c3770b0e2b3c575814d026e58ac4cc8b0b06322dac25584b716aa2cfc28f835d08a613cc2c982b304de0ab44ea8471153a219c9b1812f2d0202bcb9f8a428b272bac1aa8353243a4bd41d092f900ce17f44ea414d86ee2524077814c8b0f161c5b545918f2e0f722c3c4b7167e050486e83768abb10fc59741b5836a4ddc166875706a6462c088835921fe12042378b4b000224f20dac2dd059e00b4142802d22760d4c8c78359220212040da45518636485a2a4c35706b247748ef84e68a8b05044a44543aeca4edc3ee45419246256c8d48942895f0bf4256c32f068d124628580a10829115e445936726d5059e19e800102ce0924485416784a615cc2b5801d002a044418394ff04fa00b4a6592cb08ae059c52a4457866a5bb222ac4450a71113609b897a884325440008b7c883f0d5c1a99554883b2c6ca978a1e806f00b489591bd238e00dc8594417803a0054a2995a887cf2bd4000892c87cb26ac05a8a5487c724a40008adc87c30caca1b43dd80022dc21e6c14112210d960fc83e713f10d26541895b01de5eba106c2fd2d3106d6237827114cd058e1aa83530691038e28c831f2fbd024627f95988003000401d805980b20d541ab83590122153c29f8547072e468c8d384e680b30d4c2a7853f0a8e463c8c59376807708340d4800102320d541b2803b074a06d41cb83a3248648e433a867b247a48ec2c88059240e00fc0fd81630ff2532202cc59106aa0e941d18397247241d483981a9003a0054a6692132ad616fc02c88ad01925374900405986aa00540118059299247940f880a280770d9401d80e3007600041aa8353030e55b41ee839b079a49321eec03b06aa4ccc1e6c72d16d5061e1d39626829b2cfc25b8b6a81c70d4c29d888b0fbe4d9c0c380e32116425403f861b082205345814365807600041aa835306ca4c44991922b07424c6c3968b6b0a76222c3ef80d321150dfe1d4922886cb0d541a9836501b248a21b2c00106a60e7c91a8001073a0e7c1a9922d00020e7c1a98675245e106c2238b24841b00ec0008365072a15cc2b5835506a60834915924d246e0e641bf420d872a15cc2b58355079a0e5c1d19243041a48e21e6c3950ae615ac1aa8353246a48a41ce820d24590d9601d8001072a15cc2b5835506a60f341b2888b0a760e941cf83a926320834989436580020d4c3ef936706ca422c84a807f0c36104403389c2879b000403389d486cb00041ca85730ad60d541a9836501c64c8c98883a106ff55b4106c72d0c0500ee1068b6b007608341b4c4b7167d0a4ec2a93d4841b00ec219800106a60a4c29d888b0fbe4d9c3eb908b112a425403f86a30c365b9caa68a0106d2272c1068a6704de2d141bf80d306aa0d4cc20872d24450dfe1aa835326024bec1cd922686d310cc01d82930a76222c3ef908b00fe4d9c84a861b06a6225435196e7000206a403380150fbe55345009367212a186c44a87d70ad6614c533817f04de09c49024349a6024bec1cc9308852700041ca844e829b12dc588405782a2054c407403b807610cc0a6853b11165dbc5319367212a186c3ef954d00ad00ee2198001029a14ec44587df0fae4d9c44a846d0d4a1aa4074908b006a4254446884f111223ac01d976f09fa042439983490a2a20ac1e483cb079a0da414988fb2b0e189c456879f01a60dfc1d54293a6ce425430d88950d461f7c845807f023215ac1a4801507ba0524a6983e122420a0c0be829307c6189c47c89f3143e27bc456951d0dce1e821f1c1fd21150f86ac38a1287bb1f7c17e987931025534509436b85fa62021b4c14d0a2a5dbc1b48a23086614ec4459367212a186cac3985313cd0da6219814d0a7622244759363007616042bc85730ad615f41a9941b08c6585c1b4899f135602e43c2927e86d304f4203816784822b820a6d76f06ed00eebb78433030e222c29d8376800300ec0a6838d0001053e235882a829b0da4048c54d0a9e14fc2a391b923764dda042c0b7214100ee1b4800109fa0f7401d808500020d4c44587df26ce422c84a807f0c361124208403b8076024444580e38fbe4d9c84583e7212902461b4800109fa0f72042c3690a7600ec000888b030e021202fc05f0a7100ee01d84bd0001017e2898515094e2c8201dc36902ce13f45b5803b21161f7c44583870a7100ee03f836b06d2059c5b5803b00bd021625a8b0280bf13f41a98b111652104428a861b0a724e9484a403b86d60da40b38b6b000213f408487330ad600540488093010a))) (q (ReplayFast.packedGroup 6 0x103c338932326664cfc42585b70b1600fc0d2910d03524e64019924c89230704248803b028219e4339955d036e193c2ae875f143e091c570475f89de11361fd831b064e11322aeca19048e2b720e0c1c106ee19e440941c1836e1dbc01d864f0382255427783fb06360c9c494813d12090b8e91a886f248507063b784f100020fec3b68327027a1cc201fc58b007e07049cc403b86ae0d4c219837700765fec2ae80010ebd00ee01d86430c3610cc1bb81b7111e157417188ef26ce13bc3a582f9087e27ea171c64f2a7a0b8a443c51709de0be43a1c7b50e9500ee21983770c36190c01d875f02721d0c2ae84ef110e1d2a3a1c03b0ebe04e40db88dd11d61d0c447c43f16651d0e32785170ece0c6c3a1488785de0be44f9403b8c8610cc1bb8531007606dc5c48a1910eb145cac3486f8732494a433c35706a661da280c46f253d0626280818890c300b4103484d86565e4a425c35506a64c8c9998399267d211eab4956690030c24a93438d86ae0d4c1ac847907191f3615598828f630bdc0fe811e8ee357c4445476f971200044ad476d95ba60bc5c447418a2e14644d54659805a0b8416782068bc71bc428b83fb0a720ae4193888b120a57c44c1458785fa0d1a1eeca591372057c4f743c187b6526a1cac917000229421b4c4f109d624f215ac35506a60f74ab68399052b0e8491541b783460da4255820f0f6206dc5908993087e02dc18c812f26c6222425b853509d62ce2107c36922421d020dbc1a3052a0da40db8319097a512457241b78a62068c19e8149108e0da43c28659096e068c011801d01861ce42b9856b06aa15f41a9843b06fa0e543b08491041e51d40db905f0eea4f1416887cd056a1cac36c82612cc606a41e085e31002161c97f45e386aa0d4c9729213074e4ba21e0c35506a64c5c92083a7266d0ad639785fd1a4106de2b9856b003a0054392871f0ede06dc9e288430bc6076c16c82cb056906de1aa8353036e4c5494892ab25ca4bd443a9312836f0d543b6933525364bfc95692e9247211bc13781b707811db61aa83530b0e0e9c90091f7242621d491f43dd86aa0d4c98881872655083e39c876106d21e1432c8573003a199c10793c50eda0f721cac3950a620d54227933287bb199c1b484b702221e140d187390af215ac2be80230ec212443b881ef10921cbc36c830707ba0b92424c35706a619dc33797fa87bb1cbc13c81d71a41083e25b87850ad6009c00e80150afa008c19a86fb054e164c152820f059217f439783dd0db10a5628983690f0a0b8c4c484b7131e13ac229853511124edc43884bd12fa0df424797c50dba417c4b6829501724eacb4e42958ae60d5400e897705220a549e292da90830d541a983c906ba45d441547c78a6a1abe42d888c86d31f1c357877f2aba1904187940f06d11abe35784ef16f91abe0d187c71082044428586af165251144cf484196221f0c4208b28908f068c00e80230186091c12089fb1466078c422c3390bc5210621b8515034621045be899f2fae14e405780bb111629249b386672a5e54645094841826e1f1a41ec78d0681209eac48a189027207cbab47f9886e14e23e3c42103460cf429887c702911f9e49a8001165d1f0619d8232807b070401e47318e622412272d3632af10c069658a2a8347007401183010fce030c3fc81a312be139411f896c8347008c00e80c309ca068c519823f1391068e00e8023018602dc0d144e5865e178c16596988347050419785730ad6007400a969905960bfc0be97170bc6068c8f787c1036613923e0c7c1135d1fe63f38023003a030c18089bd047e28ac33389bd2a3209144f947e7827a1f9a3a0c01d00461d023e0c23b13651d06062840686031d0418087c115ad1fde31f955c8fcf04dc1f187c7803a008c296833b2ba25d823e0c4bd0e820c042fe8abd0a2a1f0449484f10a6a1b9c4458a5d0fbe55c4a7089f28f831d041808ab1157a145439c801d0046044409b897b018602dc3e087ef26c61ee44448535098613a4b4a93770a522b223e0d41b2e2228ac54386672ac91b9e278853511161f7cb9384b715850c062b580152d320bfc17e8181060217fc0ed4301ad320bf4181856b0a620c0400a82ff03021f043f38023003a1f1c062971706aa0d4c0ed86770dce479c93e91f107364a023f3c78b27c20cbc2b5835306b244b43ba9475099651b40ed85ff090212fa3e3c78b0cce063487647c1ad320bf400a856b05fe0604a94969905fe0bf400a856b030215cc00e87c10cce4f140e947c389de13b458a47c18f160cbc89687750a525f023d8c5150a3226223cfc3032d311d061db874330da157400087408ec3044428593768ebf10fc49a4743887e2af23a0c43f028224d2398c00113490ede22283b68de313c427689308dcf27dc11d8a2c8dc700b4a6546db8d821e4c9a846af8e724df2349c64127051a3e31f93828a8b0c343208754883f0c34a7b414d829a2daa1bbc509083d05361bb85450f1e053432cc30f07bb4e0ca078641061e0da628680150046029c092414d8a8a0f7435f8b3f09562d5422986a3029a25241b4861dae4e21bc23a43dd8a8a1e3c9a8894907ba2b3c2a285790ae615ac00a857d004609041238a432c8a078c40f830d0c82029410545458a8a0dda2d6c58725f2488a2a2cb710b5a15145b58027003a) (q (ReplayFast.packedGroup 6 0x193433d8303036e032c0d485fd294e1c4408693c50fb5032e01f803b0af215ac33d864d0282005401180ab060615cc00e817d0c061664a4581a52ece60cc42183dd068e043419680cb23ce49da053cae313ee005401180a728d50c8630d8147029a00cc34487970f322df45888a13070e220201fc03b06421e5c0a08015007e15ac2ff817d034a005401180ab2b5649c2190c141006615e42b5864d08421e64ae0410d806615e42b58689273a0c0c326403f828e0edc0a6403b806615e42b5868b0d0e1e5c3264037864a195c05c8804805f04f40614003800600fc01b802f00061cdc1aa801d06a6008c22480c302721f341f34037800615e439b856b0c9a00ec01b803f005a1cdcb7981db064100fe16782d70d020d1a01bc0370d02474a01bc35323020d548cc8033237a0e6401b403b802a008c053402f828e053439b802f0f8615e42b5864d0066000c219802d05c20b5c39c835300760d94340823109220f7c28a853311124edc01f85bd084e430c867810d03f6151a01fc02d0e7200cc1a99183225e46fc1cc85b703f600fc2a3ca1f20ce279a248c03305c20b5c11891c721be109c10d8a3286cb0b3c16b834680770d541b2402f86aa00ec869802f06cb46641aa802d2246434c019919d05c20b5c11881fb0436279a01dc00300760d64019835709b2134487085bd06a6433c1ec90e9021b00b4861868121b60e6401f403b89b20d54001843309a21cdc39c8147029a0d4c0868b33165e27ec28b84ef0a66222c9b398630d46112401d8ae50d021f32086c35706a61344017841500065c5c1a98033084e460c224810d07364212086c0b7027225f2017c3550066000c17082d706a619f422482310f9a2b9405c8a2c8007134439b8739028e0534019835506ae0d4c086840d0c36000c8d99193005e435c2138b33165e27ec28b84ef05f2458a017c10d06a613441ab840f003a008c017400389a20d4c1ab810d081e00740118365000600be2489716800700cc017800286cb1cdc268835306ae0434206861b0e72051c0a68b33165e221c4fd410d80660d5439b8147029a15e42b5801506a6008c32680a706ca46648e39181235e42cc20d810c86cb005401180a7005a1cdc1a983df087e06948bd8365215d1136016981087bf2cbc57e862313f50dfe1708860836b0e741bf400380660d548ce8003232502465518b830dd22d6a01dc1b50a9100ce019814d028600cc0a6803b09fe112c048864306a60d5cb8b840e80771d7c44c844d11361d7c019814d0af215ac00a83530046151c29f80a5111e193483f9377011a0d4c01d90b307be42a244dc75f0066053400a80231132151c29f80a5111e25542bc856b06a61934488907f0c46023c8599376913300cc2a6814c911f0074ad49377059e0b843b6c02d04091d7e019814d0a7e151c00e801500461cdca859377015656a22f1d53d0ece14744c9444d9262000458a43219386277431189ae80bf2c6c046895a8077153485690af0a8e14fc9bb40338c9e00cc190875f00761bc4c17864f00660c843af85e300761bc455b89290a2e0fec29c82b90ee100ee08885e30ebe00ec2988357089a017c25b84a311da11e409b81b70a6214ba226c5e30ebe0c84019864f300211322f1c75f064200cc32785e28ebf00cc1db45bf888a111c57144918272030a216d32326660e6c9264321836e00cc58d803b064219d4216803b064219d41aa8353078910b657c844105690c860db803316360c8421b8b328643193c0db803316362ccc1e4832109da14e444493b7085a00ecbbd4321836e107201dc1b7064200ec20ec515166500ee0db803306421244570803b0cf219cc2df86770866193c3af888b11261f7c9b387bd083a0c143b68319062e0c544d58a551556044c424c1e310c24b2a3b6cae10ae6007442481112aba1db4177874906821a8c84d802d02d2278c95a886f8396212e0d892ee90931dbc8608b82883b2c6c20e8a1f17124f54aae895a8ebf10cc29c4321806619e433985bf0866193cb0285170e6a124401986790ce616fc219864f305e0fec29c8ab712f60b04190888911162a1c47593b70ec62af41e4842d0852205c05784852e922b22248c03b006619e433985bf086606dc32784910ebe145c1fd853905720c9c190888b12ee2a343ef813920c6248a3afc4910ae615f442589ab10921d7c860871090970bf4196834690931244555835506b2038c3af80fd2a7e2d94265849a8ebf05043b7449185fa529a01dc1b700762e0c3278033086612442f1c13d0282178a248c03b006610cc0db864f092116fe3e1955d0de112465888ad709222e0a02fc35306b216fa01dc6730cee19e42198033036e193c02f84b7095614ec444888b11d61f7c9b3875f2aba1bc4424803b07f60ae4190811d109603bc56197671525212e52e976714b1212649497670a811d7e2b5857d0db21cbc36e855d0dcf145c3b1455d97122a0c9b58b5080bf19e401981b70ad615f41a9805f0aba2e2458d8a83097a12dc57c86d916a20d7435693288abb00cc02f87c30866193cc17405f8ce619e421980330c9e5574ba686f1305e1bc421981b706a62c6c4ad8a8316a203bcb9392970fbe0d74445805f15f11246276982e86930c841fd41c192521b9c52e403b86922d42019c03b07b20d541ab83530382212428584912ff6) (ReplayFast.packedGroup 6 0x9041858973109225b2011c0010bba17f41d7806712bd007600084b70066263c001898306ba00fc00a814d0a7622249b183530b86092a001c033007e12ac0008993002a000c1aa801d00462624061852f06fa434c3b08148807f000425b898f0956264c2298015029a13ac0138189063614ec44488eb0bc6222c39a874106aa26242978423084e0704415959d130641343b08904806700540a68189004e14ec44488eb26c60c6c0008741021604bc29e80af007e584c058803309d60162019c189002a053401398390dba12dc255803306aa2ce40868a3709165594a6c89cb14ce019c159921e80b312ac5908027002a05340c4800109560c6c29d888911d6178cc1c85bb111a213c39a874108a6122ca4d860b0cba22e440a835d019e0eaa01fc189004e0c6c00a94490299009e5c184bd170600044d584ab16ca00540a68189063212dc5a884eb2ae603f455580a711164d9caba80af07ca009c5c4855d2e7e059a013c001031200540a689ab170612dc5a884eb2aea0f94255805f2d862e0c00089ab15f212ac5b28015029a062418c84b716a213acab980fd15561ca4360872b0e3e2a0c0b195510566278a00ac4bb09720164579400180020054258814c802b0004298820f002a12dc5c1401580de1cdc08980010a0a4ddc2958189007e13c4298820f006616042b98027002a15f418d917f07ba485c444870f16520244475846306660a9452482d92e3a08c2037c001026e12dc210403f826e254425b8001831204dc09f830106b2017c18d814d06d245fc90b888911261b7447587bd0002150419994e5123a0ba41a082b30482242caa88916800304dc09f830106b2017c0a68369031245fc44587df111223ac01f811300020d9cb93806f14de2d84ac3824104921cdc5038a3b139a5b24b6b4367807e0624019810d2b0e09041248a01146e5e0c4e5406f826e04fc180835900be05341b481890636485c36f917f111223ac8d4803f11261ef41c2888b0fbe0bb408f93532a1a1cd4229972701d25674305806f03120bb408495870482092415b88230f660944082405f829a0da45b2895b029a017c9d4912486b30c0409b813f029a0da40c4835506b214ac24d86dd014e222444588eb0fbe60e402fc95b029a0624176805f023d0c0609f820e8383114c1aa835306ba0df48b8884083130ddc0a68003031204dc4bd81b715c20c9ca248abc8347147439a845309d614cc44488eb10e21d943b1848d05820d9a0c4c00306ee0534494818915c2145c27883e3034614e444587df2b1227cc44488eb02921cdc2b9857d06022b240e091a9097a12d4543870f15860ccca72972714b90c060898377029a13c40018ae106aa0d6425584a30a56126cc0f8ac30dba5c9c92c830114b907061bb814d000606245708517125213c41f181a30a722224475814902261cdc56491a9150e10741c684bf0c02070220ec00306ee05340a4833312520624570851709e20f8c0d1853911161f7cac489f3111223ac0198133157a118c9e08a2a86ef000c25c80591561068e0018433088a0ddc55b41898312068c0a6418983120f8e00183e287cf512459440a7814e14da1abc78f281d017e03f811906ae0d4c0db876f27f2017a1efc4f122fe1e341c243dd86a60d6428286bf0901083e107814c856b1cb43ce424b86aa0d4c1e282b504950f3632b950c831300cc86c8188876f4ea48bf43998a4e1dca1c2c2ed07090e5627697d6870f1e4c40f402f86564e42001c003070e051c0a681b7027a0504398876f072a584c3f888f508c61f9a001c00300660074011802f28bd0e1e00182ff006615ac00a802302824b7c320986d0f2e15141c383990be10e1e17f949d070d0e662fe817f28ad0e1ea62834686cb145c22a43458f06501a0f7c793218100ee27798628007051c0a68141000613bc27886f130da2552001c003007503ceb7e888a8077051c0a68141027a259448295831311000e09e8141007610cc0a3814d000606dc0f74003807610cc0a3814d0a3214e444587df11124d8c0a080032c2603cc1959363214202bc0198573003a4f3c11782d92cb2210a0f7ca1f1356256c28c957e838b073c0e2920e821b2d4459c91a91525000e0a0800281e7279cab88916807f145c2898b64800700fc001810d065a051c0a6803b086603ca086c01d0ae600fc0018329278a051c01d879710265b742274003803a5c5cad4803f007610cc0a3814d027a000c1a3830301e71cc428c810d122e08ec4884003804615e40f7803b0866000c0a3814d068a0b9412687970e62042c28c810d122e24444aa81df05f213bc191873301e5043627880012afa209a01fc03b007e1a0400e832b0066008c0864321a79e4e9a01fc32b00660074011803f021b4e74165813d2b7d00fe2b58015007e06040ed403f8f321e5c0a3814d036e0cac01d82fd028204f4b8b87310ede5d140a681b70ede1cc4193867f0066007401180c304620b6401f84490f8612a40489216807f15f422788672cc100ee0a3814d036e0d4c01d81412e2e029c208861b06ae103c274986d007e00ecc368a1900020f3201fc5372b0e222c4aa9367007d032e2779812814f145c20e403f8e96425417c89108077051c0a6803f0b7e0c8401d8355265a0d4c98e803f248e0e6c053403b8076051c0a685790ae615ac1aa801d0afa)))) (q (q (ReplayFast.packedGroup 6 0x81c694818909c6134420680a70a9e53f46c5405d8062177401681db2de6032c03484d905ae1ce416e80c300c204d402e40cb80d2012c01893c70bba00b416782dd2de6076c0c594390f9a024402f872904fe1e640298d3b1aa608e4691405f8122012c2a5802d059e1cdc39c82dd031219fc13f80531ac2358c6918d5d00be145c20188811aad01a60258031278e177401682e1059e0b5c16e80692de6076c06a818b0f9a152c33c867f03120244a30823104fe02bc02987370e72348c065805f0272100c05440d5809600c403485dd005a076cb7982e105ae1cdc39c8d8f1b22153ca308d8b09de145c29b8889279e04f463a40c988a613d4a9240698002065c9e3873d0e7601a4a20804b00621774b7987290bba00b417082cf0ce219e410385af0316035469440698062177402593c70e461ca42a796f30192065c0cf8068819735846b18c6f019635720cfd6f30a9e00b416e82cf0e5209fc170844f0cfe1e64103819f0f9a100c02f80531a45067e6bb82471a5101a60b9802d0316361c2f28d8b114610fc9ee916120f201a48da41978062177401681da819316d42d991d68187524c15281a080df1ef402cc2ad2e4500c6018804b005a1cf4170873b059e1cdc03780590d021cb433d820702ce03240618053005a0b8416782071aaa348c05383a5073e065c0fd911f076a448a0cbd181076a46620b3c0012b5a5c2a061c0c9005a41b483280c32bc64222064c02d019241b40de9064819300b40df81c9223501be01682cf05ba09fc393806e80b31c9cb8d4053805a014c88d913104de43ba029d43504da09c48784031809600b48949165037a0b3c16e907d03b600c4029827f238209b4a748d550fea032402c8167278e1f320b3c02d2252024469181fb03f2065a02cd07d005a44a48b281bd229601443908393238646fc0d3867902cd014e01681db20fa44a48b281bd00a607048d581b7278e452c0d380592385014e016912920fa45940de91950386014c0cf917d0ffa43e20e0d07d05ae0b740e093c7034e0a8a0e0c02d03b641f48b288c1034e452c8e1828f0381070e0cf87cc838300b40ed912922ca06f417082d7030619e48df822d0b0906de1d2819f22f9069e8a5802d225200c48b281c30e760b5c39c82dd0baa442c150828d0e221c6c1df91c0833f00b439d82cf0e6e0b742d4827d0e521b4a0cbd0b1081246f20c4c73b0e6e16a4c494173805a16342c4913082cf062c8d5907d073e46520b1c4fd2239053686b839d21a5043e8a59143073a451a086c4e309b2134426f82172b690356016810d0812043c0d2906501aa427a087c1f9071242ba086c0a701b2030e016906503f64202053c44d235d017e01680a700be44aa053c1fb03f242ca048c02d05c20b3c102840906fd017e0fe909e80bb31d46c88d410006361a025d09100ba012c8e2809100be00b444f913a812300b489d804b238a424404893c7113e469a048c04b23c247148b7802d227642448ac83b110064f74a09910080970174025988b23c1012e000805d009645bc016913b2122070c018873d05ba137c048872b23be53a43fa80c9076245640ab85cd0bf2210a048d16f0122017401682cf05ba01bc13f8ed70522445a02ed0910186471402e8157014e469c312802d227645bc01881c305120efc8ef85a9231e0e9c2d191d3222e013c08740c3814e469c02582d705ba069c15240a7800201740ab916f005a44ec39e82e10e760b3c16e80a7238a17342c1859d0b3e166cc0691df0f9e474c103826d03f6378a053c02d2276227c848405d85ae0b74150404b85ae0b7402582a1009645bc016913b2122070c39e873b09b20b5c030819300ca067c0cc90e9026a469c026805d238a0e846a080b518e901768b7802d227642440e182cf05ba16742cf980d23be1f3c1368d54809745bc016913b2122070c39e873b09b2137c0258065234e445c02e91e109360a442458d6d1e7a065c3e783a1009a167c8e2405d80ca469c848802d22761cf439d87390bae013438885f5113e4712025c04b23c2017402fc173234d01768ac916f005a44ec84881c30b8a0174403805e80bb45642e2804b23c245bc016913b2122070c01893df00ba477ca7487f50192017ea6e911680bb1cdc39c871f271a529402f8467231e62848e2404ba2de00b489d9091038600c48ac804b0e42200c9ee94e923be201c154911700ba029c8d38063019e43a2053d4a50f9d01be016873b059e1cdc16e806e812300b489d873b0e6e098413691df0e565c6a037c27d2e35017e39d87392ded016616b82dd0dba0a8ca15403f887e4d52019c31905da13c4c23811e804f000419881e304a64b2cb43811730ca582401497e72e6d007616c82cb04f9005600084052b51000600a814d036e0002001c46326c2506a000c001031200540a6802700060c6c1f34001800600044cf4003897a00744448003002a05340008741096e2b9c011c4eb0a6d007625e8189002a053401388eb30724d8c00e853d09560c6c0008741025e042c3b380030e6a2ba424484b715ce13aca4d842315c900760008003097a25f2001c015029a111c25b84ab002a05340c48027000214ec444888b111a23ac4349367109e60e436e8033131e264c2758453235225dc001898306ba11c4351801d00461cbc3c7867f134a1cc4be6841726d6) (q (ReplayFast.packedGroup 6 0x2a8452385818e6a042c127979f0afb1facb09457b8af615d43cd844b0cda1a222bcc15b02aa09f226cd5ad0af204f426c4579935a08ec4d8813d2b3d15ce17f801302b20554010883f303515aea0584e68abb2214b92454ba6ce1f7c17a951126dd15262a4854b25320e94948454b87360e7c9494549a3ee47d41cb91f88a8f17f4bb44543848a27c22a0c9a1066e2932271c5ff2ed113860ab81592ed219bc11644d9848a092411f89f113ca0cacacf44d18dee1bcc06a9868899f0ab414c44918c5a12443bc84cb09ae4ecc165861889230b1c16993b3099e1862226c1c127f50b76383838c84eb0ab413a41d382d6074a15cc6670ef5080e0c693ec833f479c8f191f101a6496a032c08f011a2f6a013c20330ca0b74195968703c60bf416d9609036e0d1c140827d02d219d40cf806502aa009ca32906b08ea5a64a32811109b60b6c270811305fa0ae42268c7f1aea36ecabc87eb1b8a47b43c98dc688eb136c270849a889b5194089844d0e5231f2226c64f09b61384a9e88f509361fc42269093010a35a2226c0851b450ae65e18b8b175e59d424d8bba84070b74195968703c60bf49c396150572080c9ae8177008605340db420386560bf41a382b904060a0c0f196150b4611a4338844d027a513a234c231032e08aa15cc2dd25960cac0f182fd270e5a1c1a394d326f2081430d817508ea579c057820f0a9e1e64b4c87970c8601b42348519092256f429b82b9064e0c7c44596891ee912462748125187d11a668d873309de4d646798d1d19fe14dc1e48437014e222c15d82fb10b24d9ca4d8ba307d21d14c1384691a0d11d617e832b29a60d1c338844da8be0184017406580c60194115442f885e11340e581c92415113621792c3039a4812217c1bd2cd10b7617e82dd005a09f2213c2312dde083a1bfc02d05c20dfc1028671036d005e00b800d01491086843812c883b13ec046911c88371ccc27a88168833150c83144178a3610f41be842e881b0bb447788f50fbe1fc408f80cd214110160f586328807111c29d44018dee19acc3543e78b3a4ed21f2c08507c74f0c01f437786ee1dda1eec51300450efe383870100950ed639a84190836205c4778762876313c48bf43af8a325a2a1d6c64b2bb10ea628b84eb0f6a4daa1cec4530a6a0e4e93a8474871f122c1d6438d8a521dca1c4c4f701de1872083c7570996134c3bb9387034101462c58051037644541c7810686f315bc12985710aca05ca1bbc5cf2766183c029436983c643cc9c843678316183c35b864c86b3018c9ed43558c1e1744025435388224bc40d2430185aa61a416482c728121dd433180d480171f5c005908a85af0b7439b82cf005a09f436c42ab8a325f7a154c6950e361c52151c04508160de42d4875a80ef184403b83d680030004bfe429f80025832146c001284d0a2e000962484ff0004b1d427180025e42136c0010d65092e000914c84430004145421780025402107c0012c9507f6000963283f30004a4841d7800259320e1c00120b5070600095c2836f000485541a7800245120d0c001053d067e0008404832f0004ae5418b800223620c4c0012a3d05ce000951a829b0004a46410f800254ca086c00129e5037600095a281ab0004aca40cb800218ea061c0012b250246000944c80d30004a20405f8002505a02ec0010eb1014e00087a4809700042c14029800200a201cc5290df21dca018c2dd0e720b5c02e803900961c8c0298069006203742ee802d03aa062ca1c805f0555014e15084008073014c034803100ba024406185b901ba00b40c5934100720ea48b081a5236e1634a4a4039805a17740ea82dd05ae0a8c01c906c812300b402e80310bba012c034805303aa037417082d70866024483483a7074244fc08791428123012c219802d00ba00c42ee806900a6075416e82d705460374170814d01aa032c836809100be0e84086915e829b00b402e80310bba0754025843300d2037417082d7211a0e9c1d091872342043e048805f021b4d0411687992fb903562dc802d0bba075406e828f1ae21ca40b98679292a0882061d147075241a2029c05300d2017401885dd009600b4170873b05ae075411580c301aa0434863821b22a219e44558499021d043639d8217021a19e4455849902990356018805d01ba352a065d15d074e41b2061c2e105ae08ac01685dd03aa037406181890196352c10b810d219e19e41d190d681970b8416b822b005a17740ea80dd0e6e1ce4863854f1a96370c6e28dbd064a032a061c2dd05ae0a8c170822b005a17740ea80dd059e09fc6a58d5f1ae2030c89e911904da454a061c02d05ba0b3c13f82170186432a029c03100ba03742ee804b005a0b8416782d70e6e1ce416e87230e520a8c13f81d504561e6406a80532196153c10b8d4f1a9a352469d8d3d1a7e13bc17a987a80a700b416e82cf04fe030c0298d5081ab0b8416b822b005a0b74167827f0e6e1ce489e911922a6431c136854f1aa635846b18d3b1aba0c6c065c21b09de5432061c02d051e44cc8ed90e704da085c69d40a789de145c3a140698062177402e802d03ae037402582e10e760b3c16b873705ba09f46aa80530e521b4c2d182071a5201a433c822d04763502034c0310bba017401681d701ba0b74167827d1aaa014c02587290e6e1cec36985a305c2) (ReplayFast.packedGroup 6 0x61d45b3844715dd00864ed89e113a2271c27e843f305d006e0aa858305da055c0ac960b04120814163822d0456567c327866f015e049c07380212ed200944e085210831004e0aa830b00260bbc17482690af229ea009c15902aa0c2c10280a13036186c124826901ce006c093959f066207cc06081f70a8e276c4db963d002507de2bc81f683e7055cad7855d10662c5c5c2936703e5006e073861b0036138418d833f06821304290883326ce5e9459544e1826e269a19fc21102ae056418d8341106220cc47593670ece193c11683370a8225fc0f9c4f92f49006e073861b04220cfc01081f3003623bc9b3801313b6150427041f381ce008428b8521004a050c4ca4025866e13844e3402193c2269c19b84e08037055c0ac87670c9e08b419b81f28027004c00d802500425e9427784f9160e12ec586455d8b0a56ba2a1c24f28b5039e0ab815901cd09a618695fc846f028c1868641303508763bf86412ab9086e1799062814756b405189bb0492150a0fdc85b07de2ae20fbcaa1055a29e20a5c673045d03b60358a5a81cf0ce410d405b896e016a035c05b08ce12742c18a7114f629e407680e71112222c9b187df094229ac28988fd029601ac4b78319025e14f402a80f9001503b652b80ed05da5c8c41b885d01cf12848928a6a80b7016c2ba858280b715b42bf86d90b060bb40ab858900b62d1c53d97270fbe20cc445912516ba08dc1a082ad0fa22a9a02dc05b01ce25bc0358a57062a0bb40fb834103f64afa0fbc0e712de01ac52b80ed856256b44da40e785da0c6428c92bf068256b44da8243056227a42bd8a5680d7055c0ad90c480b75dbc0ab805b2a220ab44458a8f0fa2449459a405baede0bb40ab815b0b3e016cad7972313164314547405baede1ccc176810902ae056c0aa883110661f7c9b393532116136484a80ed01ce09a402d90c5151e56242ae405ba6c623fc0a5898b063214642be812f020a016c10e806b03ee18222cfc15702aa4ae494692e08abb15744fe4589893a160c5b68a712ede2cea11bc31906360c544d08b85046e2a9a2bac59f16f1127625d85890aea160c5bc849d0b3f2d04bb78a788b1315e4163813f0b1115d62cf85750b0616d409f85270b6605542db85b9130a28c4b408b1c8b730904aff89688b6f22143f545b58aea149cbfa45b386320c5c09f89688b5f1c7c141459f89762de22c6c45307111626182959f2fe915d625d85750afe1c3c2c48157054d162e3de83848b13160c5bf858b070a20c447585888b172a8415895ad13ad16265ab91a91541149e29387888b0b20c49b188eb04cd160e4a682490a8e241a2c0c2ad05de4dfc3a4457d8a3210822bdc4ef02ae056c29b888b26ce0a84bd282c70c36606a26cc4ef2b2d0cb69b6834084cf4284b21953c846f0ccc0ab815b2225086e333822c843313bc29b42158a2e1d9a0fdc51514c102ae28685c08147056c0aa84d9058e09f405184d92b5a0cac52389d7046e2842051c0a30e6602ac26c832b065e0cb418984bb043207ec50d89e912c2279450482f5049e042c29284ef0e9223744758105042a1d9a0fdd5ad09b20cac19781fb14a608dc4f041fb81460be410c84bb2b5a02ac26c832b03f628844d88a3f049e057c1579393007507ee11b82192b5a1364196895d03f626d210cd5ad09b20cac19489ed144a08dc4db41fb8156028c085873305ea1364189824f03be20b4474803b26ca0cac19787470c36099c25d857b1619028e26c832d01460cac4b48961046e07cead6895c81471364195832f0146286c5298237018356b44f040a389b2042c1948313014603040f981fb2c26093c39a87eb2f3e2842060c10b01461364194814103e603040fdc23b13d907ce11d89e881831cd4085824f0afa1364194831301825e7cbd385848147136419580210e6a0ca4189801302aa27945268a21144a0bc412781fb2f4e050451a89130146465c04580ef03e507ee1958a4681832a9c50a97bb14f502ae26c832b06520cbc19683130156030450a8b8514f626845538581149903062c184d906560ca419783130e6607ec08580c114fe286c5548a5305ea077c127880f0fd60eba060c1fb0b0613bc26c832b062603044f281411226611caa640c183f6162426c832b065a055c2c5953d0182086c10c92788b1707ec47a87f12c2507ee2c4858309de1ccc26c832b06520cbc196831302ae05544b0896f134e25d44b482f90a2e093c0ef858b11ba1d2c2c6876711de5e7c0fd91348b1b195c4c2458b91d604143b3821922ad16261a184d88b0702ac2c184bb09b20cac194832f065a0c4c5048b73132a2a6451f8a7116da099e0ef824f05ea042c39a81050fba55340a0894481571a8c2c1879326a2004c01084d9058e1d5c28480ab2f4e0cac194832f065a0c4c2c2826714fe2aa44d38a53162e255c5a682f1049e042c0ef934d012603bc3ee90970209099e133823b1441099e39a82f104ce25fc4c5897512d224049a6824f03be5a4a133c2f10e6a042c1338939146a2a3c57f81df2599099e08582f10e6a05542c48a251516247c0ef934d012603bc3ee826724bd162608582f10e6a05541278581122628bcb9380ef012607ce3ee81f324bd161626c832b065e0cb450d89e912c227944fe890d2c5e5c9a2c1ca1109b20cbc194832b065a0c4c53c8b7f1336))) (q (ReplayFast.packedGroup 6 0x13ac08585130f6e0b0c3f3872711111f9e3f385348f6f13ac3db484982160d3c1a8873309de205c4458218908f110c0a0962b159a091c50546d98e660d2c1a8834f09ea1ab436c48278282209a420c13d1319209e22188270d1e2da241fc137132d209e413868f15a9209e2898827061e0d2c1a887f727d61e3c3518b4309d64a2c29b4827896e04dc413883d86362674a248b26904f0c3c09b8827063251240ab8b30904f05544d4481388fe4c62214c34d069e217c21447b78a261de22f2c351069e042ca4d42c18a260d441a697c50bca1edc16095448feb0d441a785370fea222415e82bb1055201e0aa8b8090070d2c1a8834f231a4624a4d47fd8d464dd23fac351069e008416082c329351d061a5834f09da11143a047e7887e2cb23edc24114811f1e333978285470c3c28682a301551f0e39a877986a20d3ca4d475980fe1d063e383ea8de3110c4cb8437130d14961a8834d2f8a4eb41ee4443828e1f0c09f897908861bc427b81090e82149238dc351069e1cd428e882a88871f0c0a387590f86051c2218adf09722abc55d843d0e22149c51445e586a20d342f2444388861f0c378413982722642221c1470f862b5456087c308861f0c09f89790e3661bc56d471b864e12943e18ac70a3a042439a8351069e13f440b87eb0e351d1e1a5834f011a13ec1f547418f8612e4557843d15751c4619187788a4b2aec1a8834d069e1d1c05b852305861c42221cab50e6a1f0c25c8aaf0de204fc4bc84430a4a13ec1a58351069e042404687408fa30f4402547cf827a26a23e6c6b102991f0e09f84bb09722bc4593843d133a1e4459347b5848e258a3d2c9a30e8e2cb23c8c3190e8f02dc3a3478d862e0c644b547898dba12322f2c5e510e51dee5b18a6d0bce2d623bcc0bb0e8d1dbe35184708ec71f7cb27476184a650423afc85b07e11d6609f89788e8f0d341a78523279a04ba3a2c61b07fd1d0e1a6834f087210aa3a0d4f107d51cc69ea8a048e4f4d8caff8b2c8e430bbcad7471babfe2aea388d25510a11bd61a8834d01fa123c43c87f32af11bc60a18147124d1b66a1d88528d7f0c2436091728d6705b42fb81da8d37360c11f8e888cfb5d24a0a4677841e04d2335d827060e557cb72464d90964c2231dc1e3059209641039385008600a2319c331031a5d02312c625264a0e6c99c4625874e0e8498c44e38e9613e427a8fee8987138c5c84037879a130c01b461d8b7e18469d4821a8c13078c0a696a32d0917e627c83648be30bfcb8945e5869e0d4440b45e38662552a2eec063119d171678c90250d5a40f203ac22900ea59f22e1c5390a2e146468e43cd864a0f322e0c643273d16fe27683648b7b1904344415b865e0c0c284815a8b7301b477843019d2246a474b401380260c020adc01302b507ee00981fa846f004c11b428580260a12226c01308990d560098354877f004c1df437980260de2146c013051916d6009869a84e3004c138426d802609b2125c013049508860098220842f004c10b420f8026083a0e1c0130385070600981c0834f004c0d341a1802606820c4c013031105ce0098172829b004c0a6410f8026043a086c0130219037600980dc81ab004c06a40cb8026032a061c0130185017e009805e80bb004c02e40538026014a025c013009500a600980288b670f24170459f8c365a922cec5092eb9162630d96ac835f559c423933f074e49320d6c1ad25c64b140d792268b0b1e3401f458389de00fa2bfc4ef277a4daa2bed363075d15ee0b694b28af3418cac48e308aeb400c8318c688ae71a2c307868c8adb1e44a3f454782ea0a2a2a0c6f504b60a921ffc30f30610fd61ba865b07fe0fd423b84e689c72e949b58b9c89c30c6c28b977e89a35614b9343018efa134435f8300852f0ba414b42d78e760b5a1d1c1132dad061e1d18186898300b4a6644918efe124215cc3390571011e1848046893b1424c3343fd8b3a61f2098c5250261075e16981d680ef0ff403b43778c6e57ea0d3d4df034d048e088812282e70cc40b94297855a0a5a1b4c30725b1092e198824a868b1ce4b5f42db85b65bd219fc2d130510b8628d969483af0b840eb41c38f0a070a142c529077e1dda11bc52903f70c0c197815a83ef096c350415b8f060ddc1a240c18182056a0f9c77d05a9056e276984309e22ed40518d9b02b31afcb6140c1814613c427580c117720c3c1ab8dae82af0c3c0aac77f281d030625b80a330da0304b1580ed9b02039e1238d34818313c45df40a389de60b42788bc10282360cb1582471a6d028619787870465016e0f195de804320f429b4013814600840094025888a038a009c013014605640aa802530364d74186830b00b60554c0d830b124a0c3456c815926ba03b4569976f096e2afa02dc24100b500960098025048209244d88547148d01ae39b979a80b7016c523402580d6028a009c0a3002600940aa823715b201acc0d830b124a221427e888b15a612ec565803f157101ae11b8ad902b2055430d8643156613e4035820500fe02840fd88e48143056c0aa874b0e8a0bd4351828514b501ae11b8ad909f20b9c185874b2ed62492012c0a3004305042b940138026028a00dc33905c9004e124801302ae05642bf815504d2039c2c1849d0036190c1b4935d0c9e01ac010976909c6151c33a86772e36) (q (ReplayFast.packedGroup 6 0x110c37c8b6885ab110c16a878516d10b562218431159a127c29682d4893f110c4cb8b23088610c4566800905f613f4399810906a20d3c291882b102e1f7441888dd0fd660743eb941b00fe2904acb95af0e9609bc30d87b114e6534c50544738672110c1198b5301fa54ac54d4431801213f4399810908860d441a78b6901421e1c5a98431132e147c40b87eb164655e4a0d8a9b2a562902218c44316d202845a98787015a193c591800909fa1ccc0848351069a0d3c28d88510f7259ec218443b80fe02aa09cc30f233604e4055409d812e0274014440b8f0a0cec1198b1e8813146427782a3863261120c9c515130d00e61a5835109d611ca004c009007210240c98141026e25e419382a28013102401c87350326002409b840b0876264410c84ed160a58ac1238a04887710ec250883c88771cd44c682190f6e58ac12389fe8817145c39a84eb0bca2644255899c881300242218b53088612ac5b4439188b2141c24f86cd2de2609c2048480846f021459141b98a422c8a09cc40b07fd00e60c98009088600e409c81b916de2d4c5ba84430a1a08dc5668529043a1dfcaa78a0b047229020dcc193007204e40dc8b7b17020c3c294843b168613ac09b899d0a32201c3bf8b0f2aba18b431c83bf0ee62c9c32783908877064c3bf955d26a218b402f82dd8cc60b72151d449157507ee3bf96188373002401c8b58827304e436c8137133904e62218b6881771c2c15c40398326002422181b903f60a8c21d803916a6028456640398e6613bc01c8ac7043204e201cc4ef0e660d441a6834f0a521be405087852a9e00e48648abb1452193c4bc85150176042c993843088772d7c0508ada85470a8c214cb5f0df214a42218b6f069a0d3c3c2954f007243245968a4f0f1a193c4d18515017610c49e5812e872310dc21442c18df20fa2151c3910db20a8c16043e98f0a43221c8c44316a614a43c282d5aa9e1f6a160c785132244dc1208a3885471b6412086f90a520ae43c290c912d507ee0048193037207ec5c3421986a20d3c0858519293507ee2218b750db204dc4d441b98f1e07ecaae81b90c7e2c620dcc1fb03721fdc58241b9861e0b549a8955d0372055415141b98d62168c2b0834b000a156c1a686f900720d540c5866f262e4b9498986ed11aa4bd4404828f037248220fdc3d908860d2c1a8834f27060564b6180dd0f1e186c3db86a3058211c4436885b07d208645a981fb16e90b0659b81fb169d08662208437163e07ec2538af683f7198c01c41938886251c10c81930722249a0c9c443128e07ec28b831b0582240c8bf950d1112193c9db82470482243c48a81e3066e08c449980af087e064a1c8c43b02160e4221dc443128e07ec28b87c283f700244a08443128e0d441a6834f12b214a42aa89030216146421d8927065e07ec38889530f061ddca4d871b89324692388c95900122504294843b124e07ec22189470aaa240c28c87b483f7110c4a384e909de07ec4a9443b8886251c4ac8555120600244a085290db2254c3bf954f122a24cc22189470012250405d87112aea10ec275892b093e24ea36cc519109115564998555088610fc4a345558012250422189470a7622249db85550abf0ceca0e4555815e24cc0c9c34d069e040628a842a80130404004892703260e4609e8902832704042aa8443128e144c085819312b21c6ca5441938216040400489270aaa110c4a3851306a20d341a7853729362224399887112a65f143c186dd02020024493832f0aaa110c4a385130eea193c499843f085100260808443128e144c00486f5124215541608959066a1ed44a98351069a179429b87f5111221c4be286dd29ca0a9c48d82b3129e24243be8193032a0e448d242c18e6a1792004c555088604044a3890300122564160883710ba45fa004c1010aaa110c4a3800912a6144c1a8834d0a6e222443897c50dba43243be894e8583040448185550886251c4ac873506360b0441386dd12420ccca72891b05d20d0415982411212554448a45558202110c4a3821989d624ec276892f09de254cc37894e8203110c3d28101043215543db815916d115562218b090aaa4edc591851b0e8602dc41f45558a1a110c1a5834f10ae212c1f8861b2aba1e3c5b442198f4a086409b898102822ad42aa879115f5155621f8afa84331e942898101088a13b41a5834f0eb202aa080c72702821b6428987e70e66002455a844506a20d3c09b853512f22224085882a8013144c2b08009000a0d442ad85550abe0d341a782ef0f6a091c10c87f51112222c9db887126ce5f14247874b04820a4408087d30faa1f6445788bb11a6189c37784450e8260bc066842b0cb91b6639387e708862c242218137108e01b44cb884b0216147c28386d8908f110c399834b06a20d3c09b89970216147c428885b108e0faa425c44300fe023c092830b1415211e22184391645209e28e8351069a1ba443b91a88e4f2c4c2218b6f09da144c222834b069e209c29a888b10b20fac0478a1706160494283813716921c9c4d1482788862dbc2768513088a0d2c1a787588fcf110c27784f916111ede22187b7167a13cc58447b789d613b458047b58e66179236cc443167a1b6453947a5904e211c28987b510921ed40938141108e2b6c18c8b2d087e1e923dad62b028204dc3da89788e4f) (ReplayFast.packedGroup 6 0x21f437c474382ee012a3a0c8b10e4d002e62e846318890016002800a8e6300143d74007800a001a393c00510a91c6e002887a8e230014a614563800a158a37cc00510c91bd600287a08de300143d546ed800a1e8a36cd00f010a40e235fce4f010a38da350c7630fd519be06b97008c77428475f941b2025183e17f815a8833148c05b84188bcb13d4356874c8bab0cdc0898643060a078ca6f94d32c2a196404f814d2d0e109a2cfc0b5016e3a9a256c03f095916460f1833702261ce429691210572199cb3f82e527221a7414e87148b0f0c5c75f4561886240422adcf011b460c140d381690c6252ca18ec24f063915569c485259116160a264c43f088a3f82256c5390a2e404a239c7990b0d110e21f9010886310fc01b4429800a0be419384ef0a720fec444888b26c623ac9b380852512618c3a586910b76163c30f8896806700cc06680d72fad102e12397e287e34e2444543e984a647b21d9cca9047632421c6c64328310dae0c4863a86ab14342c84351865e199c82f9475068e1bdc37982cb01965a8cb14434f802211921a6c16911090d2e27780a70b3e543216ac14d046109f60f183390cce417c9c890bf0d3a175c0c49384846f0ce4bc9423385fe12b210cc3032c8106e61b58148832f0c2c0b494b303c6596c9bc828304fa0b4412a82570b465bac0cb81b683270b4cb2c415b8f32529a083c36f2dcd00e63bf841e801317541f840058072041c00481b909e204241a8834f164e1454a4d80050e661dfc5bd4005801206e42788351069e0424a4d8107000a0d348648803234a1c6c1d994ec820f132401cc473001206e4278810906a20d3c01c8b310a2a041c0ad8b86820f041c01c847330de61a411b8b18820f06e401c8473166214541198107170d056e399949a820f00e4239878f05a900e600282c1096e056c0dc819304321b74083803915821494563410783722a442928a9480730024176803904321b7425b810703725c8c156834b0a4a29941488b48869700e45af8a6d05231df41aa4039800a06e401c823380121ccc0dc84f102121de210cc3e90009064eb6c8004820f20dc42e88330fbe00240dc84b70326086489280050efa1f04056833b0e7211cc0048b372e4e29b43bd86c121820c2428482830c1e041c0bb84308433056c00481b915b6449421441939062001400481b909e204241a8834f0e6620ac01cc5130a2a102a002c009043206e4278810906a20d3c00289910072268c399819329350016004821902b625e423981b909e2158400283510ab60d3428991250fea222444588710fbe123cbe29353052252b43ec88d30ddd00e601c82190942267201cc21908e626a43bf8219131a00e44b88309037208cc0c980228467086423989a9007225c400481b909e20d2c1a8888b10d211c4351899d05020b44119415b843206e400485e50cde04f44d1838d0a52056c4c086f10a761554445438d8d4217943378219027a268c3c18009037213c40848351069e2644289949b071a110a350c5e50cde086409e89a30f065e9c420803906aa25c2337c13d037200242788351069e1ccc084949b0a2a08644c345e5843211cc3e7455590b21d1a27bc30d103e0dc4bf685a90ea913262398b80843300240dc84f104320af428c853711161f7c08f82c3019a56f2221c1b9001213c4221834d100661648d2438d8a0a0d2c3c1838d08fe4632253c5eb01a911ce0dc8517001213c41a8834f0e6a0424a4d4237801206e4278834b069e186c320823680bf141402f8752886300243988b0487e34efc031840683ef1cbc2fa81f700950e2637d953909aa0e24a3b94750cc6197c06a975100950e2612d95e086ab1cdc2f390c106121b0426684cb0c7218b408381a105a21a843b9866301a900e60dc80092e4e03bc3f0886b00710b560048351169e0e2450e82d51632142431f880106aa1d4a1c4c00906a21514aa383558d460e2454042d5801206e4278834b069e024c9ea87e30fc2216c43583f10072186c07790c1150108de50e809327aa1d7c3f141b98012110c5b48355161206e427b84fd167a61bc5b741b9888606e40048237159a0b545ba831b0e6a04241a8834f105223d43b384311482195c5914431888606e41a7835105aa2dd439a8009021220ac4188237159a0bb418d83410aaa110c11b8acd03720b545ba800902120d3c1a88735105223d4a8e86dd055a0acc54d955113a50d562218237159a00240dc834f06a20b545ba8735021213ec41587dd29c508de2218009046e13f45b784fb30da2c2211bc443069e0d4416a8b750e6a002408481b909921fcc09e8237132d06e622182d503722dd216ac44305aa2dbc1aa879f15990d562218b69088610c44cb831906aa2d4c28f84a7167a0b545b780090efa179454d86bf14e62c8cb9387dd26c604b4a0d847314811796221835516a610c44cb851f0de910c622184308aab01b453944a788860b545b7801316d110c63ed844305aa57445b7438d86061e0c3ab435588860b545b7877f086214a42218777071a0cbc19c8acd1482129c32f8354894f110c16a8b6f04721514505435588860d5459e8009086214a43bb832f159a4f8454d838d05aa2dbc351827514e6198c0614355888610c42948777058e0e3416a8b6f06960d34282875727661b2435b83551025127e32f84908863)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x315c2cf813d206a5534686883f2e5d0d4613e800b0766050409e87f706a21624270958718b11626333878b104e10cc21f80d70d121624622459fb1020b2c3cc866720be204c42290ed28ea1a2c37b85fd2c390d4613e800b0766050409e87f706a21384ac38211105210fc62244e197a632443348e4e86a3620416587990656199c4098351217e1e8c264927087670ecc724823b1d710ece0a084e110820504270813d0f821efc1d944e197a608ec5f4400b84fa13840058c570b3e20f475c459f85fe04f4b4c8d0d206a584c03687eb1e221f7c10d8ff120621e643e1400b89c209f417f800b027a62043fb88071005002e270800b04f90c0617f9698801704f42cf84ef05fe5a6418085f10c7640e43f8866911ea002c5f445f199f632a41e68d12860313bc2f8831306021d045f486691d7d1d0605a95bc86032e7c689830110da33ba334c51909de0c9cc23908b01ae0334c1045f99d7608fc6db44e1828209f6270827d0291162e17795112b5d155606b853884fb13842aa821104fa17e47d48ac51c2233647ca858b30b610fc2148fae8bf3091c6488e491c6e13bca22458b9f52336427787d91f5509f62aa84e100b6162c177824904fa36d46868ff1063201b4788900d0a4602dcaff87ef26c61ee441897650c9e5e0caee8f6484fb162c124830b0aaa078c02d811109c213bc13e874d30b617e426485391112222c9b1877726ce193cbd2861b0ef612f42fe8655889e1a1a2fcc74d05de31e46dd8d970bf2222444993cf0f7a0cc41a091911ad909f627781e30e720ce442282e5015e09f43c284c92fae343a328c29d0d3a59922c5c55500b613847d48cd91f1213bc28c84450a723eac44487d926c61eaa2aac40b0b0e13842aa82411d7232a427794451d4d15562708fa91d0633641d7936311123ea466c851909de58acbe4853889c304dc27085550b16091c5e98e49140613f43348e4f063621b471b843f0b060fec444888b0caa1944475936730721364bd286910dc3163c3a04669a242392a2c5cfa91c2230742add5831f2915563c8824910ce155462b8db5206a01b418d963f1e2223dcbb787672a3a408432797831eca12dc334455583c60cdc08988730aaa21e4321858b2ec6156c807858311164d9c9c4888509b20b240b686a310125aec22e8713084e50940a6458b9ab636ec6d185831116224ca88858a8ab7044c19b855510f20f6427782ef03e2156c21f85831112222c44988eb26ce4e243de84d92f4a0b242c796bb0ebe0d04a888f1714d23b4c1fd98390dc2195432887408ab7156cbb784b7200921e627784c9095a222c44987df0f7a41dc7fb8ef910ef54441c2455584c20c142aa855a90e713bc1778c451776317421f858306360fec44588930c9e4d9c3de978309b25e941a08c0b0d46186c156908f17f5219e19b86672722060c2c88305059214b415c86dd10ce3c446da82972d763d92433c3370cce4e440c181e30b220c14164852d05721b74b3f912118b2219c43986431b6e078c19b96bb2ec61c54a57842690e73be46cb82972d763d2a433c525201d1e467d48c1d1f2a13bc01f888b0fbe41dc7c487911f55138620584e10b0f37541208e1089c3219c120824917d23ae46a384fd10e63afc4368e9b09c210cc256888b112622143de8169070a544473244e19d723afc2c38ebb0c86145c2fe94c10c9e13843b38e6511de0c1485b91ec90e713f4753803f111622140b681c31d75219e7d48e83183a08fc6be88671f5e10c47ca486da0ee4ea42fc48679f523e54277803f111622140b681c31f55149683b87df0a491e3681d813d0f1a3442432c2f3023d218601f93a929c5217e1d793631112146427684548ac3158481d4857802e513a42ac61b2d69214e64880b71c6d0fae1ae83ea90132024789485183125cc2425ce4f18ba560c80948498bee5692423c36d00fe5b9a2c3c31b0b0d21066ea95831d4d1d063a094c8907f02dc806483d827a315c68682372e5640d211bc78b046d209e277813d0fee14e444587df104d20a65cf8bd3127e10a462e482798b255347254813897a1e641a8844e90131ab48114807887e403a401c4ef18b20fc429c47f78a22616c3fac78b2a9d1ebe28c87ae8fe7204438d47e78de21c6a3edc6670672078c85f94d28fb3199cb4e8f2d1f2a1ed601f93c32e211e468908f952b2210fc3da8e112b021e423dac05b0baa3074772976f096e3e7a3d5cfaf0afb02147ca43b39d7613bc1d987c10f5615f21d9c4ef028231143da83b28fab10c480747cf8fbe61423e1c2ff0c8605041a3969918ae0b4c81a86a184161a84b0947ab887e0ecc71b87ab075d1efe27787bf088e15f23e0c51907651efe3df83af0fd61f7cac484bd1c391efe25e8ce48afb14e4ac088890afa3242180c4ef0f320bfc321838d0c1e5a641a3985b05a6082c03f908b0fba1f7c9b188eb111614e42238ce51e7a0ebc18047b7888e56023dac3e3075d1ebe28a8cfa8b3f167caf647aba96e56223d2d62f20ed1e8e3d1808f011a2f4a3d1ce2b011630e23d0c5190f7e0eba3c8c13718391e3604290108d7f4d8c35f47839a1e0c643bdcd0f2bfe403a35fc6bf19211de632e88bb0e4d1dde9b188eb0eee1d9ca9e852119f51dde68995ff20251d7e18d83151ed11d6639d93f08ea72e7caff8c448e9b0c6c18c8d128e8f) (ReplayFast.packedGroup 6 0x20a60b495588943092463e436586ca20a4276883f2c561284800483f89d613bc3c6902f1f4e09041d68eb690530d94255882888132374473936310ba1022414cfb9026e3474a22901c86cb128c1b284eb0956201c02d8752900f13b42758fea86cb128c2558365090604dc403882907ca016c41ec2411d5520a602d83cd879a0904652480790520f943fb88891116224c9b188eb26ce1ef41d790a12a7a02cc003883d2036201c755483d9e0a01647ab4829905233fc01f88930f7a0f3468d88071976332c02cc2e900b10f361e68cac9053209c44593670f071e0c68348278b061fda1b2c365101258ac40984ed1f19204e1f28f988b1302542c44809826e3372403c30b0222078c19887590c8209a41ff85ab0dad200e320938486cb128c1b2880307ca3b847c9880307ca0ea43498f9a900713bc27586931f491d369b58f9a86cb04dc65a84a3026e335c275836519aa0f3401f8c9f11164d9c1d6936b19bd0d961b2874c8f1b13ac3c647f78b7e3f8a3ecc09500511a4627784ed2005001e475928926c614f426c97a50e421a442c79191000d1f567c78f8726d63b7a3e1c16904d11f0632083fe8f7f3a642188fde8f57078c10247a3887e11147c2479189d613b4676478d89da3fba3c1c2ef26d61d2465d86a30492411c63e477b9d8e10c480d47778a2e14e444987bd05d20d0412082ad1cf11dd621f84451fc51d7e73484311e091d4e7598431200d1d363498cde8e830904658436589de335c669936b274a0d9236cc6ad19751afe0f185290672199c15c87010e0e21422fcc30b2a2d15862be800b03a60c0c9ce85610d5e17e22b0c5870d5e002c0e9857d0c82138440f819706065e4c169832f040e05a462c8ff3088a15842e146af8afa002c2a281d30c82207c29883032a8e0d1c16996850bfa182634685b7897a113a2cfc2f32d79161e09e81d28afb002c3cb81d28ac3222c3ef821b1e2513860a081d28993070482f41d38016074c25d950b0b0d13060c69786895b49bc933846f24c1074e0e98fa90016090475c806d206212441238e4889231e3c18686410a8a5dcc35886088817199c248954f0996417c37b86f30ab60354ba84395898208ba13ed773034107ee276835d0a6a1abc1f641d3872a05241ca81fb001609f431f81d309921d7418d840b048e092471b8bd31a6210fc17684f1095a60bc44488930c9e23ac3de983906821b742f18dff1c960ab43c790c11bd513261ca81fb0016212cae8840a872b07ec13e81d300161a3c27041fb801609f41ca81fb06a3110c0a441fb903e1e3c0fd830d02aa0d42221d37504d216ac186863f270a010c0f181130baa0cdca6d806b22821a640a6837700950e5640f878f061a055402d81fb06a109f60e9839504fa110c0cb87a3099216fc44582470fbe60745e94443826e110c27684c9848e38aa221c4c90eba12b444482470d7d09f60e9839506361d74005830d0c82110c0cb84c9095a60bc444888b0c9e4d8c3ef827d04d2078c9c2804300fe5154c0e8231066e1d4a13ec24104fa538c74d444380161a4c09b84c908861d74256888926c61e0a221c4ed1fe50e560e9800b08860e54205884b2ba205221cac443099204dc1238e2b1922214c1ca455b834261aa221c00b061a190422181970992156c13481e3270a010ca2a88450ac1156e0058443032e090413e8e9b10c23a9a221c21d1fee13b480994450ab507ee3ea8eba83a7002c0fd8c1d08863e240e9857d1f5e18fc278830d1f2a10c401f8e831112222c9c293630fbe01fc042811f19b20bcc2ea8ee48afb1dfc40f81d28887110c0fdc00b03f61a3c7d541fb80163e242cf8e1103f63ebc2df888926c604dc2be8cd883f7023c22284ed0efe07ecaae8cd90c36146429c888b10b24ff47ca459f8d263eaa2c4c09b005115867fb8c5d29c61f7c44584ac8887307400584431f29156e09b8d1288d71434360983d304602aa221c4f1007e222444587df10b214542788109011a418c10d907b27fa20ec1e482bd1dca186c41596f108d63e7a0e9c55b1c21065e27884ed187101be32386350095002e005806f032e39340e9823b1d7a09146dc814118b656243ee93630f1a1e2cb9c8667202234448769711031a3d9a0cbc06f028e002c0378197004e3c540f1832b206608dc81d8517028204f462d8d1109e20bcc9e78327308e047c4448554832f065c0e9c1472065065e75e82ff2d321582037c00b00de12ec81b406f80163eb41238e4d04823af40f182491b72162481d806f1ece089c866818d2f0a074c1078d1080df002c7d6858920760c6c8198517049236e41208ebd048e39340378c5b029213c417684430a72222c44987df0f7a418c1a08ff5055a175478a406f826e016c6888ff5032e16fc78a889305d201ba2c4c00b1f5a091c72682411d7a09246dc903707674b5433383390bfa1e14ae787750de60622005c00b0766051c25d85879f5613861238e4a8817102c2c343b38016051c005859f076616243a0824909c231646db85271a1e1b643f593630b6e20c40b4858b1e251d061d98faa8deb13f420692888c77063cbcb46278bfa5db22f8c7110dea22e4456865d2d7a189a2cfc3b31f56090475d45898286002a270c13f00150ece25d800a86a33ebc1208ebe84fb30741208be880170d44818835104fa002c1d98e490282)) (q (ReplayFast.packedGroup 6 0x537cb0a814d046259c4320863110a2069c25586d9079a222c413901a8ab3156441e46d98fbe538c7f14559809a0904124968f1a890d36750834d1a8513de0038531029213dc02680070baa156227bc0070a62052425584f7000e600c01f888b26ce013418281130db2078c19b94df2c2a053411896710c361904bd28c648db3001c2acc4ab118d154e5f683af174513de00384ab18911286284828c87ef111461a42bd86ee0efa0a7c4f102121454831808d079241ec15e814f10750e861868154809b12a402643658a521df4a9c40bb8a5202ea01bccff1a3a00dc656403389e200ca15fc6d91a35089627784f11845079627884eb183501360038531009a052206fccd707ca3e4a03ac0b51cfd013625184ab009a013e21f84471f95013625580070a62013c03a804d0a76222c3ef80df01223e9c7769727184902467cc80371d0d0136003804f00ea0c3432084ab0a56044c29880df110e4dd4284958f0aae19b40f283332e925e54ba5943f1072013415f82d901220184150404daffe13741e9849b018a5f6c02641e58956013c00380750a62037c44393750a12207c18686410a56044c1128681057e0b4c0f2941d018a01840ec905708490afe103820b0b560fdca754225a6ea5d1cac78075061a190429582252e9650fc41c849b09ba5ffa112d41d05a6082c03f822504df13c42758c50844b14ec44587df303a11843bb88c282074884067927a81bf0c343bf887b02aa4f8427b844f0e824c1a03ac30d066e110c1348803118a5072027c4ab024e001c0f884830a625fc436a853b11164d9c1128853114601d43ce88a126864adc28b844f07b2190c9519257269e037c02781030fa622bc2a9874930e20bd45fa40758a56120c2af887b00ea0afc44881e305725b4c35983bf2caa113c1b8826e857f0afc1b292b7261a4cf497985592bde4a8a1b2c681113207646c042bfa55e492494e932f260a4bac03395ee84df4924997839b263d089629d888b26ce1f7c00384ab2fe214ac2988225089e190c13782bf066e507425083a106ca11822a4cf23205e5c9c63444619e4222f481643a18a56118446f42bf8956001c45d426f8c8614ac2af80751166078c15c95db2da61acc1df42258a76224c3de888b26ce1f7c00384ab0daa5fc429882250f3a4d0c983929f249a09bc5ff80d33039089629588510abe0cec43d8075044a22cc0f186672da659fc9c8868711ae50040e883a10a920694104826b00fe60745ff4225a6e63d041a09723057e3cec7a18c0729463b3a03ac8510a561c2c1129411054e0b2403a48e18f1e207a46fc8df013e19da46fd6b70411236e7bd8c152e4e3b721d0d2fd24420e841cd930328024bda43dc49910f5236627884ed1879235e1bb82b906720efcb1485f7298123561d4976f18cd234e1208e6891975dbc7ed48c580865152443c53b110e222c46587df1189233e2229000919714ec44587df2e4e231e1208bec918b230ca7182411cc1230e1208bdc917b5c9c63348bb8a76222c3ef93671167221c4598f1f2e4e3192459c24126d639a2458c64130d122b622287a09157222c44987bd0b1506160c2829691530bb463448a78fd64d8c418858a914b3f0c618821b1de9228e7bd8c151dba5dbc7c048a19f4e3bb4612976f1f75227e2228ce28f071e0c04c802880371ce40f1801a913b0254055489ba44206cc96e48998d02415a44bc5192fa9001e25580068f7f225c3df9486912f15c42bb948690f757549a08406800f001c10e887a911f18d42ab83fe8c27184c03d487b894621ea443c2411d651b6636c8d0690f7001c18581370d7e58ac43d97cb10ce22249b18887048232b2443c3af10fb5114755487baf96219c444936319ba0ebc7434879875e39fcb888e6e90e705a49ae48678a7614dc01f84450a3233aa03ac2d900ea082a430c20b041205dc0ba804b0122507422f955a90a73ba47db86ad1f45214619d86310c7a0efc14286712ba9212e15680208c930c6c444968d112518de324863700951e0e3c18028809b1c34382804c90835984be3845f093520fe3948280852b55b40c3829526212026223843f1f991fde22384451f891f6621f84451fcd19de19b86768f7f097cb544625807e3e72171c62505c51e0e048807c8eef0c6c3bb474d888e10fc2228fbc8e834934991933307363d02250d3c726824e421b2c3650935067629580bd033a083a1c8c74d1f250d9636e8550833b1184985400786ca58dc003819d09de13b43c683912005067625580071f7204dc1b28007033a1284a22865584823aba250c36501ca128409b8007033a51141e6c2491b550676670874119c20394250809b849231fa003c3652c6e001c251981906ca58dc00384ed09d61efc1b29637000e039425082493085001e25184ab000e204c2558808800f12ac00383cd07ca0d94b1b87f711124d8c1d78eaa800f0f341f283652c6e026c3fb83e509062224445889326c623ac9b387bd214254f405980072035026e1e683e506ca58dc04d88890fed026e055809501ca026c01487c1094223aca9e864f26c614c43208267033a12a4a458654879b0d9425583cc8943078c3ec43cd826e58dc41f888b26ce0f3425087831053090465744a181ca078c25087d9a6f220a4b2d87d8879b04dc07280ab012a026c01483cd1052128241fc5bf19e5) (q (ReplayFast.packedGroup 6 0x812027c04f25c606cc913404f8392069a01bd5030f9d007e0e681bf25ad001e01b8007003e213201bc4a9000e0bfc00f829f103e12ac09e8141068e0cbc027834303ce00da14fc007003e050425485310e9a113c06897792e9651520ffc51529f5079e3d0865882ff079cb28417586521d62068d28701b203448f94063816602c4378402fa7661d54282958e803f001c00f81e3065604f401785c1217e00bc003801f0b820bfc0f18643040e01fc3cb878b095605d40a08027027a08a433c8675289e018c0ec94c72e3e415c05198610db214e414a888b0d7e363a0bac0270656078c17f945f07c2174c2af85c10c86027c04c820702ea05fc2b481ff04bf06641b5801505c907feaf388c10032097ca2c847505c905d60f1938f031e053408a8782805f001c00f832b03c60bfc3a1802f02821d643268175031218da0bac01f005e001c32681e305fe050401384ab28be0f8486681990f161e5c33c86750ce2081ca6384a90e9a4f642d0829e805f001c17f801f0e86009c0f1832b02ea04f4255814103fe18dc3cb86710cf619fc017806110ae5ed49fa93a306fe151c8a084a9187e078c298874d254a4f6414a849909ce144429c888b0fbe22949c48c2e8933128c28741ff8cd2001c0a0801f004e04f419581e309560bfca2f83e10ba61e5c33c86750ce24e7c103807f002e010caf386b303fe30fc9ac8539111612a49ec8375052a1262326c19b0c9918de0f182ff0c6d18d63a8863526151d0e01580830e83186c939436b84b6066c1b5470d8996527a00fc4a9000e5c0c00f46698f16001a00fc01f0956001c38684330f161e5c09e81410cd2128cbf8823f006e196675583e50cb11c36003801f09561e5c09e870d009e16862d081028e1b19a436cc43f088e361a2d0c20503961b642e686030b4206f40d246d9a48a033c94146698146352c3d08c7c8cb334743d08ec8803f001cb81801e8c9b1c3415345538862347a1b9c51519fd0d0e27784f118c907fe21f84450fb23f9461a866919d50296227819e803f128c00f8433000e12ac3c587970d0253840a0813d2fe202942e1416b8952113a00fc0070956007c0cf807f095204f40a087970c865fc427b804f0a76222444593630fbe19644328552803f001c1a184ab05fe14c40a0813d0952600c0cf801f0f161e5c0b581ff000e1e5c0cf807f06e6600c09e84ab29c21d3443382951116126635f87df114905ae2548031092e125424c864d054a5db40b582d90cf6081a35fc7df211630ba00fc4a90062001c0a09803027a12ac3c58797003e07fe33d84f710ce029644587df0d7d007e0a0801703b2007c2b893c4803f05041a182ff2eda076ca709453014a07fc00f97b08d7f11843a9875f11aa1dea34fc67503b1196673487a11975193628780a528a6519a31bd39f118a081a102c89b039208122afc73b0c6e19620d5c1ab034906ee326886f244e06ec971455980c2076214fc295053d151e0f182ff2a0e4e7a26fc4cb09ae10521a6d3631112233214fcbb31b0a36444368d8e850b0a148f980d324b90a1606780cd23d508160d89214834f06c490d419d8416169c10241778eb218da0bac4df0d3e0b9206fc5f72f31024617a82f3184501362fe9798800f128c0038531029205d4255819d009a175406f8091087e3e6206fc04d02ea175432180df033a0c142a3855f06760a140bb945d00c60cec2a382850baa4f8444884a902ee190c27b8283035a5b6c6bb85a905c505d60038531029206743d18007300612ac06f804d060a044c0d381e329be0e5419b9615029a05d43208fb90a2e14e44458fb7271230820d3c19d000e12ac2ac80df009a001c298834d2191037e02680070a620a7c06f94df304a12ac3ce85290572069c0f183050d7e1b6442240df853e0134003853101be17540a440df853e1d0c0f1819d009a0c140038531300612aca30879d04d2200c3208169002e49ccb3892cb2bce0c4c19b956f0f4614e4444888b26c61f7c42c87411f32037caff8b95029e334a3b0c52b0ced1d0e14f81e3009a0c14003852929be0ae435f8845034e1b664289670853f128c254819d057a12ac14f809181223ee22acd8031f3200fc444888b0fbe216436c84311f710a7e254829f009a1d84255819d057a14ec444936310f233742a386430efe14a4182887b10820b6412b85592c72069a15ec43f088e3de214fc53109565184298804d000e052414f82bc8b2f165c47a47419f4e30947c8814f1f391b6673f8e8117c2053c73e40758db201d466a46d9816e02e464f43958a52553a0bac1e3060a534c10396710d0a005c0ba83948ab30c14aea86630e86081a2a3c1e72ca913de18295a6857b0134003853101ca05242af95d52e96515433182bc869b052439c829f90a220940a483050abe0cec38087072e9659c4a2b82d902ee0a7a15ec851067614ac18295d50cbe21820d3c76b0579067625180070a62052427b84f1009a0c1400385310226069c01f888b0fbe607403f834d03c60cdcb0a85d529be4e1440187ab0c6211a4287802d02ea06721e6c54704090d3627b84f1034e00fc120888b0fbe607403f94e3009a0d3474f86432ca609246a5434d89ee13c40d3803f11161f7cc0e807f29c6013418282410492551c1a686432ca61f3c6a641a7822613dc0268305000e15640f183370baa) (ReplayFast.packedGroup 6 0x29c3a480570dc10386192873503be0bdc2788109224a543492c80a71112222c44986530dd2188408287df00ae151c070811c92170c244864065848201944858e689223560c731490d8d9a4faa485c24100ca243448585611d5604dc5f684f1007e222c3ef886929c6607474f807f0a124dd432586a30d9a3acc229847106b610541e3959d101a3b22485cdd91d56560c485490d84820194486490f97de376cac18eac921b3b1c755858311161f7c9b3877309b2186c351890d067a09248478424921b3764ac4890b826e2fb2484c4ef09e230021fbc43f07ed241e71d954d1891241671e9589189523f68168c67232e39621a5ce572b123192032c06506960904aa388fd09e21e3c470827d1cc239b41db94e292071ba48684065869609040328901848e3722032c13700ca091c5e24065826e0cf425581d30c020a44472878f10fe430430d851309e2091c03289011b9501967198e47097a111403281fb1c4922f65ed91a91791210663495891cb50d2e12088411cd6091c6e4834b1cda070cb6c8891009a092469d434b9b9223f41248d3b0bfa0c6c2b0851309de21b473089011cba0ccc2a0834b0a720fec445864f110a0ddc0b688bc86970c6c219834a920346a437488ef29ea1f7c06b981c91fb04dc5ee4841908223fc09b856111f200de18288fd006e23ec5f84037849200da47fc30502260ccc12994b92d4e5aa4086403789de00dcac688ff17be2f8c374844729e923fe18288fa806f0c1469e8bab235200dc47748fd860a2fbc76584f1063609246a68169242e52643748e7a908321040e185f52ac23482420c8fd0956002cc1a84ef0636091c4208dcb29721b7490b4841863613bc42048fd848e376a47dc0371116449247cd69f038523de0e185f52ac25f72476c4ab03a523a601f8de691cb1e3c284880091bf00fc7ad48d78f16199c87647d18e121c0c06587d091ab1e14333868a919b075c11648c78b461a123e8c41127de0db43e848c58b8a4c32364c6470d920ffa150c2d305b20a82461c3eb269613ea0eec1dd11dd22f602581672f6d1c5e28286b70cd10826104820b0b560b4c38b48bb81fa1ba431548b380a6175c11748af84b2117202fc77f093e432405685cf00bd2296193936311d6428405795652d2e4a122aec2e90ab90a6e07e829b2af1226e44d804a8eb70dbc1fa43d38822104c1b783d30051198e19e88a31e31191632284a085d70c3c286953505d5077640c880f03ba1d6a029c49f20be553c26580528b830f2427942dd8efe0b742e0437f893e1dfc33194770e120dfa0c9c2d90325228ebd98dbc8eb70c343ad4153ae763c720a8c15102a60412411c35d24d1146eb7f952e89e7146caa9443590460ada1f5c4f3079210d41f546f78cce417c37b962891431e14a9c489b8662063408697868ed31da4abc4805816e193c402489982be49923f3c7e70715133e37484ce910f0bfcb2044fb89f66072440d6732d0920b618686470af51f9e1ac85d1278e08ba3dfc1110616006a3b9c4ef2f49198e3bf849f0b7a11362b2844c86ff1c0c0e080d506fd1136331844c87030e041c187e68df310fc7ef45478e6a0c9492c882d0dbe1b9437c44d383d200a213ec49f083e1514bb9827d09961dca0bfce0927aa3052008c60f0a8a1ac42489547083e134c265830d0c821cdc2a396c70d1a5b14bc4817f0b8e0b4c00887be8ed31fc447a87688993127c3bf84c90c724eca3adc2072e521d6a0dbc043036d1dce35887730cc6012a1d9c7850cce0eccb4e934690f7132c15c480d8efe151424f90c9015a173c061476d83d21daa1d1c30503c61db41d146f9901a1be243cc78f10fd21bebc18d6090cf2fcc5ee97831759215e03f885690c30634bcb46518ca208b242bc20b05b20a92428cdd527aa2fa2420c6e9242d20f6c038f30907746a45c948399d0e3ee42318f98904f46a466548038a26145480947f9848e37e23c9c79310011f9621f8fe481e703cc29d47d3889e1a2a2d4c64f0d0a16a434447cf8ce20a323bec16f03b516a62fd844e8b4b16942d498728ef7111444047778cca52d23b5c3312885079e01681e68ebf3c7ca978dee858f0b1c9c443958efe0e522d0c5a118491d4e29487f48ea30424ab882f70fc91d0661f97a730051c763c593e088eb13b423a44378a2a13b43fc439d8a260e720ffc43703fd09f63be827c89830cc426046af800e1aba1c6c799071919ae16c866a81230ba404846f1861a200a248d5470921102e3be840a8ac3001c2b043898efe0e22290c1e321990f9e38e83e684070cc4101437986620de21dac52107690cb6176832c873b13ac1ce442186321082213c337084d0d9e2d183668d7f13c429a4669861a19043ad4659862e0c6c18c8cb08ba713bc2e945c18efe127c2e045d385de00822e0c3090b7a030c26687550c7203541df964686970bbc1a545bd8612030c3ab45a1a7aa38622afc36106be1f9a2a3c78f0b79144673d85931cd5131628a8ca48933145428c8cd488eb2204a978623098a4a9a1f0c1951a7d0f565ef805917b90e9e11d8e1486ff0c24365875486d708ec706432f862a0c5c73d41ed87aa07b2175c181008602aa14fd1ff0091097e175809128f501461d3805083cf078c12f41bf80561d04c32417f8d1a1a242f5973302fe19b20d9c88b006f4d9c01b41a79132)))) (q (q (ReplayFast.packedGroup 6 0x15840a08313096e06a447d82c5171d06a66578ecb1cf622ec75a4093812605040d484ef0486024c0a081a9056205042778bf107ca2f920d4cc81098a2e3cac084470351024e049824d09e207bc6ed8ecb2ae21f749b180851d5907be12681410a3207bcbd387930956180430d84bd08820c9c27885191d1a0aac35f888b0fbe562442880fd1b9509360a08bef0db612ac3008bf1006e2fa45ef83271175090e6ee83e51ba1024e6578c8119621b6c0f797a70f26145c5c7861b194e328c04981fb035312f4650412b88a603a435283810e625f14375856281f700940238787095d00de5f797a717cd00960238065049a06a409580fb07d2090c182873f004a00dc129972d00662f9a01bc0370ac1009618280252a2a1a8c20484d8804b13bc2b0962b004a51147394025acea03f40128ea28487158412183dd04a62054445936709b21a8c9f193e504922eaa1f4c12b00ca011c12681a901f632c428b82ef0366029c6368b8f0c3642dc2fc40fb993e55bc4108e8b064e042c513830509de1ccc2b0800707ba114cc2792172a1a55ccade888b2936094c36f86e50c1603ec07c80b110d20fa45f0962b27ca39f435182b78abe11c2095c065008e09340d482b7025613bc25b85930112090e2b0831909de0f74ab9888b01fa4d9c26c82490d46411c69e412b856e13bc2b0824302550ade64f82ef096e12ac6538ca907ba222c44993670f7a13643b986a30c36423c2c98c9d2fa25c8a0d9c305036504ae64f851900ea04ac73f424381fa14d20d4c047096e011c12680650f62090c311831905de146408584ef0e66249c25581d307ba114caba85d3306e029c2a8950d0c92526cbee86e50c0a108c0d4865d0a220ada311ce8b10420c9c39f97c31b9a289c28c810b09de1ccc2558e8307ba114c05392172a1a56f4444882b0c46188430f86df0dca01cc21187f28cb313bc1f285190ef60c9c085873308a6029c90b95bd2936188430f86df0dca02c43f9424380ca011c12687b1193e320465886590a2e0bbc032896709de011c2558ca9014e15442e986210c3e1b7c37286e9048610d638884348f635f643d884ef0956074c18c957301fa164c47c47b18f62208625b8e808f6312ac74183dd11124d8cabc85358b2639ba288c8b7104111066ee8eb71d463a5c04981fb888207ea162cbf12cea2f7a126c0650a6209341628149008e1b1c823846b1d1209246a642c580ca4fdc12685610a260c14023806508d658ac5258caf1d123ad43578ea102160c6422984450a6a0aac444888b01fa03e407d936311d621a473d8511025e545476580b10d461cd4944950d08e220ac2dd86df0c16157a126c047096e0194298814900ca011cbec96cb1d121abca228eac808f09340238065195a0bf40a08bed056237642b0851909de14dc444888b26c647b4abc82531cf10ac628c9586849b011c0328cad1d0e0bbc18c8519021613bc39985370ba6222c42e87df26ce13643b986a3049a2fb440a87b11bb1093618393e52a2a093473c82c5056207d46a590471bb120561828519036713bc0d98536808f01940238cad1d8e05042ef89290f2e146417e85371112222c9b187df122e529c2b095791cf10226a228ea4808f01944958cad1d8e3a1c75d804709da13ac74f890b1d65011e52283190a32042c29b95752ae6222c02a80f901fa21644348e7906fe011c7648eb30e6a485ca8684530dca1b7ca4d80730c16108c32e88b9102a1bb4388855f08e21114044858f07d921464288e9a92573a1c00382471bb124a627884eb17cd249e1238dd291f3091c6e543e38a522282095c3e302551abe27784eb1d69165e184940e86d710fc73f406586d601942cb813d1cbd165e09e813717c23a1c47c8e8b0a2e249c6e688ff0d5e39bc2cb91a891f33a1c09b8be111f23734493d5831cfd248e18481548f2714243c9491797da56246ec475f8ebe3bf21b5c13d06d60194774836b1246245c03296d903862244026823f1aa5245e1b58065027a245a492c6e91dad248e1b58065027a08ec6f04921ab063c2248ec447087e3bba48bcee108623bb247bc00928fa57521b5c13d06d5149644583dc86d701941b5891703a623dc47c8137123a149248fc23f176124762898f99184210fc05c86bf11124edc43884b51efe20361be841705c2193c263891c8a4b04dc47c891703a6079440685131f3230847db843f0a4a14d47c6888b0c861f7c845807f2ca608fc6c0491d8f12575247bc13d00ca0dac47b83a690ff1dfc43f491badce0df41ad83aa87eb0db41fa4917858204f400383a6922b4e941ee48f382e25fca42ad08b212a01fc42a46539886561c71a43b589e2042422983b503450dae0328653027a0daa1dac3b509190dae1b58fb88caf0df417084c72f890dae32b832506d6001c47986dd297220f2479c4f1242d194e09e80650cae194cc1d95471f760c142788f9d036600fa329c06511e6195a0efc32509e2485ca8686df0dca194c0ef48f391e6074c1b588ff09e210c479486e924b123ce003836b88620daa32bc13d0cae04dc6104657826e30944898007183a23fc60291a911e61ee43748c190cae10fc05c81a3082e306c25a8c14922708ec5e5490d860a0fa2370c4470a69151e222958083bf145c278853711161f7cac390770a2e13c429b888b26ce543439a810905f6) (q (ReplayFast.packedGroup 6 0x144b3b84a3029a1b6c2d084b50c3200340be801d084d186638981d30a621e742f6d3db0bd3013c42185cd045e072c0e692268b43028c22885388aa7014409e85310f3a4e342d081d30a620a3c22484be851f0a3c9a288c10aa516860289489027a14c43ce8337283a11a6b0e84a90846030ea4581ba80a30c24028825328d2066c06141c98a26600c29c8889111623ac3ef85e9235216847f794e318a905ae7c891a91e4d01460e4813d02d601420b2c513300614e4444888b11d61f7c2f491a90bda36ca028c1c902ca1b0429888790f1e20048608595097a18b49f3863904ae113c02593230bd64b0499f92ed00a249320e4c8e502c9069e1e78d2882cb04f40b281a703a61c4c2898619101205940d3871303920cdcb7886cd050e11f48d886390d960b6423441c982ca069c29d888b0fbe04f40e981c911f91866184859727d6191431f828d0d7205342248681080a1f9c41a84a0834f0c2439b83370a5650740728677017e0a1cb5997ad0d720b6413f96af032208a425481670ffe035424d84dd0c31059609e81a702d6059240ac5131013111421f83f72b0e389a0b5c16b0f45200e0e98513300614dc444888b08a223ac3ef84450bda30f48d495891bf105960d38165027a074c29d84510ca7222c3ef888911d617b48d482491e6117b612485a18b423e420e4c88911d607222f4cf491812538c795437991fa07268d48378834f04f40b281d30a260c2419b853127d61914485863f0d461ae40a684050942069c21981c90ca61fcc1ad84bf0bda17a2329c43f0ca51fce27583dd08a64a2a2f4c70d078a104409a85d92c3e17a20e4c51308a2008c8928bb8834f18fc18493eb0d7219140a68405094214c409e890b0b2e059425f84230892069a0b5c445087e091c71341658952144409e816509521c9c07287610152128cc07804902f205ac10281c92442073498141c98396072492247c98f921fca102c6030b9a08123f9d2f7251e4884124930508de019c7bd47c9839649ac06992448e4f1b64211416b8a6205aa2e5c245049238520b2c30927d60cdc29585090c7e191435c814d080a012c0b286870b9217342e5822d09360b6426e92d90825069e34385cd034d114644587df06f70f3c69a416586124fac35c8597027a10cc34081652d5e415c21141658b2e1a04224843306124fac35c8645029a101402586a30c7e14240728761066e507405784a30a561cdc09e81130a76222444593b70fbe0594460849b06f601fc022842301b714ec44687c901b60914124983f1c11108e69a853b11161f7c1e7d589048e2ec21bdc4510a76222c43487df2d6a0d6c1bd82450492383c0f2847086f72efc278957108e234ba0b2d0570bb60dec0b283c7020234b4ac48bb6851f1c4c9a292ed260e0a3c1bc434f86121cdc16d84e7069e53fa1bccc0f1c06560c7ab4173829a094c1bc81730196075ca734073821614dc444936311160c9ca86921721425c3402b86050b761b7c24487272936108c03983ce8f63199c281852928061c0438380cb2bb60efc367836d27711ebe1f28dfa8f5b2e9cab88c988f0f1454646473198aa59d4604411b89e2561408d47198a261eba322c5650ace191235fc1cb039248b492791fb0f5a49421a4d3cf069231c222dc50306de1afc240845b01951baeb90888a8db7145c40146cbacee083a35fc36f2e125b9a35ac18f03b117ce0c885f303b1085e35a827b042d092e45a824a845f4d2499c848b2565007e00f9018845708bc11585c703ad188e12e804a842f4f4c0fc40698eee0c1c2e9822b0462198403486cf042d134e26995e68bf3222c2a384c48ba70b6447981d68b870bf433a940d045e0b640f585cd301a012a146c3090c7e4fac28486cb0d72053420286870bde0a322c9c6670cca19c4250879c835b06eca6881ac8ac74d142a9d2b109164cca2a3c88b0fbe222447584f12ae2422c70291a91cb514d616c8257044208b2061c337022622d406182808a23111c21f88091c3621d461444c5a6ce1f7c1a5986317ad12be11494cf2c3911ce483890484ff02fc05e83370226076c13f81d8888306449b4427f844605bc13f424d85fa4e7203ec1e900f9090e2b485650e3106a681796751ec102862b080a10352011c032800b05fa0504c368197832e5a64c2d82432d1622b43f58e2b2dfa30e2121cc91173e151c67740a183520284032804710be1104003820d0282090c12685170a8e21b464b4441828212ac16e800717460fa444587df27aa32521f4c4ed088a170a121c23b1719028602380a1035208341f48141074e090a1f4c4a309560504c3683a72fe21e8421f8c48874f14641a683ae814306a4023806501410ac6a73804a81430284158429381961042050c007014208ec14942b1841a3474155c43119fd0a4e6468431193108f611e8da8849b347c64c8293174d090e61a8003188106a60e984ab008e09040d441ef9f26000c7d341a9808e15841d3417f8aa6340207dc4ef09d63422049c17f1eed011e0498065004a326c02381a91cbe03ec180860f1cda59d472e41a980ca009464d8047012600cc5ee86931cd613bc0d440fb812600942558e64808f00946e4804717ba00944884047804a03ec02341a9a88a398a07dc0251201024e0128e68808f050472f4025808e019401282fd01f6024caa3860f08e6) (ReplayFast.packedGroup 6 0x1fec00c840700a204f429880c30e16074c28980bf11ee5fc425f8537078a222444584490fbe216409a816584925fba09acd8108e6091c6978d2b029e2ea200ec01900a2030c2968337003a04d40b282870d2a1c549b8844082cb030c20380bf017a083c14586cb295e5f1c38a82cb2cfd04d625181e9050e4ed41f39560803b006409a801d2da504d600c80c30a5a0cdc09a817326e244dc154816482e704f409a81d30a26006420384af00a2415c051853702df222c3ef804e82cb5924b6941358032101c25780c3066e07a4380870702f2088446641338e9a14ea061c52d057101e6129834480a3574400c404f9a6a56245df4019826e014400c82532d76013c25b97f128d257a49d786db066e1504a5c86dd027a12f438f85af0e4a1c8c29b95150ff6222444582e705c623ac3ef936700f2169c342868d0c9e10cc3738e252b0230ca03cd7f10a6205cc0a6844f01261a0c2a8861b09c62102027c051027a14c43ce801904a651a40cd94b92d76013c14180790e1e15a40be9709018616641e185310f3a5df2061c01900a204f4298879d009e094cb5d828328d2066ca5c87fb00f21c3c2b4817d2e12003ca8a82cf0186116c25a844f2bae1a32061d3af0a621c3c2bb8569022612fc1e284490a1e0f5c2da81330a621e74142407da44e073498440798506094ca34819b2d7652e419b8531283a12a40f48705045205e4301862f0095013e129946903365aeca5c8695294219f425484a30452522c46393b4803301e403e804f050e07a409e81d300a2006461f8531097a12dc227980f2a6259243a680c326864c8c94f846f0391030e36d853711164d9c25e803100a204f429882b52f2e1f9c09a8295045209fc34382e70c361d2c0d6407d827a013c14381e900a20cdc0b740798032014409e807909561b6c36386a3187e14c425e87290e5614dc227980f111606bc0e2407980a204f4298879d009e0064054807903a61c4c03e85ef0bfe113c1c5874d0ac501f6028813d0a621e7402780190152076c016827b04fe0a1203cc4a3095207a4c0797f6809f01e400c804f09561b6c09e81d3096e014461f8531097a14dc227980f2c9222240d388eb0e9a0594061807d0e5a4d0c280932281870cdc9ed88c10716174405f823480fb02a40b28295042e12b203cc019009e12ac36d813d03a612dc02886c5187e14c425e87290e5614dc2278371035e222c0d387df0492024a027c04f00a204f4298879d00320a0c03e844f018601e40bc81e880fb30fc25484b503a61b6c401807d0a6d030e298844f0e4e1444983924d040a073c99f407d8ca61682027c051027a14c43ce8019066e013c03c941d09465224061846880f3074c3898815051d013e2988433089e14ec21184a90ca6074a00cc07900320a1c02784ab0db6014409e84bd096e5fc4a9885370cb6088c44488eb03a60cdc31d85fd27b617cc171872f0dba52c410780292b3601f4327807f0dce151c6194223aa621c8c2f98223045604d4107946f04ba0a4a09ac337026a0b5426a9780845719fc33c842729ce188a111c2d9059620fa00cc2d700f20a0c3fd953b04460064c2684df0ced088e0278079095612f416b828302fa15941c5824329a258d4a9d87fb0db6014425b97f10a6e2224475813d03a6069c19b9649044608ac386961f02690b5e02784b700f212ac028813d066e0034b24970905061fec0bc81d30db65fc429b81a7111223ac25e93db04560b5c2cc85e885af1cbc44181ba845714c439182b5044614443e442238866579c05780db042e019c2d681cb24a248e42459202842f071c8d482491f05071e6fb808b180d07169b381ad112a136460a41ad9c46091c7c041a791161f7c44488eb079e34e48d48d2480f3013c03c8051097a00c40d386c70d8a0cdc08985f3042d069e39581da82973d848d4902e80f304f4028804f0d8e5fc425581d30db601e4362817d0d461ca4395871f0a6e052c0d688c1045e071498792a909164c020a5c88b26ce1f7c1e78d2709b234da03cc04f0d8a1b1c16b800d09561b6c09e81d300a25fc43518337022612f4394872b0e3e14dc9ed822f02960b8c0d3804904f64f4c10b82e5050a01e411185da834f222c3ef807f0a8e069c1248c1482970d6c3fd87f30296071491381c72589052e44587df079e34ba027c04f00a204f419b814b050e07a40b7c71308a259dc23e82830d9605c4115816f0d6a00a2115c1d1045507a6072876082df07a416a414b86f2140cb3b8051009e05bc09e81d30d4611fc3ff853b093617e403f97f70d9619dc03e84d700521054207818f0295126e44587df09de0d2a1bcc051009e05bc36d813d06f105be19b852b283a03942518761271a52240b784a9287e126c22f86d12db6076a228c6db06f3074cbf88644809f013c1bc813d0b950de621f8da6809f154c028813d0a621e7402784a303a61b6c2d084a30e2612d428196772d36120426a8677001a17b2027c051027a5fc402781d30db60de429c404f80a2154c09e83370a56507405f85310f3a12a429d828311161fec3ef936708a2013c46088430b9a175c171849b185e21547ed45538aa618643ffc4b50a2118662a98051027a14c43ce97f1291218640e986db0c8b14dc1bcc889111623ac3ef83788c330cdca0e80c3ac3a12a406186d88aa7154c35d86cf027a))) (q (ReplayFast.packedGroup 6 0x5041258103050e05ba115c1af0552138408182870a32003429b888926c655e413f831904f608ac70142a98956040c14381af060e003413f827b0a520ae4aba97c7015e0b64422427b850e146472c85372d9a395c17786491c05040e0d796cb001a040c270827b06320aa418c95752ae602bc07e973f1c05040e0d796cb04fe0c6408182a989d60a36a248e3482070e540d796cb04fe00540069575015e1ddc15482b1020618fc14684a10cf21012158c7af1c0d040e0d796cb1c5e06bcb65839504fe55d405785190a6e040c44442a98a1a557431685bc820714c42548445089e0aa48c881028553511471f424b860e0444129833104965452149c141301101de286970501561654c1e8077095614bc16d428f8a3214dcab9888901fa4d8c147420384a65f1c101428f892637ea145c1af028201f2143c4ef09d6391213fc1af04f7050470a4279b092386200ac3090e6e545435c82532dc25264a9183310c9a005212ec5190a6e15444448c5d09ca304a0d7c20d035d0956333877f116661aa126c3090f1e1b043ab84cd0eaa1cbcb2384a68487192499d8e04846b199c3c28688845f0ce433387852a5a5a8c37b41a18f0a211482f82d9059607acb7081a08457094cade80af29b2211416597c6837317d42f59649029a0ac20d7c0190a6206e40d742299c320f947064223848e308a0e6c2471831071e5d1958319fd06bebf8800d035e0cac0e385190a6e222444587df039a561c10b88fd06965b3417c87cb181d07365eb97f1038e146429b888b035e0bf472b91ed04a6073210bc78b049906be0e38519042e091c0d741c780320dcc0e38c94842f38540198bd6841b0c2400c964127ed081627784f117b107361a181cc83f3222c0f4c03f191907860769583063e30220e7d583200d0736701831f01da38ea0e4d4491895071eac38ba2838b006464a41bb80c607820d7ce152b0e30820d6c019034f050466e40c1849203020bec249048e2ea20b9c247192905be6fa87b51c1905966938bb12b0635e2018c0311ac904e67958f3509d620f486a41359e520f9479a411789263d62076c43f016e225a03ecf992e223cc2028c0fd084100c61228df4803b045c3b6400d826a0064298816502e600c49ce81410f2e003425184b502de616c00587130fce11f400e82d92c9253fc35197b50b86014403e85110a7501f6288888d109e03b4c15807c81db60fc2d681cb24a20e3c901407d8bf222249b1888b098a071c04595791911014605180510db214dcc3884c511150076298801902ca4e743cb832b00fa0074b6d86752dd2180a00ec531003205949ce8141065610bc82b81a72c520074118407d814614dc444936311d604e48d493cf18e10036298801902ca00c49ce8797065605cc09a807d09520034b6d86750c0603b4a449648801b14c400c8165065605049ce879702fa415c0d682d92c9253fca44800d108506b600c80ed034f199433c8229108661340cf417dafe20064c3080510db214dc444888b26c604e40be82d92c9247b435184c482fb0064076864f069104e663f8d752e2236aa076d62904621594a4497b50b6101f60188531003205949ce879702825fc40b9813530b6191400540318a6200640a4803101560da412a825705b20b44314850d104a05940b9813500fa12a409c80ed2aba18e406a910d029a4f5c11685cd003e0b8c6c640eda17e199433087ce80fb1434232807d0b2e5c64b83407d8a6214bc85f834f2b42164c8e640318a6200640a4816502e604d401896e50cd6128c25a816f05a2095c03e96db0c060534b74407d8e2614c43ce80ed1b1a007c03e82790d7d03b63f382e2806314c400c816502e604d401896db02fa003407684a90c0615c4a4486650b9a5984b2482d1045903b6298879d00161c4c25f80ed077617a20bed4ff02fa31ca018c531003205940a4813502e6069c25481ad0f3a20940188d8d20ae007c03e81af03761994421800d2a861afa0ddc68b0d0a113cabb953a835f5f1c12b96ae835b466cb4d403180620b8c0d78497092a113c28595770ad604920d3c5310f3a002c38980ed20ae01f446081cb045d05ce198825329b2548ca34819b2a2a5264b708695005a005600a81f882cb0c1c464413582ca04d20b7c47f2d35059619c801906120b741bf877f10fe248c38c905f00a6583c2eb85c90376610c29b816f015614d41b44135803214c409a820d029104d63338339060e04d40b283692dc25b9409293b510f5059616c833f217e609ca4441358cce0ce4a8a82832c922114b14801daf6a535200cc01d2242006203cc6d922c601466d48bc12b0634da024c2471c41007609b8019080e14b439c813d02260144061801d0e16094cb5d946900f208a417380ad026a0a0c0b286cf08fe11e436581c107a202a402441658d4614c40e985132fe212fc3e283e70a6e1a1c44584490fbe4d9c0b287490af22f0209ac051027a0064203801d04a651a411480ad01861c2c0e985132d761c240b996db0cf6070430195db096a30fc29b888b0fbe059438581d30a2630fc29b888b10b21f7c09a888882e7006400e807904f6094cb5d87fb00a204f4298840728d208a417380bf01861c2c47b870902e612d4365845b187e113c09986871116186c3ef93670e9605e43a6829482f3024c61894e31f8505ce00e82532d76) (q (ReplayFast.packedGroup 6 0x40e1db972681f7000412384ab1bdd03de275800101561f7c419888b01ee016446f40f7800224846f940e180020f74444888b11d61f7cb9380ab2352091c6ef40abae4e465c6f94069815601a409e891317c102ae034833d302901a609e806903a602ac07080f70dfe308207bcbcb2aa209140b240e1827a01a40e980ab09d6091c5ed8bcf087e53d40be86dd2aa102ae000813d015603842558c2081c313ac1238bc9179e161402c4097887e3132034c13d066e049c000853107ba222444588eb26ce025c055936b00d24e6c5e58c19184610fc0d186dd1842554415281650592057c070878f02f503860d284bd06ae113a034c13d07ba22244758097048e01a2055c02517e9025e45e8247003901a65eb805590c205f2012c247178d007661291a9180900368d4935b00b1001621f8bf8800309840008065000a003400e84e9004a179c25b80fa804b007427784e9001a0014130800100ca009402a817e803b00740068068803b0bf4002978d003900ee5ce958319f100760a0826100020284289853711164d9c3ef888911d6007404b800d00ca00943d6925923521b7405580e100762e4c351985e8157561c5d2401d801a098400280010142144c0328025028214dc44587df0f5a007492c4097801a098400080652fb20034130800100ca001417e80972f1a326204bc00d04c2001400080a100ca00940a08b8d03be496464b801d8dba0932006c2610002009400680ab003a13bc0a0809681eb3eecb3a8f3281570034002801d096e5fc2006c00504c200040508483004a00340a097050c0208ec1208278801b001400684e900ab1e3c400400d80aa00141308001004a0c8c0508483015621e4148824d11ca180436e800d0e6218ac12e80fd18090036241912504720032072c1551e5502ae1308001004a0c8c00280a12ae603f4148824d0c021b7492c8e0680ab00143c98741003900664568e28800b09840008065000a0154002826100020284032801917460276289958680ab0504bec401984c20064002c055000a09840008025003a13bc04bc23b0482385a03bc7e92d0101561308141000a0004012801d09e213bc19181c8800b09840008025047600141308001004a090470a40058bbe001402a806984c2000403297d8800b0984000806500aa0014034405584c20004012823b003a13ac1308001004a0c8c146401d84c20004be78024803300040328c94800b098400080a10a2601940029587192900161308001074e0092000c001096e007412380050032015466e8005003201a60a08ba280ab027402a800b0a26561c00e40558232083200ec00503890036444888b11d61f7c9ea816b1f11001600084b700ee0154002800d09de091c72b400d8a3214da002c0550632001404e84e10002003400e830700ee1464444888b26c64d9cabc812f015e1ddc04b88450e2611f403482d127ca1a8c26c82471c090156002814100ee146402a853709de3eda02ac005013a1384006801d028222249b195791e61001600c853101ea0064298814900ee0274005800d042e001427784f118d25b34b3a8c10800b085c19582fd00ee027400580ab000a003428c80010a7210cc02a87dd11ba0d2cc3182f90d461d2c14182812c92186c0b88257029a1a1c0e8822c80ab4d8c02a96cd2af23dca055c005001a01dc444888b26c61f7c9b3809d001655e4b668f31001a01dc000821700aa02ac006807700020bf410b80551082618c35195152b12304a055c4ef10810276251800080ab0cac17e88eb26c64f3c1338191012d001603b8519040a14dc006807711124d8c002800b2d9a55e4701400591161f7c03b8205001a098400096cd1cae00143d882170139001644587df11124d8c28c846705620c7c096812f17ae283c02a80f700090076183801d005a526204ece17179641dc70540978ba61aecb244077800208340ac8001041a609c366800d27a246c4b2482d104ae242cc0b82d4802b333468f91a91a210006000824700020cf400c8015035e02ac1258c8f190a12ac27083dd111223ac63591a90c7604e464c40018032005429881af015601dc07d824b060e05046438cd71982337c17c8001012e336428983dd0ef622244458cd311d64d9cabb91a930c61d2ca7f8ce10d46186c12b878520be0a0c0dc84bd29da1fec1718cd0812f12ac0554001860e18ec2fe81390efa55bc3bd8cd30a16049404b809d000203943518cd9122a00ea00ec30704a6089c00e95232daa00a2055c0ab002a00640b940ab802a06b40d740318f0a553a00ac1af020602acb658015048e0a4a00ac015048e040a00ac1a1035e02ac0a0824b002a13840aa8030834306bc055814104965b2c00a84e10206006431d8139048e05547998f2b150a3cd417c865882ab0c7cbf44139860e1e140d0966d2a9d02ae0d78103028202ac12384eb1f4502ae0818247035e00340a0801509c2146418380190a6e22249b195790272080c0aa80aa840706bc006830704060a2a055c0ab04aa5c64a274139ad9a04e200ac103048e12ac00a41359f361dec7c2407d9f761dec7c84015801a0054b6681af0526050428c853711124d8c03e4015835e050400a8395026a13ac7d3832728923e4a09ac395028204d418f8141045751247cc4103835e040c14382a909c208ac125827b06320a3a13dc1af0456) (ReplayFast.packedGroup 6 0x6862498e3a832314640c0824100b209247218dd91a6a380c27586e12cbe38820c0c0011bdd059e004824702e605e40008167050e51140c881810fd5064628c8287054506069b3817d830238f20bccc8f09d607a20b9c247017e0024000888911164d8c9b3817309260ebc0be81790303379c9b58e3482fb4d8c249824702ce38ea0bcc889000251e472d82431bb505ce44593670002320c6478c9526d61a3c64b417188ae0f720b3c68f017d008618d802082cb0abc13941559f763e9cbb78eec82730c9c1918e8a824b011cb938e80820730449b58c0881b71464062c445024902fe00493f68147093cb6f9578812712dc70a407b896e3372009ceab00263ab203cc00117fd017e33388d50f0a08d42cd855a80a30ab40284055a6d62f62027c6dd03060a5a01ed52d17cd008e5ca972719ad002609e81370226008c02a87390a5a00f420384b5009e5d2c02f874d0011017e23d847706ea139c2b3807a801300f401184b5096e015419d8531089e017c0278c3f0946161c289853311161f7c203807900020c4404981130e725e540b887030012028a049c0931d2a08e471040a3ae960a54216867b0cea5f742fb8167030207b4aab80c480f330fc289853311124edc298844f015e14b439c81132192575432786752682184c03c93f3052901e67e581ff1f81013e09b8023096a00f43a6803d00be30fc000831100aa101c05e8023096a12dc29691370a62030c25185870a26113c39c81130a66222c3ef807925e211ec23b84e707ae542430b958b053a06ac0274079807a017c61f80550046128c2c385130a66222c9b387df0152101c29884b70186002425a91370cce113c00080790d0e028c457958b053e083a051cc3f0a2614cc44987bd11164d9c3ef80a32fde016460794e30ff1028e000875e80f330fc000825f0c3619ec3a5829502f1017e02a8407007a14b439c80230226141424f877f00be02b486486390b9e184c2da403d827a008c09b84a3004600f4223843f096a12dc7e5403d80f20004081831100aa0cec29687390046044c20384b5096e5e54ba5946f007a05cc0b887090e06032c1fa80012dce0ff496881db2fb900f628190c92baa19e4338867507a60d4c2ac926d007a34d203cc00102060c4402a802306761ce40898407096e030c333807906de083c0aa845c80f3015400080230b0e144c08184b7018612d4296833b0cce0c4412f8739022602fc0b285030e720004a84960f28da120426e85b52c224dc42eb861b03b2415c0518078817f01540008023020612dc0618407017e14ec44587df096a14b419d88f7226e199c18887390226059434080af0002583ca36813900fe587c06d81db06f505ce19d87390226101c25b97952e9605c4a3787d082e35424bd5960082cb0d140aac2d90ca104e633f875b2dcd040e02a80230c7e017a02ac13d00460154070c4a303a5015609b8054815700347a7405581c201540558445087e389a055c05501c202acac18445048e04f47c240ab81c20fdc02ac055020603842898001027202ac6f7861d1c5d04e627880011c6637cc092c6110a7101560818bdb027a00045e38bcb001a2f5c5e480553029040e2899581027a02ac08140e1804603840928447087e12d470d4125827a049427885130a72222447580e1015639648d48e151c0653d412086dd04923764aa88d34824f034c1d5412581c2008c25b8bd681c304f428980e12b0e10fc0e640e181c2144cac08103848e308207dcc2101ef003460740e18a26560407084ef048e14e444488eb003a6054430824517610386011986f0a26560411140ab896e008e09b802280d3374c74c877b1d69009622286f88047009401180ab004a008c0349583027a3e4a034c02501c2008e011802500d209046e9406980d2560c11c8ea480d308e45f34023804a008c03480ab827a383a034c025004604f40938c1a804700940118001015601a427882471bd238d401f88930f7a01641248dfd01ee34ba034c02500d102ae01285870156314404e8e42815744840114025804a02ac07d813d09563e64ac18e1481f702ac01284eb095603ecb9387df111600fc1238e3a81f700041238dee815704f4c0a813d000202ac5fa802309d6306407d803e81ef1c2caa840ab804a008c12382c117ad009601280ab0b0e144c1ee888b0fbe5c9c07b40ab827a60540128023027a000405581d307ba03ee445936726d6574461140ab827a2fd2012c02300020cf40e9851307ba222c3ef80252e4e561c6f7912100c9009619e9815067a074c1ee888b26ce008c012936b048e57445ec402580020092011c023015604f407d8103024a04e2081c1031f4d03ee09e80ab004603ec09c84f10002091c6f48e35087e00fca7a88930dba09243de8d2f00b255446fe41399c1e049eac18f92824b091c6e984311c69040e72382391d6d03ee7239583201502ae01180ab01c304f460d40ab804601a61238bd0804701a407080ab0a2e03ecb9387df1116008a07dc001027a3784ac18ee081ef04f400095871bc102ae00080ab0fbe222c275813d0c49038603484eb01c20194b9387df111645fc03297270fbe222c275803f0ca9038603484eb01c203dc08184eb0002091c6f3843f29ea1b7412495511a4503de275800101561f7c445803f048e38fa070c33d09d603840e980f701f6))))) (q (q (q (ReplayFast.packedGroup 6 0x2466e4135816e16ca049c0e126c6337428c877b1f6e13b409a407d8032024cc0c801f000201c40b2807d10a6023c22284750a763e94445963106ba12a47c0407d80e2000400480bf0032024cc0c801f093214dc445885919ba023c456815f00f9059603880190126606400f800901e214dc44593672a5e3edc00c809330320024078853711124d8c0e98071003e02fc286830f0269057e187877f2aba4d4430d958f27fa014c73f413599ba55e44568f311d0e132403ec8131f7101c604980191f1a007e00c80930012000400f8e0b190e37842768519088a14e4445936700e2385c9b584b71c1d01c600c8009003e321c0498e0b09da22b46e6840b0451007e00c809300e2007c3d1808f08e9007e00f807109da0064049800919be1464222853911124d8c1228d8300fa3cccb888f9a80fb146427684450a7222244568e892a5a229403e40f18a26146466c401f91da01c42768019017e002428981592706186c078843b003e111445685391d0222242058fa72676039200fc0bf2d8603742f593830c361e3c289800105d600641ee81fb11124d8cabc84ed097a1c7c79282a7003e22b40cd83e081e313b466b808f07ba222c42c83ef19a901c600c80930012334c28c80712fc203c4793815f07c604d20afc019012601c47c780011dbe3e240b884b71f0d04d603e83e5026904be28c87a1085103c628c97e1063e03b409a4071801200640498cd300e23c9c0b3981901e20d947c883e51f0903c600c80931f12002466998191f0e0f74be788891cfa102c99d8f9080e3002400c809319a602fc03881d30946024c00c800919a60c7cc0c80ed1f0901c6abc967526c63e44444817907ba3e1a034c2f102be059200cc069003205cc28c824709da01c40c8845505d213b418c85191112224c9b187bd025e56bc0578e03056622b469a973f1bb101c62768173048e068a034c019048e024c717401982e61464123809300e206ac2768455048e05cc000807128f2024c0d581ad01e2074c0c883190a322224445889326c64d9c3de812f2b5e02bc15984a309da14640dc81af26d60064697973f00d106e6702936b1bf90646276851900b220dc42e845481e3091c0b98071012606ac27685190a6e0004038947902e614641238093035606b402883191112222c449936326ce1ef409795af015e0acc25b84ed032206bc9b5801901e106be2768d37115a5cfc6ed41ad89da068e00081a2835738c427794451c4d01c647680bf02b206ac0b981ad048e024c05f84bd05d2146402884ed088a14e4beb8893015e1ef4ad782b300e200646fe80f19a5e5cfc6e940718a3213b4222853911124d8c29e80f905d2224c3de95af2fae000417583190216114c3c796c30d460e743f9826b04c603c41ae9139020a27d4a4d80710c1a084c0dd41ad91da091c04980bf02e614640d582e90482373c2058e3300a237e499d888907ba056471441ab82e6091c04980011bca13b40d1d4451bcd064670281711bf905ce1238009192a091c0048787048e024c0048c8b088a000464184ed0a72224c3de80590482321464081732a5a32620b9c31b21a205ccc1740218a2e00820c0c43f19d505e618781f282df0f747ef416782b202fa0abcf2300a23dd2049c00902ce05e40c08c8702ae385c277809303a614a470a88a102dd024e0c0816702ae385c0008de102e2024c707415782f2055c05f418182f2059c05f80090302055c0c884a3301200fc29484991f3214e4018823b06d5064605f81790302059c0d181d307ba055cc04803f1f2506060bc8167017e0024000888911164d8c9b38157032206ac25185192d1614a400098090302214c7cc98632e223a2405d8f328303228401881811d024dac74441ab996a337c9b584a319ad06460e9888926c60644abc800102ce05e44459367017e055c289968b10e24edc3ae81ab035a06bc25a8ee915a23edc7cc8f7f05e213bc3a58749016e0df420b82e10c42187c35384c72f8a16ec3a386ee835f059c0bc80bf02ae074c000888926c6222c9b3851303225a2c0d581ad3012214cc318fb6835b144c25b952d06d63a04744857f008d06aeabc8f33030205c479581a5896e3cc20c8c0bf02f2055c0b38009000201ee65a8cdf02e201ea0c0cee12e223b320bcc00902ce00040bc81810322068e25a82bd0a750646000800902ce55bc0bc8181301214da0c0d56f07b22224445936311d606040c8968b21420214944953d016216ec0d081a3094623ac9b1970d2512042c39a81d30912205c2778f9a83474d9c1c88ee08343182c32e8811117d06464459367196a337c9b5807b80f6335a0c0c88b26ce3bb47dd936b02fb3e9c25b8fb882f302fc0b3868f02f23ee4193868f045505e605f868f001233740b3c167048e00240be8179192a14640c084b51c42111c29c84ef1cad060600480bf048e059c0bc8c95061e12749f586b703460904124818100b237647018d35029a18ca0bec247001222249b18179034232520bcc4b702cd05ce36e864f0bc631aa0b3c247017e00240b3817302f206440bc868f050e51140008e3d081205f20bcc17902e7142c444888b26c64d9c0b98493034a1a3c71d41a5800205f20b9c8930f7a222c9b380011906323c02c936b0482321464b8c81061e13220b3c24702e6059c0048179032306440d1c83126c6) (q (ReplayFast.packedGroup 6 0x2e60f581f70012001c7cc81eb03a605c47d1851303f233742c18889276e21c425a80b91efd07e627797ce83ef00240f5800703a607dc0fc82411d8e04dc061901b0686319436e803f1112222c9db88710fbe5c9c81584b5080e3f6c0578656820f1174107809f020d07e60fb8d1b006631940fc84ed2c563ffa0fcd445203507de0f58fb6817302e440641f3afc258ac112417783c60bfc9cf986502ed07b62b0800883d70c04004407591124edc66a80750b6612f466841e9821a0a9a0f0c6e90399077e612858d1f4d00462db801083a3087c0e640a38216028a0e7c4451e8d0736127831f0535032e624858d200d017e19c905f0cce1004b5186f3019616dc02f41258ace1594444888b103a1f7c0e68be1024a047c1368846839b0abc18e41c7888a1f920e2c2c30b8100a6aa08028837701fc104405faa5a235402f81eb0bfa1bda05fc0bf1f71062e0dd82a70a820a940c582c905b24f4c10341bb8cbe13540fb41b9a6ce1dca0b9c1e30a3213c429c8173058e222a0d9c0472ede3a020d7c0471d6e5dbc76541ad916200220d5cd0907ba34420d1c88b032e1f7c18a97271ce9065e445889302f61f7c3de972700b23d820c8c2ed112605ec3de805906820acc6b9417b85e6222cafc889280a70c34320877f005e014a0b9c51709e20c8203ec51709e201f201dccbf02e6144c01d417999ba21dc68d41739a3e06cc65f4139815e2112099c4ef0e660c6428c810b05d25f5c29c82131116224c40793670f7a565c13295ae825f0cc4aa4412185b2220206dc33d114502fe241883c80a71dfc02940a1863204e2049c56f089901e63c7827c80e3011c733405583e2015201dc261014100de39b863480330c34bc4400980aa006400481410076024c03c803701b601c428c80bf01e7111429c888b0fbe41da038c001190601c45c640db80022f6464b80db1be100de02a803b2b7600da049c4f109da2f32038cc8d05e61dc421b403b806e12d401d803700aa12dc710403b806e00ec0388092807702fc892888b26ce1f7c4448871276e4d8c01d84f1006e0f6400c8141001201540008071192a03cc09082fb21161d2c3a4807f0c361a8cb7392f10f16152c6f741218a2638f4b4080b706fa1e2c48782e120be131c3c440f3a24a222c9b3851909e2395c39982fb0e961d242c780731cb102fe02a8019028200ec5eb4071b0da006202ac037096a01c402a803b2b063f2a02ac05500e214643db40938946002a038c019028201c401d8c2e80e301c427780550a3200640a0803b01261b844449363088e1e844a58bed025e319c62488d72e2206346074093807600640a08245177d01c600c8141007601c46328019006e14c4181879730da14143ab953f0d6e03542f781d906ce1f4a038c03b0032050403880190282000404982451759024e00c83030f2e0504c36800102f602a45df9357113101c61228bc080ab00640a08009038e00ee25b8037801200dc01d8c8f00aa0a1c04980711c8d024e71a843f01da1e8418f8dd31bfa54b47214071807600dc02a82870012323c1f28e3480ab00dc004803b191e14640008de9003261b471484ed088a14e444587df0282086c5e8403b806e006401d80bf028201c4090851909d6006407985373102222c173936701260152090c51909d600640008df1178e0bec1a683af008e0cacc4082cb11d2222444593cf26ce37cc3a5861b045d02fe00c8141006e00ec00c986d0a3213ac05f813326ae38bc5eb812102cf1114abe4133806e00ec00c8303310203ce28c84eb0a6e222c3ef97272f9e2f1205fc01930da0c0c0008def1bca62040994071800237bc72b976f17ad00f61798092807700dc00c81410012000464184eb171a5c9c3ef81f8806f00640a0803700e2073c6284037803205040388009006e00ec28c803d2b065604223809d897a3f1a01ed7f118a6027462a8c43087e07843d0803c813b24dc0978447097a30aa01bc0710032002439f830330da620401d8519006e5624ac087dd088a4d8c1d78e98806f600c61b88ad006d01c600c814100e2027405f936b11ce1eec42e95890b06312205fc07900e23194ac1901a813b00045ff95831e0901c625e807080f300640a0801930da02a43cb80090432031c14240718032050404e800102ce02fc04e816709d6111c07981730a3201e42bf807082e700245d1416789d60064004817330da059cac380f30a32227a0b3d86d06062e5cb20816682e7006404e84eb0f2e61b40b9844701e602a49ab8823187905cec3687970b4a0dc2049c4eb01de024a0b3cbe3184e1e82099c8ad008d027600c8141013a04cc255800a82cb4e6c1d48ba482670274289958707ba222c9b387df11124d8c27580090002130cabc813302e2040cbe78bef2a5a4cec420413387ba22249b1957909d6300448c8bf305f25f3c32c80472a5a300a04ec4ab00320c0cb20986d09d602740b297270fbe222c099416580320c0cb20879909d60cf400494a70f3e616c29b888911d6057cbe782c517d1057e9cd883b173d027600c80090002011c064809d032d03265c888ad17ed02fe77988cb185d024e28c86eb0a6d01f69e794a880e31464bf88c6509a240aa00fc0ef0191006600c801f1c2a057c28c807109da111429c88890ef602fc00c801f00fa141c0048fb7061e024a0afc01f0032) (ReplayFast.packedGroup 6 0x2d40ad8e74807b07b4023803d0081031600981af17e1022603180792fe25f3a03cc0630196031435783e500aa00240a0856100f2022473f40cb875e4d8c4448013001205042b083dd048207ba062c013018a011c7658eb7019305c40f640c5875e4d8c4448013001205042b083dd04823e9a03cc047064e1cd428c810b00ae114c0b8949b2b7a55cc90b950d1d12182c07c86e50dbe00c2031c53100c661b403c8148810f004c27884eb18a901e6101806380c604e400985310012021c03c80b5808e2fb401e8eb2810f600cbe740798f1e00440a440638272138428685190216004c00483550d2619a405086a300f21cd404380472fa63acc74f8a451d0e114c3f980cb088a55d4a7a950d29360d7c1b080eb0dca1b7c30580630e35021e05a88072b7901e6009878d2f9e3b2203ac24119c1015e19387350a32042c275845307ca485cade950d29361b9405881a08083011c5f7817117cd00c605880b30b7e222c27683e5064e1cd408582e90042015c06680cf290222e437687110f660d8c0b0880f04c60102009c01300620004182800700ea16440324075806200040f583050e7214c403a83390cce1f6ca6f81e32722190c31890bf037e07f42eb82b909964f2203ac013008e0904018800103d614c43d48013008e00c400081eb0ac2144c03c84ef03f612dc062888926c60ebc03a8cd280f3004c02381eb006200040fd954719be217c7c740318192004c03c80650a5a0ae436e86672ba200c400481370ac2001ca8c85911212144c16482e701fe1ccc08b864317fe29dc78285830212222444588710fbe4d9c08f87d70ee6136404380810d46163c0838f0d08a613cc07486a5091a0f2c1c0411780121584289813717fe03cc77e40ff802601e403295d10a5a00c478f40c9802607ac03c80650a5a00c477440798026002406483b301fe01e465d803317fd01e607f80c90012199ca8c80af00f21584289801300b60c2c0e093852da2186cbe585372aea222c0dc8cbc81ff032400483b3002607ac77440f1861616249c240c98026011c00480790482002400981eb03e632d419180ed1dc101e62b08513002608743bf849f00f200e43208545061a207c017827100a6132c27480470a6e0324444888b26c61f7c07881bb303903c600981eb075e32d204fc51508a604ac1c180ff091d02765ca885f182d0096289857e802703c4012809f001215843c281c32db2448403c90c91122013408b8013024a12dc0b881330806160c04e4125801215840b88261024a060441b885d0806160c2598c28830309041ea412584822f9a009c6dd004a002404f80790ac204942788181065e064401f823d00250606278813307ba00fc80441338482068a092cc11178206145f74117813e070c00491212db22244026878521921b7401281eb00f2024431e85610a26089408b869b02e203cc25b8f931af63cac7c381250b05045e48f8be081e300940fb40cb87ba114c1c94025826e0092049c4450301009607881390012032c0f581d32c56027c1d980790a265f2c0498171004a045c1208ca6822f04cc0444093813e01e4be583b3038e14e4444889326c61ef402c882900f21e1408b83350df65a7445080930315032e09b80cb01e312dc04f40cb840a080c00481eb04c2602409c80f1018a222c9b387d51112074c04f87a3019605c466b83b30f423a02065d36319be3e947cd810b038a57fa062c13903a60f7429c84451f0d027e10b809e815b04e40e9851311b230840628f8c813f02b400483a1013d02b60f5821f044e083400481eb0272074c289826f013e1dfcae88775015a151429c864f0d46222420380cb276e02bc12081ff1d3d089e6108fa300125c9c2b082238fbe149210fc1370419085e004809f0a0a00e2109c6a30e8a0fb2106c009013e08740fb4209aebe558c2c442058a1a00e40044203ac5600220fbc1eb27ed04e6003800881730bcc9af811e813f07ac004800703a607dc27781710172078c04f81370406016c1028feb1a0e111409c97d6840b002405c809f061604dcb6881c183c60ce40e04203861604dc0f1833903d6001c0e981711f465b440e0c667217d027e05c81f703d6002400381d30a2613bc101809f038230f4222853911261ef402c8c0f0f8e09245df41c189de03cc3ba853902f60c541248f4f0f8e366a04fc203017207dc0f58009000e074c0b882f509de08146288c490b065114445889317464d9c3de852d01861d2c3a480590c361a8c60795db115e070433b836d013e5b9a102c203017207dc0f58009000e074c0b88205200e160c0bd831504923d7c3e38dae840b002405c81e303ee0bd427782050412222c3ef9367023e1d2c3a4807f0c361a8cb73938906de0b2422e8667084d08262c18403096a3f2a102c03319fe160c0bd83150492332c3e38c7c840707dc0f58009000e074c0b8851305ea13bc7d18c2101e63e347cc843f0b06222c44687df26ce213c08f84b50e961d2403f8f7f0c361a8c1be96e706b6049a05cc203026e02e40fb81eb0012001c0e9851309de08141208bed01e63a7a102c0b903ee07ac004800703a609045f68eab01a705c475982f509de10fc2c1888b111a1f7c9b3884f023e12d43a5874900fe034c74a861b0d46246a101c0b903ee13bc120887d195902e60f580b91d0d07ee7c6885f19b9))) (q (ReplayFast.packedGroup 6 0x8447a78f710b7e565c05a86a304923b5c8238d7080eb033c06581ed0082028442c96750e6a042c289800900aa009410886931e9e11142df982f29ea5f5c44485bb0dbe02cc05893632e1a03e4244882b0c1600c403a40cf8196002401281ed00820284434832707ca59d439a810b0a26078c1088013019e034c0a08a851e4e03d422285bf112e43441fd8889016a02cc05886e50dbe4d8c9e78ecd2e1a0b4407c84892dc64f9441580e50d46182c15b40d383da0c9c1f29675001200941088f4f1ee23cc42df8027016a3b5a067c693110e3cc2065c009004a01040f683e503c60cc49e788890b7e032c25b8fe280eb07b400487c11e9e2a7c76b86cd1ebe157c21d82130fe50106012800903c607b40098041019e034c03a80eb01fa038c22287f704923bfcac68d9e81d7004c7ba8edb05de10243a5861b049221cc6ba4075804a002402080cf01a607b4289801304c20ba4028807502ae05c425b8f6281a7511400987d92fae092405785211b55033e0209445001207b40098693019e03f446780e2819f0094088800906161bc404a82690a1a19a42d5806500263d6a03ac51300260ba40288f7280cb078c1988759029a018e0f183310eb24e440cd81e70312081a020c041021607b400980ed087e02dc01f82c32ff2222403183c902823e42031d3b70a2620ac24381008083004c0a08f9c807b0664b75403b8c8219a40f197832d0900960f6803b027a0104012803d0076018c032800900ea0c6c00680cf0c86034c07580ff02f6160c20184b51d1d03fe278800900c600ec0328e7b1d5a0ccc21f803f29ea222c36e87df054a2194164885681d7018c25b8bec81a70024031803b00ca06b41868bed1cf23aac2788333087e00fca7a888b0dba1f7c42b8864819f12dc031803b00ca2fb430e8e9e80eb009403184b71d0d0106012803d0076018c032801317e23abc278803f11161f7c10d8ea300823b2c25b80d28083018c00981ad1d91009601e803b00c6019449480750012033c0758041004a022418d8ea51d6a05ec01f40eb80c600ec03288e117da022475940cf80ea018c494803b00ca033c07f80890082190407540ff97ce187474c40eb863600ec03280630a6202245f6950d0f1e16a2067cbe10c3a39f2012c36b1d120094740407580c600ec03280131d6e02245f8406380ea00f4031803b00ca09040048561086230640448f93096e3e62066cf870c3a306a065c5bf02dd018e01d813d048200ec0328063001215840b8801302f90276009873f0272002c28984ef1fde03cc62a4063807a018c120803b013a04f400480131f765dc47dc409d8076019403a80090ac2004c7dd87fd03bd018e12080628113088cb934063807a018a03ac13d0075018e00485610a2600ec032813d00263094c028f9109e2059c43240478a26004c6128fa7300a03bc08d403d826e00ee01e803b00c632bc02380090ac205c465384b71959018e004803d007632b40098cb1008e1a4c4708b8f0c3a328a01dc063007a00242b08075007610c40448643013a0bfc5cd8cff071a183c3cc979305a6082c03f908b0fba1f7c475888b2352100c661409d8862090466a4089864a13bc00485610a26022404e860f019621b466291a90dd223bc33790d081972e645c984451205027604e886d0482334a04ec241013901e603c8b95121a3302044c4ef19e603cc5d1403b80ea018c01e8013174e00ec68584b7007a004c68e403b8e7e00242b0803d002605c401d40758012001c01e80750112032c155801330de05fa065c013019623840d5888911d6033c00a40cb9a3661b41208cdc8113002403a8063007a022425b8ba319e6346c30e98251975022601e8063001201d42b08089019a222447591a90196551c66680cf8482183c66f40cb8012001c00985310196183c3cc80111999032e0658241196903362df83dd19d9032e44587df0482008a044c03d001201d42b0801319e6346c1f48241061a222466e88eb0f2e529c41340758ac2018c01e8013174e347c0448cf730da01d2044c4f10a26004c22282410a723384444888b0bc21f7c42c8d0b029e340a03cccb502e2335a031c079007a02241018141096e018a044c08900121584b1580090a2e1cd406580cd048205041ee888b26ce2224475817108a613bc004830b002661746698cb52a2a1a8c3a494310fe60aec1e040cd89de0c94676844521a21ba466382410c1e335a065c241034d0226004801302fe10c43498cfe80f3046401e801304824e6a01ec08900f200f428c80090ac2032c02380cd064e033c27783e5016a14da067d67517de39ec0198e890c1e3b1a066c013096e3b22065c08900f200f4065800303f212dc80d40cb864607e40098c6909e203b480f40a18a3250ca044c03d0142002418584b7011102d617a87350a32042c444888b11d605449b387670eca029c3a486e50dbe18143558778814300240a0803d2c5612dc42f82411f1901e601e8079014206b405a80c58bc2002205acbed00663a1a050c009007a178445883af0fe223d41208013107101e601e8159061e01e4044c0130012080c0a096d10ac2028404496751d0e3a7c73c84ed088a22bc86882490b121b74ab184248113004c7644079807a0564101814100c709040fd403d80c601e404480c5007a2f9c75a8033036600242b082ff2cea) (q (ReplayFast.packedGroup 6 0x14dc444888b112623ac3ef87bd008e0bcc0f688652e4e46a403f814b0012029ca88861b070a4e7c7954047805a008cbf880310a2e14dc4459367111223ac0108103235207b2018c021004600c400981ed00de021c0aa4021805a008cbf880750a2e14dc44587df01125c9c1798025001201e4023831b004254340bd82b30c9e5e0c6d84079804a00240f1802d2fe2145c29b888b06620bfc03e9389027a3422023c009005a008cbf880750a2e14dc44587df0112219403f81ed09065c9c17993670e6a00941988289008e0f647d280a72a22225430d858f044e01cc03c938510c2221416494c7218a0a9420893af0e4a11242d688da811301d4011802d2fe2009400481ed01120ba418d80212a1a0acc32797830141022601697f10a2e14dc44480250112306c99d813d17390226016802500260ea4611933b027a059203ac023005a0094009803103da01bc892815511161f7c124846110c201d2037c031004a004c00481ed05fe022489283f1205d00c6016801318aa03246344023808e027401181ed005a0094018809b09e201bc1d8409b801a00b40128c0909d60f74037c88b0fbe026a018c02500de13c404491251112222c47587df23522194795807f00620022037c0ab00de2222055c02d07ba61b460d406f804a00240f18483005a004c475801d06564f3c09e815e804707b404e804700460024016806f11c209ba037c02503c60c6ca86864f2f065e2a011c483013a145c023802d004a0024037830d03c6192c0f2853711161f7c05c809d0a2e00b40128047090601bc0f2853711161f7c00483d90422306c22180570045024e01693f6810f0ba401680870a26024c18a884a813b07b40238009061a00b404385130a6e222c3ef801306ae1182037c303002600240f1838726ea192cac796850af6528426086d6808f00b401281393006011c00585130a6e222444588eb0fbe4d9c03791a900120274174831b00425434159864f01565e0c0cb810281570284044817b1b6102860168bb902e22f0204ec025008e00b4c0181390016144c29b888b0fbe01bc00481e3111223ac8d4936700260284195809d05fe040c9e79389002b04f400a40a18272002c037802d019a02240b88c22813b04e400587df00de4d9c016802500120bfc99d813d09864e2430e80891fd901be01680130a9205c404e4047805a600c01280470a2e14dc44587df03da015418d85512a1a1b74327806f01370024378849100fe219407b406f804a04bc0cd833100125d7c18681e3037e1d64037820b036e081a02ac009004a00b444384910159011e0169803004a00240f685130a6e224c3de8055008e016404986f104d2010c12494550a4201d2049c02d0026304c0448f6280eb00b40098bc3011236ca02ac009110e0092020c86f1db100c6325939e805b009400480310082016c02a8009026e07b403a97e5012600b404d8445088e32dc671958d049231da04dc31b0a2600940f190d10a721ba44458cb3199a4d9c3b982490c3621cc638402d8126015418d8025001204dc03a97e503c60c2c0168cb7088a09241fd979d18dd00b6088802c812701540f68009026e01d4bf2800d012633346658171096e331a049c31b004a078c18581110662024c1fd864f2f064e4403190bf0332066c00787ab033a1b8a03ac009026e01d404d84ed0f22609465b409b80121a4c04d807500aa0c6c09b80a1088a33ca050c009026e07b486886e9199611ac659409b80ea143439b8055063600940048137061604449658cb709da11141fd807b8c9e00ea03ac05503da00940048137001a01d42488cca80eb098428680090616001c0128331083e09a433486f10076010ca6d9471041101561018025001204dc0f6805500f604dc0f1830b0222050465a802da93200b43b5405580aa01d203dc1410026334cc2e94050b7d01d6130813703da050403d4055801200941d68025001204dc03a850d0616044444382690cd21bc466985ab012a1114032805480eb13b49d0405583da144c09b80130a722224475814130b901060188137002601041018cf6808300c40f68513004a002409b81e3002613b4222853911164d9c0a08ce10082347c3b9861b00aa32fc439809a80ab04dc0f6801302e2347425b8d0a8083004c0188025001204dc0f684ed0a26111429c814119c2224c3de830b0222143413486690de216ac04a824900ca31fc66787c300b232fa018c0250012016c0f68009006213b427584ef008259d402a8f491ea205047938159304a02ac768405580aa00c40208009004a5e140604055804a00240a08031061604440f998192da21b2404a8064808300c42768009061607b401280130d221e340a096d10d923e4404a80411ea655e49b19001106211ac02c8efe80830024185811100c900c608581ed0a26009400481e306160154108801300821cd4193967501420f9443480cb019e01d406980b5305e53d4beb85390062193c2dd86df015e02c4444823126c60b44b8680f9091220ac30581a10cba22e412887b3020a0bbc76c8aa52dc61c4414081a906be1dba05ac0cb03da01041f29675039d00c61f281ed2cea0c9c39a810b0a2601540128211305e53d4beb85390b761b7c44480b526c63d44b8680f9091200c4305882a81a701d406780cb03da01040509367064e0f94b3a8009004a) (ReplayFast.packedGroup 6 0x40104005803a12dc0a18001000e0c6428f810b000a1ccc0128a3d1d62114c35684f500463b142c0936b048e39dc46e88e31bae4d8c475882b10d6064cafa812d2a7a4a2423895df016602c407c860b0dca1b7c2af8e9c804700040028007004a3ac435684f508a6147c085801d0f0a3aa424987eb10d24d9c20d85e50492008cb1040258482001a011c0010c3612f4238962b07b6113cb638d98803b050c00e4021848232aa00ec0012c0e001e0a18141000d0056000880a800f00040028cdb001200040038013896e3e82003c001000e3a12004c0011f61001e03b936a800b050c0008007000a3b0c76086932c41001e1208005828200040a18fb31d0a1434002841f2ccd00164318001804a00b40028001060a078c0f685130012044c19b961529be17540a6939104620184b3880bd0c36190461f8013000e005403f96ad303a071cabe401583c60c141e683a2800f004c010802d000a002401280010baa078c19b8113060a5854a6f814d046259c43208c3f0c36001c00a81ed0a260fdca7a85390dd2222c0dc8c108027008401680050012009400085d503c60cdc08983052c2a537c0a682312ce2190461f8007002a07b4289802700261e8c29c888911d646a40b5801d10da3cca010c02d000a002401280010baa078c19b8113060a5854a6f814d046259c43208c3f0c3607b428980130fb214e4445936700461dcc4548020804700140f68513005a002401280010baa078c19b8113060a5854a6f814d046259c43208c3f00261f6429c888911d6001c00a8027184a05ac0798fba802b0c1447f95b32972629cb874009800a00040128027012500160128009000a008c44382ff3102011c00a8f1e804700140f680150062008c01a8033049200fc25e891c807f0c6c17d873509e20424289982f29ea14e42dd86e90dbe2224445889302a24d9c3de8895212a0e142c78605086900ce004802503da00cc19b84f10a260054770803f1112222c4758871271246a41648ecd054a12dc36e83b51dc500ce17d84f103da144c0048015004a010418d8033049231bc02a88ef11ea1f7c42e8555023d01568d482152f3a32ca020c86d03da002400a8025042232d40b98057088e3b8c25a8edc806b00240f68005006213c40128015006a3c14124843f1abe60bca7a864f2f06249201ac0151dd1008e018800509e207b40048015004a008c7758f07087e60bca7a864f0dd209240204023804a0024016853106a2009400484910062005401187df111616fc77e4023804a00242488005002a008a018c00509e2009400481ed002a004c7768033197e0cdc784843f007e2224445888d0fbe4d9c427981d26a6538c03f803501023bfc37886431e464e1444a82c90d4600c478787a72dce3bdc1ad837d024d00c69b39095112a163c3998871002a004c53e84f1021207b428980e908da1a9427986070702027c24692a11db500160128009002a00b400282ff31022ffa002c015005a2fd40188909049200140168013002a300c0f68009004a0844c1794f50c9e1ba44334031805a0054004802509222ffa011cefd29c63ba2010c02d0026400c0b38574802b00840118031004a004c00481ed000e078c02a9125111223ac02c806f0656011c9e7801480df07b402a9125111223ac02c91a9111601bca8883df034901be0f68055224a22244758059235212dc7b8405980aa07b4892888911d64d8c0048007002601640238f752af2005202cc05503da449444987bd096e004c7b980591f7101560f68513004a00240f1802d00de01cc195805509de14dc44488eb279e46a409e8b9280ab04f402a407380de07b4289802d00e613bc29b888911d646a425b8c0e80e7308c0068c1080df07b4289802d0026304c63484ef0a6e222444993630f7a55e402c939a808f00942b082ff07e24492018c031004a0cc4011800903da078c17f813d008e13c4179912511161f7c9c4886500fe4e7c037807d0c3a190c67a406f804a4e7c01680130c8615d2023c025001204f40f68513005a011c02a84ef0a6e222499d860f174501560168ba5064e0722023c009005a004c3078c668063008425b80230062011c0f6912509e2009402a831b0aa205eca8682490dba193c2f18dc280ab011c01880210046187427881ed224a222c3ef886500fe224c3de9367004a00240f188af0a2e1cd401680910662015405388950c3602b435186ab2dce01cc1b78179041e5cdc3c1405580463eda023c021004600c425b802d004a011c18d83430aa2543412486dd0c9e178c5df4047805a3082018c021096e008c01881ed224a222c004802500263ee482188ab2712347412482c92d763712018c013005a309401283310012319c018818d2f0645040268661113500c6016801304922f0a011c021018a008c0238025001207b4018800903da00b4012849101f500c62788030808f002418680210a0a00940239375093a1adc0a6803a808f002401180210a0a015425b831b061a00b401288d900f65432011c023004a002427881ed0063449444587df10ca01fc3784023804200b400981ed00622224449802326c623ac3de8c1300b255e400e813d174d00c60168013012e14ea011c023001200b4012801304922f0c41697830e2e0532011c009005a004c2f08c24804300b4012801300465fc401080310a2e)))) (q (q (ReplayFast.packedGroup 6 0x47b7413580023fa2099c0011a0904c60008f5c825f00047d0412d80023ac2095c001204904a60009026824f000481441258002315a091c00120650486000903482370004673411980022e8208bc0011991041e0008cb8820b000468a410380023eca080c0011f1503fe0008f7c81fb00046f640fb80023bea07cc0011e1503de0008ee681eb000478d40f380023c72078c0011c0103b60008e5281d7000464940e9800238e2072c0011c59038e0008e4081bf00046ae40dd8002352206dc0011a65034e0008c7a819f00046b740cd800236fa065c00117a903260008c1e818b000463140c1800230b205ec001187502ee0008bfc8173000462740b58002317a059c0011b8102c60008dac815f00045de40ad80023662055c0011b15029e00090168147000462340a180023d5204fc0011f2d02760008da4813700045f5409780023a1204ac0011e05024e00090148123000468b408980023f5a043c0011f6902060008d1880fb00047fe407b8002410203cc001207d01de0008ec480eb00047ec407380023f22037c0011f7d01b60008ef080d7000474940698002387a032c6050be1018e18d816280bf1cec39e804a802b000400a801a80b31ba419180a303a21da202bc001185a5dbc7e74055800a138425580538286011a028c0012c35011e00d802580020092020c0012d0500f60009622807700047ea401b8282006a01bc0011b7900a600096028037001427084ab0286000400284e10052006c3ce80372eb600ec25186d4806f0004019802900361e740f1830b000a138408883310eb200d40048663006e00ee25188c4806f1b4c31e9684803700cc09b830b000a1384088801b0a5202ec33382b92f725462014c0010066001427081e30616044400480370f82190413486f12d0a010c2d5809500ca5d6c2518001026e1b5c34c8029031e3c6468a855d207d00de286841f00660eb400284e1022214a401e888f00760ffc32383bf2806088422f889d006d00ee28681110616006c20f874f007500f600284e10a520ce439b813703c60c2c22c96d1024642fa01dc6990dae20b40904033804e0022016c0011d81009e0009606800b00040028015828601b2002c1430009003e34e86650e1d0016000800f02823b9c000800f000a04dc65c8015004e3b5412496751aba00fc78e4027800204dca96814119723c7477395f700025e14af9401580023c64007c141001d004e00082f51c02390472a86ad09ea009a007c001005a003c0098015000a00ec09b805b0066000400280150026003c016803b00b6010201dc03d008e00ec09b80011992324c678851b1a3100ee890803a808f0004020c2f50a3e011a01ec001026e0ecc01e8d19001a332201ec00107660bd4399810b0a3e01447a68f6f09f23d541e48439092602dc3f587ef27d2205c3dc8485085500b60078005002600b443082470002016c020402d800200140078137002654b4bde8015005a00eca968247000238b471c8e55007a0f2421c8804807b000412486331a6500b600081372a5a5ef419882f502220c2c0f18759005a12dc01e8cf118f6341427c82b30d5a544a01ec001049236b46e097a326d500ee0008c9319e220bc67e400f8002003c009801505ea3dac09b8d150a3e0142007c005001e016c0298012801f000400980150e7e00ec2e2966f000222bc0028331061604dc00796d11a2a40fc01e85888077004c01d8053848e01360008e5080830924699403b800200141988013002a0bd4088830b03c604dc00787592f7a00d406d951309f23fe201ad783031a037c0a64013800200540048013000200ec7978005001200d4709813719b63e5c05b81290fd61fc440c88f500d235fc01f91a91f6900fe3c2805e8077000401a8e1300120014430962c806b000400a8009006a004e3568012806b000400280150012016c7c58f97079204dc66d80b709f20ecc7da82f5064e147c08587330e9223749b188eb105604c42448764805b5e0c0c6804d0299008e3338339031a178cbf5822d0e1221240eb400f800a199c088830b03c604dc3df87c700c6070412c950f01e2003ca8287aa802b00040028023007600540168f6d099e5b02016c001026e345cb58800100b63fec80b84930fde1ee409a82491fae597c6df40158076008c00a8005006a010409b82eb01ba17ac0298c6b000200fc01640538bd655ea023c051005901060028491002900ee09b803a807f00043748543039a5c540c181d48077000401d8f2f19b659d4011403b80023ecc01ac015000a03740cd86fd054d008e0008015000a008c01a90412d820004174851f2a5a01447b64035800a000420584912d55008e0008fb308163ed200ac137004600c40008015004b59bc0044015800214743ae8483004a5d6c00a803505d25ef43f6403580023cbc2a18cda8063000481e402586160444002833103c61d64286806b0f821904134803b024205b40a64023826e000401180252d563ed2012c001004a40f4000975b000a00240188033848e324a018c0010efe417c36e8299005b091c700402580020094b9e4023800240fc000802320790096187850d09920012011c053000b050c0008005004605040124027adfe1d22012c001000a01b4010402380da01c2010c00104823b9a00ec00100d9001e0008f18800b04dc00280070286) (q (ReplayFast.packedGroup 6 0x3d12021c1551e6e010c02c405b827e055202cc13f1985014e0aa82410a4e39c2021c1550286301c17683192d7a3ce2001cf39000639c40aa831b2bfe1fac9b18831048e37dca85805b1e86301c39093892a220c147674035896e04b200dc01b028201640218053006a006c3cc823f0059016600d878b00b201840f1801b028204f419482ff02ce5bac0cd879700ca1d0c0ba81890c6e517c32794ef2a7a02dc47780a32712029a032c19b03c60ca417f817b02ee02640f3406180c2006a01ac13d008600d4059801d028202bc00d80d300ca000c3cc809280cb037c06e832b03c65cac9e780cd0fba5e2c10d80ac806b006c01a806180c2006c3cc8059027a0414001809280c31e64016405980361e6403c403585fe078c02c90cd00c205d401a405980360504029c13d02f2005c3cc80792e5602d2021c78b00370bfc021801b046e5e34016401b8086006c17f80653102014c03b404380360bfca538017027a08cc02181170272584c3d297930fd602040ab4043827a0bfca5382330036005c0218079020a584c3d297930fd602040b040438466007400d82ff294e005c09e979300b2041c079961300861fac040c7632105016600d813d00b2020425581210d8612dc09340598036014e25b80528037007402c801b0466031202cc2ff294e005c399813d003a006c08c815b017602d417a988101360164255812480a70bfca538017027a007404a8087000e041cc40979300a601c204ac13d05fe529c00b812b02666204bc9812d00a70b4c02986a0810f0bfca53801705f604f4b93802901de1ab43ee87e10c364d8c40d80873102523c0ae8277049e045cb09815e810f5c9c3ee9363020a584c032c84d0059014e17f94a7002e04f430d8643003a010c01481330f4a04d2021c1070f4a03ea01cc303294d00a6b93938b0bc9009e021802710a60c6401486ad00a63194b9387dd26c657fc80d402982e600a4021885300a631448158027200e229c24940278086009c0b9803902762ffa013c2bf004e014c5ff4043828e05ca01cc173004e00a609f82be804f214c18c8f1f1e1a1aa435284f505de29dc0b98247048237bc73480270a4e3b5c790963d081a1bd4a9e90950b760192013c8531e3e05cc09f82bf11a6149c79097850492062a00bc1030022009c00e8039061a005c3cb801905a60d1a00bc1030022009c00e803900361904186816f00521244378826903c601fc00b977500865a14a2a84d30cd20c4c2748009223a066201cc041003a00e407280fd0282020c078813d01d60c7c2cf80e88073091400e80db015a061c0a080af019e037c09e80d3063e167c04e4027820661b40c281030022009cc368148804f61b4020986d088600a2008c1030022029404a802708860134123986d012a0022013c13730da0254023863f0a12030c01c8181003a009c0a8809f0192021c04b80f7049e0424179873503ba118a061d86d0079025604a986d017b238401e40a582060044c36819c812b18fc3c785fd2ea61674358810e80230074008802f82820152008c103012a00740a48797060608643cf834705a602942f086410416151400b8011005e155c9e2866d2dba5a42008c79f0f2e12ac00840a5818e02a405084bd01490286016823b00990256081813d018612dc00e8055012a040404f80c9025e02340cb87e310b60fac25e80fe812b030c04a813d003a01543c784b70142055c05e813504ea1a8c2a2824701c90286061813d003a015405082470482020c248809a8143030c04a878f096e048c07c80a104ea091c351854501d1048e123824101c6124409640f9811a030c04a821b0fc6216cbaa861b0bfa1e3c3044095827a007402a84b701f6025407b80f90176023446184bd02e1030e09e80c304c2014c0048047024605ac05a841d02c1048eae88026818704f4023801d02b203ec07b8053062a107405d404f8676078c0618667009e08b2081c1a10062048c09e80f5820603d4120816481eb007408180f5007e01ec0a5800d02fd048e00e8091032205040b1814b003a03d425581230d8612dc09441a1819a00c40d181a10f320cacbc9824501d9068e066823f02c90686124810282ff12ac091405181ee091c07e404180a20102047c17f011e03920cec01d0321066612480ae832f007410d80f683270074089419180aa05220c7cdc3031736bc3568d5e830f07c41238040830b007402a408f811e022c05e41818302025c192808683030c6c18b807680430084038417f811a023c041411d85da538c08e80fb01de04d20bec10101f60ab40ab411381ee0324097976f020504460888295030e06d2088c29502220e941cb9238822348b41cf9312819720f405f8fae8107032c25d8bd680c34e5416f82cd0222136c089832b00c24e743fa879b045a19d434f9057010602cc06996eb309905ee17f95d282f30cac17f834702cf1e640824047808e00740b340478012007402381790292009c036c331031a5aec150825b2a6e21240a640578112015c036415387162344c4a40018002054a0bcc0010cc505ce00085c482e300042dc416f80025c520b6c0012f4105ae000975882cf0004bad416580023b0a0b1c00118c105860008ff882bf000473b415b800230320acc0011da9055e0008f4c82ab000479f415180023cba0a7c0011ed5052e0008f6c8273) (ReplayFast.packedGroup 6 0xb4b3c8020804703b411d824500460592012c7970071008e10c809100f65d140664021815e0464ba280c48033015c07e40158012128c255800d0006006c00080170282004c3a980a080270164399801d016a01340958007020a053c014816d049e01ba004c003001a004c004873f06061e5ca5380168013006c026803100160014000823b005a002405a954d0fba4d8c0a795790209002601b80230011004e002800d003a000c00d8001096e0064005800f0476091400980cd002e21840b24013803a016400980df020e01c405d97972ae206343ee84e502b1004e00980af01360464bcb803f0306063406281e102b5004eaa687dd26c6007c0588067025a5e5cabc818d0261003e07e80e301da007c041400d828e000a002c00509c1000e010854d0a9e000c00080248007000c010800f0a9a004c25d84a5096200042938713002a00340a9802730160114bda819e801b00340e94027804e0364919805d2481009e990933100c2492a00ac0210006003c2f785f70a9e153425d84a509620004a8580270c8606241b8801502d20c14b5040158daa03442ee8014804f0084a858003001e17bc2a7854d097612c400084f70daa034485197b53016005600a8027057d004e00180210002004c2a6854f004b031c06840158086005406c8061265d005691f805d2491004e25d84a50a4e0022007c4a5096215340ec81db11a20152001c003001e008425284b1002a15342a782830772004c06c80d1077a01841ac93328027495c14183b9249a47f491a806508de3682001c00f004212940e980150492000c009854f244d004e0d884a50962153414183b9004a004c82b402589620a0c1dc854f0a9a12ecb6d85990c06617c02985c724320e6405f400f8042050c25d84a509620054007802500061534924922501ae072c0de91e9249e5cd490640259abe003c0e98daf0b1a2efa007c00f004a3604a8580e6804b003c12482452a16385200ac015004300040ce40158962129425d81430a9a153c29f80152b1e5224a85854f0a9a0104054977c802b522c345868d0ae6186c2d1804b28a200ac02f869700d200ea009c8d10075003e0c7824910a500263199551001e46b2000c13f027a004c1208009000200f400a8019096e064a009c001007a007401080150012006404d81652ede00d2004c001005a04f41208008800304fc000400d8196091c0244001827a00040098025027a01b4004801d005e04f400b800d029e013c003400d8e7e011c00e8009029e02d403c800706360cb400680e102e5004e01b8001803a00bc00c806b0492000405780df019a5dbc25b80b0800301ac09e801d005e004c0369121003a0004028807311d9014600e912100da000400c80f500c605f404684fb0fba23ac25581d3235212dc0284063803a44840368001003203d4478816b070a018c20e8833011e055c07d87df2712189c006811d0592074c22e8760800305ac062807d00021072009c4b7002501ce05d800d02b501460ac976f0261004e0288019027a01b407a806b003a44842fe8247095612f439187290be6076c0e987e7077200ec33c801303c6189c35983770c46109a028c019027a01b407a806b003a448412383370956074c039801380260142039c5fd03b65e5c31d81e30c4e190c35996a3029a4b4c3c1828504020452037c1f50ea101ae09e8019003a00bc25b8112806f00dc12482450012006c026406987f25fb2033c1330976341a001c0670005019621e800280c30e6c001405d872e000a020c0410039016627a84fd0171015e071976f010501561dc803a80a717642e6803a809339643748e02808748c406c931e80830c243ca940e80770f14088800380a6000c01d80fe8007051c020804300aa022c17b80030fd61f7c8459063011261b40374003828e015c055813d0236012403a80732e22506c001802300d501260a3813d0092046a02bc147048a015600d80688083050c020805380a600ee25d803a80a70cf400e805500a6022400c803a80a71cfc00e8057096e00ea024c08500e501060a080fe807701847bf805300860bb40248fdd00760104674805904823a540328e212a16190c7ed84fd1f960174042807f0fd64d8ca6988310b163bca032c061048e3dfa02ec0491fba33a408f94b701090126020804900ba010a024c04919d200ec0a280591efd01760248fc119d200ec02c8f7f07e601743278fdb05f610647e5404980c23dfc01d80651fb61e0440f804880cb018401d8143008633a47e58f7f09261fac3ef852309fe042c39984fd2a9a422c710807f0896190c20984b1094a0f1c7e897a91fa501860a3803a808304fc01d40198e7e006425d8016803312ecbb380190c02015200cc149003219043168639066607a42a080d5032a010202dc0df015e163405840198f1e0064bb386890d0a17ec2fe805b008200643c786850e5615b202dc78f2a16207c22740198f1e1cfc25d80170712180402d85eb0bfa5d9c020849100321854336405b80b61e3c346873f0976005cbb386390c5a0434320878f0e5e018401e405b8e7e016c2a6801680b71534bb3805b00c202f42db405b8ce612f402d40618d7a1f3202dc78f0b3a15b4227405986323f04029804305da5af47e54053828600ea021c0c1097630ba001c0031e4a051c0aa40038086016c66180530006))) (q (ReplayFast.packedGroup 2 0x1400084b9003a12f425a801b001a597c01280cd0316016a006c245016a005c045873f002605cc333805b2d7217fcba14009800612a400280010972007425e84b500361e5c3c5857d001e05cc122805b2cbe004c00b40038012128c255800d003a000c00d8001002a050438e802502e6008c00c823b048a) (q (ReplayFast.packedGroup 1 0x12a400081d3006600dc095965f003e0042000c003097a12e400d80a10012000c25c801b097a00040264009800612a410c800a8003091400480030952) (ReplayFast.packedGroup 0 0x184b9095212f400280b5000612e425e801d000e000c25c84bd096a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39603 : (runProg 6 (evenMask 217) (s39603,get4 s39603 0) p39603).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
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
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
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
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3914 := (m.poolC true [21] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3947 := (m.poolC true [41] [16, 32] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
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
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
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
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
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
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5890 := (m.poolC false [10] [12, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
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
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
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
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 63] [12] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [60] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 63] [12] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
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
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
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
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h24 h60 h64 h76 h80 h103 h108 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u12 := (R u76 Z565 76)
  have u75 := (R u108 (R u80 (R u76 Z598 76) 80) 108)
  have u74 := (R u108 (R u80 (R u76 Z604 76) 80) 108)
  have u68 := (R u108 (R u80 (R u76 Z609 76) 80) 108)
  have u92 := (R u108 (R u80 (R u76 Z610 76) 80) 108)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s39603 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3498,(R Z5815 u60 60),(R u1 Z3 1)⟩,⟨Z1138,Z4344,(R (R Z6770 u68 68) u75 75),Z1138⟩,⟨Z1962,Z5125,Z1962,Z1962⟩,⟨Z2674,Z5449,Z2674,Z2674⟩⟩,⟨⟨(R u8 Z249 8),Z3738,(R Z6012 u68 68),(R u8 Z249 8)⟩,⟨(R (R Z1356 u74 74) u92 92),Z4467,Z7137,(R (R Z1356 u74 74) u92 92)⟩,⟨(R Z2187 u74 74),Z5208,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨(R u120 Z2883 120),Z5535,(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨(R Z533 u12 12),Z4122,(R (R Z6232 u64 64) u74 74),(R Z533 u12 12)⟩,⟨(R u93 Z1529 93),Z4595,(R (R Z7704 u64 64) u92 92),(R u93 Z1529 93)⟩,⟨(R u109 Z2358 109),(R Z5290 u103 103),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3037,(R Z5626 u103 103),Z3037,Z3037⟩⟩,⟨⟨Z934,Z4219,Z6552,Z934⟩,⟨Z1782,(R Z4727 u60 60),Z1782,Z1782⟩,⟨(R u113 Z2520 113),(R Z5370 u60 60),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3293,Z5715,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3581,Z5838,(R u65 Z29 65)⟩,⟨Z1167,Z4370,(R (R Z6831 u68 68) u92 92),Z1167⟩,⟨Z1989,(R Z5145 u60 60),Z1989,Z1989⟩,⟨Z2752,(R Z5470 u60 60),Z2752,Z2752⟩⟩,⟨⟨Z293,Z3793,Z6050,Z293⟩,⟨(R (R Z1407 u75 75) u92 92),(R Z4502 u60 60),(R Z7285 u74 74),(R (R Z1407 u75 75) u92 92)⟩,⟨(R u108 Z2271 108),Z5225,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z2942,Z5557,Z2942,Z2942⟩⟩,⟨⟨Z696,Z4143,Z6366,Z696⟩,⟨(R u29 Z1566 29),(R Z4628 u103 103),Z7746,(R u29 Z1566 29)⟩,⟨(R u45 Z2396 45),Z5313,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3083,(R Z5651 u60 60),Z3083,Z3083⟩⟩,⟨⟨Z983,Z4246,Z6596,Z983⟩,⟨Z1828,Z5068,Z1828,Z1828⟩,⟨(R u113 Z2552 113),(R Z5390 u103 103),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3318,Z5733,Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z61,Z3635,Z5868,Z61⟩,⟨(R u24 (R u8 Z1209 8) 24),Z4403,(R Z6854 u68 68),(R u24 (R u8 Z1209 8) 24)⟩,⟨Z2041,Z5164,Z2041,Z2041⟩,⟨(R u120 Z2775 120),Z5489,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R Z347 u72 72),Z3825,Z6114,(R Z347 u72 72)⟩,⟨(R u29 Z1475 29),Z4527,(R Z7514 u92 92),(R u29 Z1475 29)⟩,⟨(R u45 Z2297 45),Z5247,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2985,(R Z5578 u60 60),Z2985,Z2985⟩⟩,⟨⟨(R u80 (R u76 Z815 76) 80),Z4167,Z6414,(R u80 (R u76 Z815 76) 80)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z4662 u60 60),Z7810,(R (R Z1629 u16 16) u64 64)⟩,⟨(R u80 Z2470 80),Z5330,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3175,(R Z5669 u60 60),Z3175,Z3175⟩⟩,⟨⟨(R u24 Z1002 24),Z4278,Z6664,(R u24 Z1002 24)⟩,⟨(R u108 Z1858 108),Z5086,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u49 Z2589 49),Z5411,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3351,(R Z5758 u60 60),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3682,(R (R Z5968 u68 68) u75 75),(R u65 Z126 65)⟩,⟨Z1307,(R Z4438 u103 103),(R Z6909 u74 74),Z1307⟩,⟨(R u109 Z2122 109),Z5185,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u120 Z2817 120),Z5512,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R u1 Z414 1),Z3875,Z6154,(R u1 Z414 1)⟩,⟨(R u93 Z1497 93),Z4552,(R Z7585 u92 92),(R u93 Z1497 93)⟩,⟨(R u109 Z2324 109),Z5267,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3012,(R Z5600 u103 103),Z3012,Z3012⟩⟩,⟨⟨Z903,Z4194,(R Z6504 u92 92),Z903⟩,⟨Z1730,Z4688,Z1730,Z1730⟩,⟨(R u49 Z2502 49),Z5350,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3229,Z5691,Z3229,Z3229⟩⟩,⟨⟨Z1065,Z4310,(R Z6712 u64 64),Z1065⟩,⟨Z1937,Z5104,Z1937,Z1937⟩,⟨(R (R Z2650 u56 56) u60 60),Z5432,(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩,⟨Z3454,(R Z5790 u103 103),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3506,(R Z5821 u103 103),(R u1 Z16 1)⟩,⟨(R Z1144 u88 88),Z4350,(R Z6798 u68 68),(R Z1144 u88 88)⟩,⟨Z1968,Z5131,Z1968,Z1968⟩,⟨(R u49 Z2688 49),Z5454,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u8 Z260 8),Z3758,(R Z6020 u68 68),(R u8 Z260 8)⟩,⟨Z1360,Z4476,Z7165,Z1360⟩,⟨Z2205,Z5212,Z2205,Z2205⟩,⟨(R u120 (R Z2890 u88 88) 120),Z5540,(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4127,(R Z6264 u75 75),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1533 93),Z4603,(R (R Z7722 u64 64) u92 92),(R u93 Z1533 93)⟩,⟨(R u109 Z2363 109),Z5296,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3043,(R Z5631 u103 103),Z3043,Z3043⟩⟩,⟨⟨Z960,(R Z4224 u103 103),(R Z6565 u64 64),Z960⟩,⟨Z1789,Z4732,Z1789,Z1789⟩,⟨(R u49 Z2524 49),Z5375,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u120 Z3298 120),Z5719,(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3591,Z5846,(R u65 Z34 65)⟩,⟨Z1193,Z4379,(R Z6839 u68 68),Z1193⟩,⟨Z1998,(R Z5149 u103 103),Z1998,Z1998⟩,⟨(R Z2758 u56 56),Z5474,(R Z2758 u56 56),(R Z2758 u56 56)⟩⟩,⟨⟨(R Z297 u72 72),Z3799,Z6064,(R Z297 u72 72)⟩,⟨(R (R Z1411 u75 75) u92 92),Z4510,(R (R (R Z7352 u64 64) u75 75) u92 92),(R (R Z1411 u75 75) u92 92)⟩,⟨(R u108 (R u76 Z2277 76) 108),Z5229,(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,⟨Z2963,(R Z5561 u103 103),Z2963,Z2963⟩⟩,⟨⟨(R Z745 u16 16),Z4148,Z6380,(R Z745 u16 16)⟩,⟨(R u93 Z1580 93),(R (R Z4640 u60 60) u103 103),(R Z7767 u64 64),(R u93 Z1580 93)⟩,⟨(R u109 Z2420 109),Z5317,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u108 Z3090 108),(R Z5655 u103 103),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨Z989,Z4251,Z6606,Z989⟩,⟨Z1837,Z5073,Z1837,Z1837⟩,⟨(R u113 Z2556 113),(R Z5395 u103 103),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3323,Z5738,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),Z3645,(R Z5890 u75 75),(R (R Z87 u68 68) u74 74)⟩,⟨(R u24 (R u8 Z1218 8) 24),(R Z4412 u60 60),(R Z6860 u68 68),(R u24 (R u8 Z1218 8) 24)⟩,⟨(R u120 Z2068 120),(R (R Z5169 u60 60) u103 103),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨Z2779,Z5494,Z2779,Z2779⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3848,(R Z6126 u92 92),(R (R Z351 u72 72) u103 103)⟩,⟨(R u93 Z1485 93),Z4532,Z7531,(R u93 Z1485 93)⟩,⟨(R u45 Z2312 45),Z5253,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2989,(R Z5585 u60 60),Z2989,Z2989⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z4172,Z6426,(R u80 (R Z827 u72 72) 80)⟩,⟨Z1659,Z4667,(R Z7842 u64 64),Z1659⟩,⟨(R u80 Z2477 80),Z5335,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨(R Z3181 u64 64),Z5673,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u24 Z1006 24),(R Z4284 u103 103),Z6680,(R u24 Z1006 24)⟩,⟨(R u45 Z1873 45),Z5090,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2603 113),Z5418,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3395,(R Z5763 u103 103),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3708,(R Z5980 u68 68),(R Z165 u12 12)⟩,⟨Z1317,Z4445,(R Z7000 u64 64),Z1317⟩,⟨Z2144,Z5192,Z2144,Z2144⟩,⟨Z2828,(R Z5518 u60 60),Z2828,Z2828⟩⟩,⟨⟨Z466,Z3879,(R Z6168 u64 64),Z466⟩,⟨(R u29 Z1501 29),Z4568,Z7599,(R u29 Z1501 29)⟩,⟨Z2329,(R Z5274 u60 60),Z2329,Z2329⟩,⟨Z3018,(R Z5605 u60 60),Z3018,Z3018⟩⟩,⟨⟨Z920,Z4198,(R Z6520 u92 92),Z920⟩,⟨Z1736,(R Z4699 u60 60),Z1736,Z1736⟩,⟨(R u113 Z2508 113),(R Z5355 u103 103),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3237,Z5697,Z3237,Z3237⟩⟩,⟨⟨(R u93 Z1082 93),Z4318,(R Z6728 u68 68),(R u93 Z1082 93)⟩,⟨Z1945,Z5109,Z1945,Z1945⟩,⟨(R (R Z2654 u56 56) u60 60),Z5436,(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩,⟨Z3460,Z5797,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3525,(R Z5826 u103 103),(R u65 Z21 65)⟩,⟨Z1148,(R Z4358 u60 60),(R (R Z6807 u68 68) u92 92),Z1148⟩,⟨Z1973,Z5136,Z1973,Z1973⟩,⟨(R u113 Z2713 113),Z5458,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z265,Z3763,(R (R Z6028 u64 64) u68 68),Z265⟩,⟨Z1370,Z4487,(R Z7248 u74 74),Z1370⟩,⟨(R Z2212 u44 44),Z5216,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u49 Z2895 49),Z5545,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4132,(R Z6280 u75 75),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1552,(R Z4612 u60 60),Z7733,Z1552⟩,⟨Z2382,Z5301,Z2382,Z2382⟩,⟨Z3047,Z5638,Z3047,Z3047⟩⟩,⟨⟨Z969,Z4231,Z6570,Z969⟩,⟨Z1815,Z5060,Z1815,Z1815⟩,⟨(R u49 Z2528 49),Z5381,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3302,Z5724,Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3614,(R Z5854 u60 60),(R u1 Z38 1)⟩,⟨(R Z1198 u88 88),(R Z4390 u103 103),(R Z6845 u68 68),(R Z1198 u88 88)⟩,⟨Z2003,Z5155,Z2003,Z2003⟩,⟨(R u120 Z2764 120),Z5479,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u8 Z302 8),Z3813,Z6080,(R u8 Z302 8)⟩,⟨Z1418,Z4516,(R (R Z7376 u64 64) u75 75),Z1418⟩,⟨(R u108 (R u76 Z2281 76) 108),Z5234,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨Z2973,Z5567,Z2973,Z2973⟩⟩,⟨⟨Z750,Z4156,Z6392,Z750⟩,⟨(R u93 Z1590 93),(R Z4647 u103 103),Z7774,(R u93 Z1590 93)⟩,⟨Z2435,Z5321,Z2435,Z2435⟩,⟨Z3105,(R Z5660 u60 60),Z3105,Z3105⟩⟩,⟨⟨(R u24 Z994 24),Z4258,Z6614,(R u24 Z994 24)⟩,⟨Z1845,Z5077,Z1845,Z1845⟩,⟨Z2575,Z5401,Z2575,Z2575⟩,⟨Z3328,(R Z5744 u60 60),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3663,Z5946,(R u1 Z91 1)⟩,⟨Z1278,Z4416,(R Z6872 u68 68),Z1278⟩,⟨Z2083,(R Z5175 u60 60),Z2083,Z2083⟩,⟨Z2801,(R Z5500 u60 60),Z2801,Z2801⟩⟩,⟨⟨(R u24 (R u8 Z363 8) 24),Z3855,Z6134,(R u24 (R u8 Z363 8) 24)⟩,⟨(R u93 Z1489 93),(R Z4541 u60 60),Z7543,(R u93 Z1489 93)⟩,⟨(R u109 Z2316 109),Z5258,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2993,Z5589,Z2993,Z2993⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4180 u60 60),Z6436,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z4672,(R Z7848 u64 64),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2490 49),Z5340,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3198,Z5678,Z3198,Z3198⟩⟩,⟨⟨Z1019,Z4294,Z6684,Z1019⟩,⟨(R u109 Z1905 109),Z5095,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2613 113),(R Z5423 u103 103),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3422,(R Z5771 u60 60),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3716,(R Z5992 u68 68),(R u1 Z206 1)⟩,⟨Z1327,Z4450,(R Z7015 u64 64),Z1327⟩,⟨(R Z2157 u44 44),Z5196,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u120 Z2868 120),Z5522,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z479,Z3883,(R (R Z6192 u74 74) u92 92),Z479⟩,⟨(R u29 Z1505 29),(R Z4579 u60 60),Z7625,(R u29 Z1505 29)⟩,⟨(R u45 Z2333 45),Z5280,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3023 u60 60),Z5612,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z924,Z4203,Z6533,Z924⟩,⟨Z1759,Z4704,Z1759,Z1759⟩,⟨(R u113 Z2512 113),(R Z5360 u60 60),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3257,(R Z5705 u60 60),Z3257,Z3257⟩⟩,⟨⟨Z1095,Z4326,(R Z6740 u68 68),Z1095⟩,⟨Z1949,Z5114,Z1949,Z1949⟩,⟨Z2662,Z5441,Z2662,Z2662⟩,⟨Z3465,Z5802,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3564,(R Z5831 u103 103),(R u65 Z25 65)⟩,⟨(R u24 Z1155 24),Z4364,(R Z6816 u68 68),(R u24 Z1155 24)⟩,⟨Z1978,(R Z5140 u103 103),Z1978,Z1978⟩,⟨Z2731,Z5463,Z2731,Z2731⟩⟩,⟨⟨Z283,Z3769,(R Z6036 u74 74),Z283⟩,⟨Z1383,Z4494,(R Z7257 u74 74),Z1383⟩,⟨(R u108 Z2223 108),Z5221,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u113 Z2928 113),Z5552,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z671,Z4137,Z6352,Z671⟩,⟨(R u29 Z1556 29),Z4619,(R Z7740 u64 64),(R u29 Z1556 29)⟩,⟨(R u45 Z2386 45),Z5306,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3051,(R Z5644 u60 60),Z3051,Z3051⟩⟩,⟨⟨Z979,Z4236,Z6584,Z979⟩,⟨Z1821,Z5064,Z1821,Z1821⟩,⟨(R u49 Z2532 49),Z5385,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R u120 Z3308 120),(R (R Z5729 u60 60) u103 103),(R u120 Z3308 120),(R u120 Z3308 120)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3619,(R Z5861 u60 60),(R u1 Z42 1)⟩,⟨(R u24 Z1203 24),Z4399,(R Z6850 u68 68),(R u24 Z1203 24)⟩,⟨(R u8 Z2034 8),Z5159,(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨(R u120 Z2771 120),(R Z5483 u103 103),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R u8 Z310 8),Z3820,Z6092,(R u8 Z310 8)⟩,⟨(R u29 Z1468 29),(R Z4522 u103 103),(R Z7490 u92 92),(R u29 Z1468 29)⟩,⟨(R u108 (R u76 Z2286 76) 108),Z5242,(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,⟨Z2979,Z5572,Z2979,Z2979⟩⟩,⟨⟨(R u80 Z806 80),Z4162,(R Z6399 u64 64),(R u80 Z806 80)⟩,⟨(R u93 Z1594 93),Z4652,(R Z7786 u64 64),(R u93 Z1594 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z5326,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z5664 u103 103),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z998,Z4268,(R Z6626 u64 64),Z998⟩,⟨Z1850,Z5081,Z1850,Z1850⟩,⟨(R u49 Z2579 49),Z5406,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3335,(R Z5751 u60 60),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3672,(R Z5960 u68 68),(R u1 Z101 1)⟩,⟨(R u93 Z1292 93),Z4424,Z6888,(R u93 Z1292 93)⟩,⟨(R u109 Z2110 109),(R Z5180 u60 60),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2808 u56 56),(R Z5507 u60 60),(R Z2808 u56 56),(R Z2808 u56 56)⟩⟩,⟨⟨(R u24 (R u8 Z372 8) 24),Z3866,Z6146,(R u24 (R u8 Z372 8) 24)⟩,⟨(R u93 Z1493 93),Z4546,Z7559,(R u93 Z1493 93)⟩,⟨(R u109 Z2320 109),Z5262,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z2997,Z5596,Z2997,Z2997⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4187,(R Z6448 u64 64),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z4683 u60 60),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2496 49),Z5345,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3208,(R Z5685 u103 103),Z3208,Z3208⟩⟩,⟨⟨(R (R (R Z1040 u68 68) u88 88) u92 92),Z4305,(R Z6700 u64 64),(R (R (R Z1040 u68 68) u88 88) u92 92)⟩,⟨Z1924,Z5100,Z1924,Z1924⟩,⟨(R u113 Z2617 113),(R Z5428 u60 60),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3428,Z5782,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3724,(R Z6000 u68 68),(R u65 Z232 65)⟩,⟨Z1342,(R Z4458 u60 60),(R Z7106 u64 64),Z1342⟩,⟨(R u108 Z2165 108),Z5202,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u120 Z2874 120),(R Z5529 u60 60),(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨Z525,Z3914,(R Z6212 u74 74),Z525⟩,⟨(R u29 Z1509 29),Z4588,(R Z7691 u92 92),(R u29 Z1509 29)⟩,⟨(R u45 Z2337 45),(R Z5285 u103 103),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3031,Z5619,Z3031,Z3031⟩⟩,⟨⟨Z929,Z4211,Z6538,Z929⟩,⟨Z1763,(R Z4722 u60 60),Z1763,Z1763⟩,⟨(R u113 Z2516 113),(R Z5365 u103 103),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3261,(R Z5709 u103 103),Z3261,Z3261⟩⟩,⟨⟨(R u24 Z1107 24),Z4336,(R (R Z6756 u68 68) u74 74),(R u24 Z1107 24)⟩,⟨Z1956,(R Z5119 u103 103),Z1956,Z1956⟩,⟨Z2669,Z5445,Z2669,Z2669⟩,⟨Z3491,(R Z5808 u60 60),Z3491,Z3491⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3500,Z5816,(R u1 Z6 1)⟩,⟨Z1140,Z4345,(R (R Z6773 u68 68) u75 75),Z1140⟩,⟨Z1963,Z5126,Z1963,Z1963⟩,⟨Z2678,(R Z5451 u60 60),Z2678,Z2678⟩⟩,⟨⟨(R u8 Z250 8),Z3739,(R Z6014 u68 68),(R u8 Z250 8)⟩,⟨(R (R Z1357 u74 74) u92 92),Z4468,Z7146,(R (R Z1357 u74 74) u92 92)⟩,⟨Z2189,Z5209,Z2189,Z2189⟩,⟨(R u120 Z2887 120),Z5536,(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨(R Z534 u12 12),Z4123,(R (R Z6252 u75 75) u92 92),(R Z534 u12 12)⟩,⟨(R u93 Z1530 93),Z4596,(R Z7706 u92 92),(R u93 Z1530 93)⟩,⟨(R u109 Z2360 109),(R Z5291 u103 103),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3038,(R Z5627 u103 103),Z3038,Z3038⟩⟩,⟨⟨Z936,Z4220,Z6556,Z936⟩,⟨Z1783,(R Z4728 u60 60),Z1783,Z1783⟩,⟨(R u113 Z2521 113),Z5371,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3294,Z5716,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3582,(R Z5840 u60 60),(R u65 Z30 65)⟩,⟨Z1186,Z4372,(R (R Z6833 u68 68) u92 92),Z1186⟩,⟨Z1993,Z5146,Z1993,Z1993⟩,⟨Z2754,Z5471,Z2754,Z2754⟩⟩,⟨⟨(R Z294 u72 72),Z3794,(R Z6058 u92 92),(R Z294 u72 72)⟩,⟨(R Z1408 u92 92),(R Z4504 u60 60),(R (R Z7291 u64 64) u74 74),(R Z1408 u92 92)⟩,⟨(R u108 (R u76 Z2272 76) 108),Z5226,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨Z2946,Z5558,Z2946,Z2946⟩⟩,⟨⟨(R u80 Z712 80),Z4144,Z6368,(R u80 Z712 80)⟩,⟨(R u29 Z1567 29),(R Z4631 u103 103),(R Z7747 u64 64),(R u29 Z1567 29)⟩,⟨(R u45 Z2397 45),Z5314,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨(R u108 Z3084 108),Z5652,(R u108 Z3084 108),(R u108 Z3084 108)⟩⟩,⟨⟨Z985,Z4247,(R Z6598 u64 64),Z985⟩,⟨Z1830,(R Z5070 u60 60),Z1830,Z1830⟩,⟨(R u113 Z2553 113),(R Z5391 u103 103),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3319,(R Z5735 u60 60),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3639,(R Z5872 u60 60),(R u65 Z67 65)⟩,⟨(R u24 Z1212 24),Z4404,(R (R Z6855 u64 64) u68 68),(R u24 Z1212 24)⟩,⟨(R u8 Z2043 8),(R Z5165 u103 103),(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R u120 Z2776 120),(R Z5491 u60 60),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3830,Z6116,(R (R Z348 u72 72) u103 103)⟩,⟨(R u29 Z1476 29),Z4528,(R Z7516 u92 92),(R u29 Z1476 29)⟩,⟨(R u45 Z2299 45),Z5248,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2986,Z5579,Z2986,Z2986⟩⟩,⟨⟨(R u80 (R u76 Z816 76) 80),Z4168,Z6416,(R u80 (R u76 Z816 76) 80)⟩,⟨(R u80 Z1642 80),(R Z4663 u60 60),(R Z7816 u64 64),(R u80 Z1642 80)⟩,⟨(R u80 Z2471 80),Z5331,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3176,Z5670,Z3176,Z3176⟩⟩,⟨⟨Z1003,Z4280,Z6668,Z1003⟩,⟨(R u108 Z1861 108),Z5087,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u49 Z2590 49),(R Z5415 u60 60),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3352,Z5759,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3684,(R Z5974 u68 68),(R u65 Z127 65)⟩,⟨Z1310,(R Z4440 u103 103),Z6951,Z1310⟩,⟨(R u109 Z2128 109),Z5186,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u120 Z2818 120),(R Z5513 u103 103),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R u1 Z415 1),Z3876,Z6156,(R u1 Z415 1)⟩,⟨(R u93 Z1498 93),Z4556,(R (R Z7587 u64 64) u92 92),(R u93 Z1498 93)⟩,⟨(R u109 Z2325 109),Z5268,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3015,Z5601,Z3015,Z3015⟩⟩,⟨⟨Z906,Z4195,(R Z6510 u92 92),Z906⟩,⟨Z1731,Z4691,Z1731,Z1731⟩,⟨(R u49 Z2505 49),Z5351,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3232 u64 64),Z5692,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u93 Z1070 93),Z4312,(R Z6713 u68 68),(R u93 Z1070 93)⟩,⟨Z1940,Z5105,Z1940,Z1940⟩,⟨(R Z2651 u56 56),Z5433,(R Z2651 u56 56),(R Z2651 u56 56)⟩,⟨Z3455,(R (R Z5793 u60 60) u103 103),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3519,(R Z5822 u103 103),(R u1 Z18 1)⟩,⟨(R Z1145 u88 88),Z4351,(R Z6800 u68 68),(R Z1145 u88 88)⟩,⟨Z1969,Z5132,Z1969,Z1969⟩,⟨(R u49 Z2693 49),Z5455,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u8 Z261 8),Z3759,(R Z6022 u68 68),(R u8 Z261 8)⟩,⟨Z1364,Z4478,(R Z7207 u74 74),Z1364⟩,⟨Z2209,Z5213,Z2209,Z2209⟩,⟨(R u120 (R Z2891 u88 88) 120),Z5541,(R u120 (R Z2891 u88 88) 120),(R u120 (R Z2891 u88 88) 120)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4128,(R Z6272 u75 75),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1534 93),Z4604,(R Z7725 u92 92),(R u93 Z1534 93)⟩,⟨(R u109 Z2364 109),Z5297,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3044,Z5633,Z3044,Z3044⟩⟩,⟨⟨Z962,Z4226,(R Z6566 u64 64),Z962⟩,⟨(R Z1812 u103 103),Z5057,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2525 49),Z5377,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R u120 Z3299 120),Z5720,(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩⟩,⟨⟨⟨Z35,Z3595,(R Z5850 u60 60),Z35⟩,⟨(R Z1195 u88 88),Z4380,(R Z6840 u68 68),(R Z1195 u88 88)⟩,⟨Z1999,Z5150,Z1999,Z1999⟩,⟨(R Z2760 u56 56),Z5475,(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨Z298,Z3800,Z6066,Z298⟩,⟨(R Z1412 u75 75),Z4512,(R Z7353 u75 75),(R Z1412 u75 75)⟩,⟨(R u108 (R u76 Z2278 76) 108),Z5230,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨Z2964,(R (R Z5563 u60 60) u103 103),Z2964,Z2964⟩⟩,⟨⟨(R Z746 u16 16),Z4151,Z6384,(R Z746 u16 16)⟩,⟨(R u93 Z1581 93),(R Z4642 u103 103),Z7770,(R u93 Z1581 93)⟩,⟨(R u109 Z2421 109),Z5318,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u108 Z3092 108),Z5656,(R u108 Z3092 108),(R u108 Z3092 108)⟩⟩,⟨⟨(R u24 Z990 24),Z4252,Z6608,(R u24 Z990 24)⟩,⟨(R Z1840 u44 44),Z5074,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u113 Z2557 113),(R Z5396 u103 103),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3325,(R Z5740 u60 60),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z88,Z3649,Z5902,Z88⟩,⟨(R (R u24 Z1223 24) u56 56),Z4413,(R Z6861 u68 68),(R (R u24 Z1223 24) u56 56)⟩,⟨(R u120 Z2070 120),(R Z5170 u103 103),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨Z2780,(R Z5496 u60 60),Z2780,Z2780⟩⟩,⟨⟨(R Z352 u103 103),Z3850,(R Z6128 u92 92),(R Z352 u103 103)⟩,⟨(R u93 Z1486 93),Z4534,Z7540,(R u93 Z1486 93)⟩,⟨(R u109 Z2313 109),(R Z5255 u60 60),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2990,Z5586,Z2990,Z2990⟩⟩,⟨⟨Z830,(R Z4177 u60 60),Z6428,Z830⟩,⟨(R u49 (R u1 Z1669 1) 49),Z4668,Z7844,(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u108 Z2478 108),(R Z5337 u60 60),(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨(R Z3182 u64 64),Z5674,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u24 Z1007 24),Z4288,Z6681,(R u24 Z1007 24)⟩,⟨(R u45 Z1885 45),Z5091,(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R u113 Z2604 113),Z5419,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3413,(R (R Z5765 u60 60) u103 103),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3710,(R (R Z5986 u68 68) u92 92),(R u1 Z195 1)⟩,⟨Z1321,Z4446,Z7010,Z1321⟩,⟨Z2145,Z5193,Z2145,Z2145⟩,⟨Z2831,Z5519,Z2831,Z2831⟩⟩,⟨⟨Z469,Z3880,(R (R Z6172 u74 74) u75 75),Z469⟩,⟨(R u29 Z1502 29),Z4572,Z7609,(R u29 Z1502 29)⟩,⟨(R u45 Z2330 45),(R Z5277 u103 103),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3019,Z5606,Z3019,Z3019⟩⟩,⟨⟨Z921,Z4199,(R Z6524 u92 92),Z921⟩,⟨Z1749,(R Z4700 u60 60),Z1749,Z1749⟩,⟨(R u113 Z2509 113),Z5356,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3242,(R Z5699 u60 60),Z3242,Z3242⟩⟩,⟨⟨(R u93 Z1083 93),Z4320,(R (R Z6730 u64 64) u68 68),(R u93 Z1083 93)⟩,⟨Z1946,Z5110,Z1946,Z1946⟩,⟨(R u120 Z2659 120),Z5437,(R u120 Z2659 120),(R u120 Z2659 120)⟩,⟨Z3462,(R Z5799 u60 60),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3547,(R Z5827 u103 103),(R u65 Z22 65)⟩,⟨(R u24 Z1151 24),(R Z4360 u60 60),(R Z6809 u68 68),(R u24 Z1151 24)⟩,⟨Z1974,Z5137,Z1974,Z1974⟩,⟨(R u113 Z2719 113),Z5459,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z267,Z3764,Z6030,Z267⟩,⟨Z1376,Z4488,(R Z7249 u74 74),Z1376⟩,⟨Z2215,Z5217,Z2215,Z2215⟩,⟨(R u49 Z2901 49),Z5546,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4134,(R Z6286 u75 75),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1553,Z4615,Z7735,Z1553⟩,⟨(R u45 Z2383 45),Z5302,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3048,(R Z5640 u60 60),Z3048,Z3048⟩⟩,⟨⟨Z970,Z4232,Z6572,Z970⟩,⟨(R Z1817 u103 103),Z5061,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2529 49),(R Z5382 u103 103),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3303,(R Z5725 u103 103),Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3615,Z5855,(R u1 Z39 1)⟩,⟨(R Z1199 u88 88),(R Z4392 u103 103),(R Z6846 u68 68),(R Z1199 u88 88)⟩,⟨Z2030,Z5156,Z2030,Z2030⟩,⟨Z2768,Z5480,Z2768,Z2768⟩⟩,⟨⟨(R u8 Z305 8),Z3816,Z6084,(R u8 Z305 8)⟩,⟨Z1424,Z4518,(R (R Z7387 u64 64) u75 75),Z1424⟩,⟨(R u108 Z2282 108),Z5235,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z2975,(R Z5569 u60 60),Z2975,Z2975⟩⟩,⟨⟨(R u80 Z759 80),(R Z4159 u103 103),Z6396,(R u80 Z759 80)⟩,⟨(R u93 Z1591 93),(R Z4648 u103 103),(R Z7775 u64 64),(R u93 Z1591 93)⟩,⟨(R (R Z2456 u44 44) u64 64),Z5322,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z5661,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u24 Z995 24),Z4260,Z6616,(R u24 Z995 24)⟩,⟨(R u108 Z1846 108),Z5078,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u49 Z2576 49),Z5402,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3330,Z5745,Z3330,Z3330⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3665,(R Z5954 u68 68),(R u1 Z92 1)⟩,⟨(R u93 Z1281 93),Z4418,(R (R Z6873 u64 64) u68 68),(R u93 Z1281 93)⟩,⟨(R u45 Z2084 45),Z5176,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2802,Z5501,Z2802,Z2802⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),Z3856,Z6136,(R u24 (R u8 Z365 8) 24)⟩,⟨(R u93 Z1490 93),(R Z4542 u60 60),Z7544,(R u93 Z1490 93)⟩,⟨(R u109 Z2317 109),Z5259,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z2994,Z5592,Z2994,Z2994⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4183,Z6440,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z4675,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2491 49),Z5341,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3205,Z5679,Z3205,Z3205⟩⟩,⟨⟨(R (R (R Z1036 u68 68) u88 88) u92 92),Z4295,(R Z6688 u64 64),(R (R (R Z1036 u68 68) u88 88) u92 92)⟩,⟨(R u109 Z1906 109),Z5096,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2614 113),Z5424,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3424,(R Z5776 u60 60),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3718,(R Z5994 u68 68),(R u1 Z207 1)⟩,⟨Z1329,Z4451,Z7029,Z1329⟩,⟨(R Z2158 u44 44),Z5197,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u120 Z2869 120),(R Z5524 u103 103),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R Z481 u12 12),Z3884,(R Z6194 u74 74),(R Z481 u12 12)⟩,⟨(R u29 Z1506 29),(R Z4580 u60 60),(R Z7631 u64 64),(R u29 Z1506 29)⟩,⟨(R u45 Z2334 45),(R Z5282 u60 60),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3026,(R Z5614 u60 60),Z3026,Z3026⟩⟩,⟨⟨Z925,Z4204,Z6534,Z925⟩,⟨Z1760,Z4706,Z1760,Z1760⟩,⟨(R u113 Z2513 113),Z5361,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3258,(R Z5706 u60 60),Z3258,Z3258⟩⟩,⟨⟨(R u24 Z1096 24),Z4328,(R (R Z6747 u64 64) u68 68),(R u24 Z1096 24)⟩,⟨Z1950,Z5115,Z1950,Z1950⟩,⟨Z2663,Z5442,Z2663,Z2663⟩,⟨Z3467,(R Z5804 u60 60),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3566,(R (R Z5835 u60 60) u103 103),(R u65 Z26 65)⟩,⟨(R u24 Z1158 24),Z4366,(R (R Z6817 u64 64) u68 68),(R u24 Z1158 24)⟩,⟨Z1983,Z5141,Z1983,Z1983⟩,⟨Z2734,(R Z5465 u103 103),Z2734,Z2734⟩⟩,⟨⟨Z290,Z3771,(R Z6038 u75 75),Z290⟩,⟨Z1386,Z4495,(R Z7259 u74 74),Z1386⟩,⟨(R Z2241 u75 75),Z5222,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨(R u113 Z2933 113),Z5553,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z693 u16 16),Z4139,(R Z6360 u92 92),(R Z693 u16 16)⟩,⟨(R u29 Z1557 29),Z4620,Z7742,(R u29 Z1557 29)⟩,⟨(R u45 Z2393 45),(R Z5310 u60 60),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3079,Z5645,Z3079,Z3079⟩⟩,⟨⟨Z980,(R Z4242 u60 60),Z6586,Z980⟩,⟨Z1822,(R Z5065 u103 103),Z1822,Z1822⟩,⟨(R u113 Z2549 113),(R Z5387 u60 60),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R u120 Z3310 120),(R Z5730 u103 103),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3620,Z5862,(R u1 Z43 1)⟩,⟨(R u24 (R u8 Z1204 8) 24),Z4400,(R Z6851 u68 68),(R u24 (R u8 Z1204 8) 24)⟩,⟨Z2035,Z5160,Z2035,Z2035⟩,⟨(R u120 Z2772 120),(R (R Z5485 u60 60) u103 103),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z320,Z3821,Z6096,Z320⟩,⟨(R u29 Z1471 29),(R Z4523 u103 103),Z7493,(R u29 Z1471 29)⟩,⟨(R u108 (R u76 Z2287 76) 108),(R Z5244 u60 60),(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨Z2982,(R Z5574 u60 60),Z2982,Z2982⟩⟩,⟨⟨(R u80 Z807 80),Z4163,(R Z6400 u64 64),(R u80 Z807 80)⟩,⟨(R u93 Z1595 93),Z4654,Z7789,(R u93 Z1595 93)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),Z5327,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z5665,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z999,Z4270,(R Z6628 u64 64),Z999⟩,⟨(R u108 Z1852 108),Z5082,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u49 Z2586 49),Z5407,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3337,Z5752,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3675,(R (R Z5962 u68 68) u74 74),(R u1 Z102 1)⟩,⟨(R u93 Z1293 93),Z4426,Z6893,(R u93 Z1293 93)⟩,⟨(R u109 Z2115 109),Z5181,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2809 u56 56),Z5508,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z3868,Z6148,(R (R u8 Z375 8) u16 16)⟩,⟨(R u93 Z1494 93),Z4547,(R Z7579 u92 92),(R u93 Z1494 93)⟩,⟨(R u109 Z2321 109),Z5263,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z2998,Z5597,Z2998,Z2998⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4188,(R Z6494 u92 92),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1712,(R Z4684 u60 60),Z1712,Z1712⟩,⟨(R u49 Z2497 49),Z5346,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3209,(R Z5686 u103 103),Z3209,Z3209⟩⟩,⟨⟨(R (R (R Z1041 u68 68) u88 88) u92 92),Z4306,Z6704,(R (R (R Z1041 u68 68) u88 88) u92 92)⟩,⟨Z1930,Z5101,Z1930,Z1930⟩,⟨Z2626,Z5429,Z2626,Z2626⟩,⟨Z3430,(R Z5786 u60 60),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3733,(R Z6006 u68 68),(R u65 Z233 65)⟩,⟨Z1351,Z4462,(R Z7120 u92 92),Z1351⟩,⟨(R u108 Z2173 108),Z5203,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u120 Z2877 120),Z5530,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z530,Z3922,(R Z6216 u74 74),Z530⟩,⟨(R u29 Z1510 29),(R Z4591 u103 103),(R (R Z7696 u64 64) u92 92),(R u29 Z1510 29)⟩,⟨(R u45 Z2338 45),(R Z5286 u103 103),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3032,Z5620,Z3032,Z3032⟩⟩,⟨⟨Z931,Z4212,Z6540,Z931⟩,⟨Z1765,(R Z4723 u60 60),Z1765,Z1765⟩,⟨(R u113 Z2517 113),Z5366,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3263,Z5710,Z3263,Z3263⟩⟩,⟨⟨(R u24 Z1108 24),(R Z4340 u103 103),(R (R Z6758 u68 68) u74 74),(R u24 Z1108 24)⟩,⟨Z1957,Z5121,Z1957,Z1957⟩,⟨(R u120 Z2671 120),(R Z5446 u103 103),(R u120 Z2671 120),(R u120 Z2671 120)⟩,⟨Z3493,Z5809,Z3493,Z3493⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3503,(R Z5817 u103 103),(R u1 Z11 1)⟩,⟨(R Z1142 u88 88),Z4347,(R (R Z6795 u68 68) u92 92),(R Z1142 u88 88)⟩,⟨Z1966,Z5127,Z1966,Z1966⟩,⟨(R u49 Z2682 49),Z5452,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z256,Z3741,(R Z6016 u68 68),Z256⟩,⟨(R Z1358 u74 74),Z4469,Z7150,(R Z1358 u74 74)⟩,⟨Z2203,Z5210,Z2203,Z2203⟩,⟨(R u120 (R Z2888 u88 88) 120),Z5537,(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨(R Z536 u12 12),Z4124,(R Z6256 u75 75),(R Z536 u12 12)⟩,⟨(R u93 Z1531 93),Z4599,(R Z7709 u92 92),(R u93 Z1531 93)⟩,⟨(R u109 Z2361 109),Z5293,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3041,(R (R Z5629 u60 60) u103 103),Z3041,Z3041⟩⟩,⟨⟨Z941,(R Z4222 u103 103),Z6560,Z941⟩,⟨Z1787,Z4730,Z1787,Z1787⟩,⟨Z2522,Z5373,Z2522,Z2522⟩,⟨(R u120 Z3295 120),(R Z5717 u103 103),(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3585,(R Z5844 u60 60),(R u65 Z31 65)⟩,⟨Z1187,Z4374,(R (R Z6836 u68 68) u92 92),Z1187⟩,⟨Z1994,Z5147,Z1994,Z1994⟩,⟨(R Z2755 u56 56),Z5472,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R Z295 u72 72),Z3795,(R Z6060 u92 92),(R Z295 u72 72)⟩,⟨(R (R Z1409 u75 75) u92 92),Z4505,(R Z7312 u75 75),(R (R Z1409 u75 75) u92 92)⟩,⟨(R u108 (R u76 Z2275 76) 108),(R Z5227 u103 103),(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨Z2952,(R Z5559 u103 103),Z2952,Z2952⟩⟩,⟨⟨(R Z722 u74 74),Z4146,Z6370,(R Z722 u74 74)⟩,⟨(R u29 Z1568 29),(R Z4632 u103 103),(R Z7758 u64 64),(R u29 Z1568 29)⟩,⟨(R u45 Z2398 45),Z5315,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u108 Z3086 108),Z5653,(R u108 Z3086 108),(R u108 Z3086 108)⟩⟩,⟨⟨Z986,Z4248,(R Z6599 u64 64),Z986⟩,⟨Z1831,Z5071,Z1831,Z1831⟩,⟨(R u113 Z2554 113),(R Z5392 u103 103),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3320,Z5736,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3641,(R Z5874 u68 68),(R u65 Z68 65)⟩,⟨(R u24 (R u8 Z1213 8) 24),(R Z4409 u60 60),(R Z6857 u68 68),(R u24 (R u8 Z1213 8) 24)⟩,⟨(R u8 Z2045 8),(R Z5166 u103 103),(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2777,Z5492,Z2777,Z2777⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3842,Z6118,(R (R Z349 u72 72) u103 103)⟩,⟨(R u29 Z1483 29),Z4529,(R (R Z7521 u64 64) u92 92),(R u29 Z1483 29)⟩,⟨(R u45 Z2303 45),Z5249,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2987,Z5580,Z2987,Z2987⟩⟩,⟨⟨(R u80 Z819 80),Z4170,Z6418,(R u80 Z819 80)⟩,⟨(R u80 Z1648 80),(R Z4664 u60 60),(R Z7817 u64 64),(R u80 Z1648 80)⟩,⟨(R u108 Z2472 108),(R Z5332 u103 103),(R u108 Z2472 108),(R u108 Z2472 108)⟩,⟨(R Z3179 u64 64),Z5671,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z1004,(R Z4281 u103 103),(R Z6672 u64 64),Z1004⟩,⟨(R Z1867 u68 68),Z5088,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u49 Z2591 49),(R Z5416 u60 60),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3357,Z5760,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3697,(R Z5976 u68 68),(R u65 Z130 65)⟩,⟨Z1311,Z4443,(R Z6958 u64 64),Z1311⟩,⟨Z2133,(R Z5190 u60 60),Z2133,Z2133⟩,⟨(R u120 Z2820 120),Z5515,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R (R Z455 u74 74) u75 75),Z3877,Z6160,(R (R Z455 u74 74) u75 75)⟩,⟨(R u93 Z1499 93),(R Z4560 u103 103),Z7588,(R u93 Z1499 93)⟩,⟨(R u109 Z2326 109),Z5271,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3016,Z5602,Z3016,Z3016⟩⟩,⟨⟨Z907,Z4196,(R Z6512 u92 92),Z907⟩,⟨Z1733,Z4692,Z1733,Z1733⟩,⟨(R u113 Z2506 113),Z5352,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3234 u64 64),Z5693,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u93 Z1076 93),Z4314,(R Z6722 u68 68),(R u93 Z1076 93)⟩,⟨Z1941,(R Z5107 u103 103),Z1941,Z1941⟩,⟨(R Z2652 u60 60),Z5434,(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z3456,(R Z5794 u103 103),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3521,(R Z5823 u103 103),(R u65 Z19 65)⟩,⟨Z1146,Z4352,(R Z6803 u68 68),Z1146⟩,⟨Z1971,Z5133,Z1971,Z1971⟩,⟨(R u49 Z2700 49),(R Z5456 u103 103),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u8 Z262 8),Z3761,(R Z6024 u68 68),(R u8 Z262 8)⟩,⟨Z1368,Z4480,(R (R Z7216 u74 74) u92 92),Z1368⟩,⟨(R Z2210 u44 44),(R Z5214 u103 103),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u120 (R Z2892 u88 88) 120),Z5542,(R u120 (R Z2892 u88 88) 120),(R u120 (R Z2892 u88 88) 120)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4130,(R Z6274 u75 75),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1535 93),(R Z4610 u60 60),(R (R Z7731 u64 64) u92 92),(R u93 Z1535 93)⟩,⟨(R u109 Z2365 109),Z5298,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3045,(R Z5635 u60 60),Z3045,Z3045⟩⟩,⟨⟨Z967,Z4227,(R Z6567 u64 64),Z967⟩,⟨(R Z1813 u103 103),Z5058,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2526 49),(R Z5379 u60 60),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3300,(R Z5722 u60 60),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3596,(R Z5851 u60 60),(R u1 Z36 1)⟩,⟨(R Z1196 u88 88),Z4384,(R Z6842 u68 68),(R Z1196 u88 88)⟩,⟨Z2001,Z5152,Z2001,Z2001⟩,⟨(R u120 Z2762 120),Z5476,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R Z299 u72 72),Z3810,Z6070,(R Z299 u72 72)⟩,⟨Z1414,Z4513,(R Z7364 u75 75),Z1414⟩,⟨(R u108 Z2279 108),(R Z5232 u60 60),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z2965,(R Z5564 u103 103),Z2965,Z2965⟩⟩,⟨⟨(R Z747 u16 16),Z4152,Z6386,(R Z747 u16 16)⟩,⟨(R u93 Z1582 93),(R Z4643 u103 103),Z7771,(R u93 Z1582 93)⟩,⟨(R u109 Z2424 109),(R Z5319 u103 103),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R u108 Z3095 108),Z5657,(R u108 Z3095 108),(R u108 Z3095 108)⟩⟩,⟨⟨Z991,Z4254,Z6610,Z991⟩,⟨(R Z1843 u44 44),Z5075,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u113 Z2558 113),Z5398,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3326,Z5741,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3651,Z5918,(R u1 Z89 1)⟩,⟨Z1254,Z4414,(R (R Z6862 u64 64) u68 68),Z1254⟩,⟨(R u120 Z2073 120),(R Z5171 u103 103),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨Z2785,Z5497,Z2785,Z2785⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),Z3852,Z6130,(R u24 (R u8 Z356 8) 24)⟩,⟨(R u93 Z1487 93),Z4535,Z7541,(R u93 Z1487 93)⟩,⟨(R u109 Z2314 109),Z5256,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2991,Z5587,Z2991,Z2991⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4178 u60 60),Z6430,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z4670,Z7846,(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u108 (R u80 Z2479 80) 108),Z5338,(R u108 (R u80 Z2479 80) 108),(R u108 (R u80 Z2479 80) 108)⟩,⟨Z3183,Z5675,Z3183,Z3183⟩⟩,⟨⟨(R u24 Z1008 24),Z4292,Z6682,(R u24 Z1008 24)⟩,⟨(R u45 Z1886 45),Z5093,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u113 Z2605 113),Z5420,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3417,(R Z5767 u103 103),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3712,(R (R Z5988 u68 68) u92 92),(R u1 Z200 1)⟩,⟨Z1322,Z4447,Z7011,Z1322⟩,⟨Z2146,Z5194,Z2146,Z2146⟩,⟨(R Z2839 u103 103),Z5520,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z476,Z3881,(R Z6178 u74 74),Z476⟩,⟨(R u29 Z1503 29),(R Z4577 u60 60),(R Z7611 u64 64),(R u29 Z1503 29)⟩,⟨(R u45 Z2331 45),Z5278,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3020 u60 60),Z5607,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z922,Z4200,(R Z6528 u92 92),Z922⟩,⟨Z1755,Z4702,Z1755,Z1755⟩,⟨(R u113 Z2510 113),Z5357,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3254,Z5700,Z3254,Z3254⟩⟩,⟨⟨(R u93 Z1088 93),Z4322,(R Z6734 u68 68),(R u93 Z1088 93)⟩,⟨Z1947,(R Z5112 u60 60),Z1947,Z1947⟩,⟨(R u120 Z2660 120),Z5438,(R u120 Z2660 120),(R u120 Z2660 120)⟩,⟨Z3463,Z5800,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3555,(R (R Z5829 u60 60) u103 103),(R u65 Z23 65)⟩,⟨(R u24 Z1152 24),Z4362,(R Z6810 u68 68),(R u24 Z1152 24)⟩,⟨Z1975,Z5138,Z1975,Z1975⟩,⟨(R u113 Z2720 113),(R Z5461 u60 60),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z281,Z3765,(R Z6034 u74 74),Z281⟩,⟨Z1380,Z4491,(R Z7254 u74 74),Z1380⟩,⟨(R u108 Z2217 108),(R Z5219 u60 60),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u113 Z2921 113),(R Z5548 u60 60),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4135,(R Z6288 u75 75),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1554 29),Z4616,Z7738,(R u29 Z1554 29)⟩,⟨(R u45 Z2384 45),(R Z5304 u60 60),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3049,Z5641,Z3049,Z3049⟩⟩,⟨⟨Z971,Z4234,Z6580,Z971⟩,⟨Z1818,Z5062,Z1818,Z1818⟩,⟨(R u49 Z2530 49),Z5383,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R u120 Z3304 120),(R Z5726 u103 103),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3616,Z5856,(R u1 Z40 1)⟩,⟨Z1200,Z4394,(R (R Z6847 u64 64) u68 68),Z1200⟩,⟨Z2031,(R Z5157 u103 103),Z2031,Z2031⟩,⟨Z2769,(R Z5481 u103 103),Z2769,Z2769⟩⟩,⟨⟨(R u8 Z308 8),Z3817,Z6088,(R u8 Z308 8)⟩,⟨(R Z1434 u12 12),Z4519,(R Z7390 u75 75),(R Z1434 u12 12)⟩,⟨(R u108 (R u76 Z2283 76) 108),Z5236,(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,⟨Z2976,Z5570,Z2976,Z2976⟩⟩,⟨⟨(R Z776 u75 75),(R Z4160 u103 103),(R Z6397 u64 64),(R Z776 u75 75)⟩,⟨(R u93 Z1592 93),Z4650,Z7784,(R u93 Z1592 93)⟩,⟨(R (R Z2457 u16 16) u44 44),(R Z5324 u60 60),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z5662,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u24 Z996 24),Z4262,Z6620,(R u24 Z996 24)⟩,⟨Z1847,Z5079,Z1847,Z1847⟩,⟨(R u49 Z2577 49),Z5403,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3331,Z5746,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3668,(R Z5956 u68 68),(R u1 Z99 1)⟩,⟨(R u93 Z1286 93),Z4420,(R Z6876 u68 68),(R u93 Z1286 93)⟩,⟨(R u45 Z2089 45),Z5177,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2804,Z5502,Z2804,Z2804⟩⟩,⟨⟨(R u8 Z366 8),Z3857,Z6138,(R u8 Z366 8)⟩,⟨(R u93 Z1491 93),(R Z4543 u60 60),(R Z7545 u64 64),(R u93 Z1491 93)⟩,⟨(R u109 Z2318 109),(R Z5260 u103 103),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z2995,Z5593,Z2995,Z2995⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4184,Z6444,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z4676,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2493 49),Z5342,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3206,(R Z5682 u103 103),Z3206,Z3206⟩⟩,⟨⟨(R (R Z1037 u88 88) u92 92),Z4296,Z6692,(R (R Z1037 u88 88) u92 92)⟩,⟨(R u109 Z1917 109),Z5097,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2615 113),Z5425,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3425,(R Z5780 u60 60),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3719,(R Z5996 u68 68),(R u65 Z221 65)⟩,⟨Z1330,Z4452,Z7087,Z1330⟩,⟨(R Z2159 u44 44),Z5198,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u120 Z2871 120),Z5525,(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R Z483 u12 12),Z3885,(R Z6196 u74 74),(R Z483 u12 12)⟩,⟨(R u29 Z1507 29),Z4584,(R Z7688 u92 92),(R u29 Z1507 29)⟩,⟨(R u45 Z2335 45),Z5283,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3029,Z5615,Z3029,Z3029⟩⟩,⟨⟨Z926,Z4206,Z6535,Z926⟩,⟨Z1761,Z4707,Z1761,Z1761⟩,⟨(R u113 Z2514 113),Z5362,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3259,Z5707,Z3259,Z3259⟩⟩,⟨⟨(R u24 Z1099 24),Z4329,(R (R Z6754 u68 68) u74 74),(R u24 Z1099 24)⟩,⟨Z1951,Z5116,Z1951,Z1951⟩,⟨(R u120 Z2665 120),Z5443,(R u120 Z2665 120),(R u120 Z2665 120)⟩,⟨Z3488,Z5805,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3572,(R (R Z5836 u60 60) u103 103),(R u65 Z27 65)⟩,⟨Z1160,Z4367,(R (R Z6829 u68 68) u92 92),Z1160⟩,⟨Z1984,Z5142,Z1984,Z1984⟩,⟨Z2742,Z5467,Z2742,Z2742⟩⟩,⟨⟨Z291,Z3773,(R Z6040 u75 75),Z291⟩,⟨Z1401,Z4496,(R Z7269 u74 74),Z1401⟩,⟨(R u108 Z2269 108),Z5223,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u113 Z2934 113),Z5554,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z694 u16 16),Z4140,Z6362,(R Z694 u16 16)⟩,⟨(R u29 Z1564 29),(R Z4626 u103 103),Z7743,(R u29 Z1564 29)⟩,⟨(R u45 Z2394 45),(R Z5311 u60 60),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3080,Z5646,Z3080,Z3080⟩⟩,⟨⟨Z981,(R Z4243 u60 60),Z6588,Z981⟩,⟨Z1824,Z5066,Z1824,Z1824⟩,⟨(R u113 Z2550 113),Z5388,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3313,(R Z5731 u103 103),Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3632,(R Z5866 u60 60),(R u1 Z44 1)⟩,⟨(R u24 Z1206 24),Z4401,(R Z6852 u68 68),(R u24 Z1206 24)⟩,⟨(R u8 Z2037 8),(R Z5162 u60 60),(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨(R u120 Z2773 120),(R Z5486 u103 103),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z340,Z3823,(R Z6100 u64 64),Z340⟩,⟨(R u29 Z1472 29),(R Z4524 u103 103),Z7495,(R u29 Z1472 29)⟩,⟨(R u108 (R u76 Z2288 76) 108),Z5245,(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,⟨Z2983,Z5575,Z2983,Z2983⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4164,(R Z6408 u92 92),(R u80 (R u76 Z809 76) 80)⟩,⟨Z1606,Z4655,(R Z7795 u64 64),Z1606⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),Z5328,(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z5666,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u24 Z1000 24),Z4272,Z6656,(R u24 Z1000 24)⟩,⟨(R u108 Z1855 108),Z5083,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u49 Z2587 49),(R Z5409 u60 60),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3339,(R Z5753 u103 103),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3677,(R (R Z5964 u68 68) u74 74),(R u1 Z103 1)⟩,⟨(R u93 Z1299 93),Z4428,(R Z6900 u64 64),(R u93 Z1299 93)⟩,⟨(R u109 Z2116 109),Z5182,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2810 u56 56),Z5509,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z406,Z3873,Z6150,Z406⟩,⟨(R u93 Z1495 93),Z4548,(R Z7580 u92 92),(R u93 Z1495 93)⟩,⟨(R u109 Z2322 109),(R Z5265 u60 60),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2999,Z5598,Z2999,Z2999⟩⟩,⟨⟨Z883,Z4190,(R Z6496 u92 92),Z883⟩,⟨Z1723,Z4686,Z1723,Z1723⟩,⟨(R u49 Z2499 49),Z5347,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3211,Z5688,Z3211,Z3211⟩⟩,⟨⟨Z1042,Z4308,(R Z6706 u64 64),Z1042⟩,⟨Z1934,Z5102,Z1934,Z1934⟩,⟨Z2628,Z5430,Z2628,Z2628⟩,⟨Z3451,(R Z5787 u60 60),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z244,Z3735,(R Z6008 u68 68),Z244⟩,⟨(R (R Z1354 u74 74) u92 92),Z4465,Z7129,(R (R Z1354 u74 74) u92 92)⟩,⟨(R u108 Z2174 108),(R Z5205 u60 60),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u120 Z2878 120),Z5533,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z531,Z3923,(R Z6224 u74 74),Z531⟩,⟨(R u93 Z1527 93),(R Z4592 u103 103),(R Z7697 u92 92),(R u93 Z1527 93)⟩,⟨(R u45 Z2339 45),(R Z5287 u103 103),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3034,(R Z5622 u60 60),Z3034,Z3034⟩⟩,⟨⟨Z932,Z4216,Z6548,Z932⟩,⟨Z1770,(R Z4724 u60 60),Z1770,Z1770⟩,⟨(R u113 Z2518 113),Z5367,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3291,Z5712,Z3291,Z3291⟩⟩,⟨⟨(R u24 Z1111 24),Z4342,(R (R (R Z6763 u64 64) u68 68) u74 74),(R u24 Z1111 24)⟩,⟨Z1960,Z5122,Z1960,Z1960⟩,⟨(R u120 Z2672 120),Z5447,(R u120 Z2672 120),(R u120 Z2672 120)⟩,⟨Z3495,Z5810,Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3505,(R (R Z5820 u60 60) u103 103),(R u1 Z15 1)⟩,⟨(R Z1143 u88 88),Z4348,(R Z6797 u68 68),(R Z1143 u88 88)⟩,⟨Z1967,Z5128,Z1967,Z1967⟩,⟨(R u49 Z2687 49),Z5453,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u8 Z258 8),Z3756,(R Z6018 u68 68),(R u8 Z258 8)⟩,⟨(R (R Z1359 u74 74) u92 92),Z4472,(R Z7151 u64 64),(R (R Z1359 u74 74) u92 92)⟩,⟨Z2204,Z5211,Z2204,Z2204⟩,⟨(R u120 (R Z2889 u88 88) 120),(R Z5539 u60 60),(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨Z618,Z4126,(R Z6260 u75 75),Z618⟩,⟨(R u93 Z1532 93),Z4602,(R (R Z7711 u64 64) u92 92),(R u93 Z1532 93)⟩,⟨(R u109 Z2362 109),(R Z5295 u60 60),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3042,(R Z5630 u103 103),Z3042,Z3042⟩⟩,⟨⟨Z959,(R Z4223 u103 103),Z6564,Z959⟩,⟨Z1788,Z4731,Z1788,Z1788⟩,⟨(R u49 Z2523 49),(R Z5374 u103 103),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3297,Z5718,Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3589,Z5845,(R u65 Z32 65)⟩,⟨Z1190,Z4377,(R (R (R Z6838 u64 64) u68 68) u92 92),Z1190⟩,⟨Z1996,Z5148,Z1996,Z1996⟩,⟨(R Z2757 u56 56),(R Z5473 u103 103),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R Z296 u72 72),Z3797,Z6062,(R Z296 u72 72)⟩,⟨(R (R Z1410 u75 75) u92 92),Z4506,(R Z7323 u75 75),(R (R Z1410 u75 75) u92 92)⟩,⟨(R u108 Z2276 108),Z5228,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z2953,(R Z5560 u103 103),Z2953,Z2953⟩⟩,⟨⟨Z724,Z4147,Z6372,Z724⟩,⟨(R u29 Z1569 29),(R (R Z4639 u60 60) u103 103),Z7761,(R u29 Z1569 29)⟩,⟨(R u109 Z2411 109),Z5316,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3089,Z5654,Z3089,Z3089⟩⟩,⟨⟨Z988,Z4250,(R Z6600 u64 64),Z988⟩,⟨Z1834,Z5072,Z1834,Z1834⟩,⟨(R u113 Z2555 113),(R (R Z5394 u60 60) u103 103),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3321,Z5737,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3642,Z5883,(R u65 Z71 65)⟩,⟨(R u24 (R u8 Z1215 8) 24),(R Z4410 u60 60),(R Z6858 u68 68),(R u24 (R u8 Z1215 8) 24)⟩,⟨(R u8 Z2048 8),(R Z5167 u103 103),(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2778,Z5493,Z2778,Z2778⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3843,Z6120,(R (R Z350 u72 72) u103 103)⟩,⟨(R u93 Z1484 93),Z4531,Z7523,(R u93 Z1484 93)⟩,⟨(R u45 Z2306 45),Z5251,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2988,(R Z5584 u60 60),Z2988,Z2988⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4171,Z6420,(R u80 (R u76 Z822 76) 80)⟩,⟨(R (R Z1654 u88 88) u92 92),Z4666,Z7835,(R (R Z1654 u88 88) u92 92)⟩,⟨(R u108 (R u80 Z2474 80) 108),Z5334,(R u108 (R u80 Z2474 80) 108),(R u108 (R u80 Z2474 80) 108)⟩,⟨(R Z3180 u64 64),(R Z5672 u103 103),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z1005,(R Z4282 u103 103),Z6676,Z1005⟩,⟨Z1871,Z5089,Z1871,Z1871⟩,⟨(R u113 Z2602 113),Z5417,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3359,(R Z5761 u103 103),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3707,(R Z5978 u68 68),(R u8 Z160 8)⟩,⟨Z1316,Z4444,Z6993,Z1316⟩,⟨Z2136,(R Z5191 u60 60),Z2136,Z2136⟩,⟨(R u120 Z2822 120),Z5516,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨Z465,Z3878,Z6164,Z465⟩,⟨Z1500,Z4564,Z7589,Z1500⟩,⟨(R u109 Z2328 109),Z5272,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3017,Z5603,Z3017,Z3017⟩⟩,⟨⟨Z908,Z4197,(R Z6514 u92 92),Z908⟩,⟨Z1735,(R Z4698 u60 60),Z1735,Z1735⟩,⟨(R u113 Z2507 113),Z5353,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3235 u64 64),Z5696,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u93 Z1077 93),Z4316,(R Z6723 u68 68),(R u93 Z1077 93)⟩,⟨Z1943,Z5108,Z1943,Z1943⟩,⟨(R (R Z2653 u56 56) u60 60),(R Z5435 u103 103),(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩,⟨Z3458,(R Z5795 u103 103),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3524,(R (R Z5825 u60 60) u103 103),(R u65 Z20 65)⟩,⟨(R Z1147 u88 88),(R Z4357 u60 60),(R (R Z6805 u64 64) u68 68),(R Z1147 u88 88)⟩,⟨Z1972,(R Z5135 u60 60),Z1972,Z1972⟩,⟨(R u113 Z2708 113),Z5457,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u8 Z263 8),Z3762,(R (R Z6026 u64 64) u68 68),(R u8 Z263 8)⟩,⟨Z1369,Z4486,(R (R Z7240 u74 74) u92 92),Z1369⟩,⟨(R Z2211 u44 44),Z5215,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z2893,(R Z5543 u103 103),Z2893,Z2893⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4131,(R Z6276 u75 75),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1536 93),(R Z4611 u60 60),(R (R Z7732 u64 64) u92 92),(R u93 Z1536 93)⟩,⟨Z2381,(R Z5300 u60 60),Z2381,Z2381⟩,⟨Z3046,Z5637,Z3046,Z3046⟩⟩,⟨⟨Z968,Z4228,(R Z6568 u64 64),Z968⟩,⟨(R Z1814 u103 103),Z5059,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2527 49),Z5380,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R u120 Z3301 120),Z5723,(R u120 Z3301 120),(R u120 Z3301 120)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3613,Z5852,(R u1 Z37 1)⟩,⟨(R Z1197 u88 88),Z4386,(R Z6844 u68 68),(R Z1197 u88 88)⟩,⟨Z2002,(R Z5154 u60 60),Z2002,Z2002⟩,⟨(R u120 Z2763 120),(R Z5478 u60 60),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z300,Z3811,Z6072,Z300⟩,⟨Z1415,Z4515,(R Z7374 u75 75),Z1415⟩,⟨(R u108 Z2280 108),Z5233,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R Z2970 u60 60),(R Z5565 u103 103),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z748 u16 16),Z4155,Z6388,(R Z748 u16 16)⟩,⟨(R u93 Z1583 93),(R Z4644 u103 103),Z7773,(R u93 Z1583 93)⟩,⟨(R Z2433 u103 103),Z5320,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨(R Z3100 u92 92),Z5658,(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨Z992,Z4256,Z6612,Z992⟩,⟨(R Z1844 u44 44),Z5076,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2574,(R Z5400 u60 60),Z2574,Z2574⟩,⟨Z3327,Z5742,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3656,Z5942,(R u1 Z90 1)⟩,⟨(R u29 Z1255 29),Z4415,(R Z6871 u68 68),(R u29 Z1255 29)⟩,⟨(R (R Z2078 u72 72) u103 103),Z5173,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2787,Z5498,Z2787,Z2787⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),Z3854,Z6132,(R u24 (R u8 Z359 8) 24)⟩,⟨(R u93 Z1488 93),Z4536,Z7542,(R u93 Z1488 93)⟩,⟨(R u109 Z2315 109),Z5257,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2992,Z5588,Z2992,Z2992⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4179 u60 60),Z6432,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z4671,(R Z7847 u64 64),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u108 (R u80 Z2480 80) 108),Z5339,(R u108 (R u80 Z2480 80) 108),(R u108 (R u80 Z2480 80) 108)⟩,⟨Z3195,(R Z5677 u60 60),Z3195,Z3195⟩⟩,⟨⟨Z1009,Z4293,Z6683,Z1009⟩,⟨Z1894,(R Z5094 u103 103),Z1894,Z1894⟩,⟨(R u113 Z2612 113),Z5422,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3420,Z5769,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3715,(R Z5990 u68 68),(R u1 Z201 1)⟩,⟨Z1323,Z4448,Z7013,Z1323⟩,⟨Z2156,Z5195,Z2156,Z2156⟩,⟨(R u120 Z2867 120),Z5521,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z478,Z3882,(R Z6180 u74 74),Z478⟩,⟨(R u29 Z1504 29),(R Z4578 u60 60),(R Z7622 u64 64),(R u29 Z1504 29)⟩,⟨(R u45 Z2332 45),Z5279,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3021 u60 60),(R Z5609 u103 103),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z923,Z4202,(R (R Z6532 u64 64) u92 92),Z923⟩,⟨Z1756,Z4703,Z1756,Z1756⟩,⟨(R u113 Z2511 113),Z5358,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3256,Z5701,Z3256,Z3256⟩⟩,⟨⟨Z1091,Z4324,(R Z6735 u68 68),Z1091⟩,⟨Z1948,Z5113,Z1948,Z1948⟩,⟨(R u120 Z2661 120),(R Z5440 u60 60),(R u120 Z2661 120),(R u120 Z2661 120)⟩,⟨Z3464,Z5801,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3559,(R Z5830 u103 103),(R u65 Z24 65)⟩,⟨(R u24 Z1154 24),Z4363,(R Z6812 u68 68),(R u24 Z1154 24)⟩,⟨Z1976,Z5139,Z1976,Z1976⟩,⟨(R u113 Z2726 113),Z5462,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z282,Z3767,(R Z6035 u74 74),Z282⟩,⟨Z1382,Z4492,(R (R Z7256 u64 64) u74 74),Z1382⟩,⟨(R u108 Z2220 108),Z5220,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R u113 Z2927 113),Z5550,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4136,(R (R Z6292 u64 64) u75 75),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1555 29),Z4618,Z7739,(R u29 Z1555 29)⟩,⟨(R u45 Z2385 45),Z5305,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3050,Z5642,Z3050,Z3050⟩⟩,⟨⟨Z972,Z4235,Z6582,Z972⟩,⟨Z1819,Z5063,Z1819,Z1819⟩,⟨(R u49 Z2531 49),Z5384,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R u120 Z3305 120),(R Z5727 u103 103),(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3618,(R Z5860 u60 60),(R u1 Z41 1)⟩,⟨(R u24 Z1202 24),Z4396,(R Z6848 u68 68),(R u24 Z1202 24)⟩,⟨Z2032,Z5158,Z2032,Z2032⟩,⟨Z2770,(R Z5482 u103 103),Z2770,Z2770⟩⟩,⟨⟨(R u8 Z309 8),Z3818,Z6090,(R u8 Z309 8)⟩,⟨(R (R Z1437 u12 12) u60 60),Z4520,(R (R Z7396 u64 64) u75 75),(R (R Z1437 u12 12) u60 60)⟩,⟨(R u108 (R u76 Z2284 76) 108),Z5238,(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨Z2978,Z5571,Z2978,Z2978⟩⟩,⟨⟨(R u80 (R u76 Z804 76) 80),Z4161,(R Z6398 u64 64),(R u80 (R u76 Z804 76) 80)⟩,⟨(R u93 Z1593 93),Z4651,Z7785,(R u93 Z1593 93)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z5325,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z5663,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z997,Z4266,Z6624,Z997⟩,⟨(R u108 Z1849 108),(R Z5080 u103 103),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u49 Z2578 49),(R Z5405 u60 60),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3333,(R Z5750 u60 60),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3671,(R Z5958 u68 68),(R u1 Z100 1)⟩,⟨(R u93 Z1287 93),Z4422,(R (R Z6882 u64 64) u68 68),(R u93 Z1287 93)⟩,⟨Z2107,Z5178,Z2107,Z2107⟩,⟨Z2807,(R Z5506 u60 60),Z2807,Z2807⟩⟩,⟨⟨(R u24 (R u8 Z369 8) 24),Z3861,Z6140,(R u24 (R u8 Z369 8) 24)⟩,⟨(R u93 Z1492 93),(R Z4544 u60 60),(R Z7556 u64 64),(R u93 Z1492 93)⟩,⟨(R u109 Z2319 109),Z5261,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2996,(R Z5595 u60 60),Z2996,Z2996⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4186,(R Z6445 u64 64),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z4682 u60 60),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2494 49),Z5343,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3207,(R (R Z5684 u60 60) u103 103),Z3207,Z3207⟩⟩,⟨⟨(R (R Z1039 u68 68) u92 92),(R Z4302 u60 60),Z6696,(R (R Z1039 u68 68) u92 92)⟩,⟨(R Z1920 u103 103),(R Z5099 u60 60),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2616 113),Z5426,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3427,Z5781,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3722,(R Z5998 u68 68),(R u65 Z227 65)⟩,⟨Z1332,(R Z4457 u60 60),Z7099,Z1332⟩,⟨(R u108 Z2164 108),Z5199,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u120 Z2872 120),Z5527,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z524,Z3886,(R Z6204 u74 74),Z524⟩,⟨(R u29 Z1508 29),Z4587,(R Z7689 u92 92),(R u29 Z1508 29)⟩,⟨(R u45 Z2336 45),Z5284,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3030,Z5616,Z3030,Z3030⟩⟩,⟨⟨Z927,Z4208,Z6536,Z927⟩,⟨Z1762,Z4708,Z1762,Z1762⟩,⟨(R u113 Z2515 113),Z5363,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3260,Z5708,Z3260,Z3260⟩⟩,⟨⟨Z1105,Z4332,(R (R Z6755 u68 68) u74 74),Z1105⟩,⟨Z1954,Z5118,Z1954,Z1954⟩,⟨(R u120 Z2667 120),Z5444,(R u120 Z2667 120),(R u120 Z2667 120)⟩,⟨Z3489,Z5806,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3575,(R Z5837 u103 103),(R u65 Z28 65)⟩,⟨Z1161,Z4368,(R (R Z6830 u68 68) u92 92),Z1161⟩,⟨Z1987,Z5143,Z1987,Z1987⟩,⟨Z2743,Z5468,Z2743,Z2743⟩⟩,⟨⟨Z292,Z3774,Z6048,Z292⟩,⟨Z1404,(R Z4501 u60 60),(R (R Z7271 u64 64) u74 74),Z1404⟩,⟨(R u108 Z2270 108),Z5224,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u113 Z2939 113),(R Z5556 u60 60),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z695 u16 16),Z4142,Z6364,(R Z695 u16 16)⟩,⟨(R u29 Z1565 29),(R Z4627 u103 103),Z7745,(R u29 Z1565 29)⟩,⟨(R u45 Z2395 45),Z5312,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u108 Z3081 108),(R Z5650 u60 60),(R u108 Z3081 108),(R u108 Z3081 108)⟩⟩,⟨⟨Z982,(R Z4244 u60 60),Z6592,Z982⟩,⟨Z1825,Z5067,Z1825,Z1825⟩,⟨(R u113 Z2551 113),Z5389,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3317,Z5732,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3633,(R Z5867 u60 60),(R u1 Z45 1)⟩,⟨(R u24 (R u8 Z1207 8) 24),Z4402,(R Z6853 u68 68),(R u24 (R u8 Z1207 8) 24)⟩,⟨(R u8 Z2039 8),Z5163,(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨(R u120 Z2774 120),(R Z5487 u103 103),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z343,Z3824,(R Z6102 u74 74),Z343⟩,⟨(R u29 Z1473 29),Z4526,(R Z7500 u64 64),(R u29 Z1473 29)⟩,⟨(R u108 Z2289 108),Z5246,(R u108 Z2289 108),(R u108 Z2289 108)⟩,⟨Z2984,Z5576,Z2984,Z2984⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4165,Z6412,(R u80 (R u76 Z810 76) 80)⟩,⟨(R u24 Z1611 24),Z4656,(R Z7807 u64 64),(R u24 Z1611 24)⟩,⟨(R u108 (R u80 Z2468 80) 108),Z5329,(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩,⟨Z3158,Z5667,Z3158,Z3158⟩⟩,⟨⟨(R u24 Z1001 24),Z4276,Z6660,(R u24 Z1001 24)⟩,⟨Z1856,(R Z5085 u60 60),Z1856,Z1856⟩,⟨(R u49 Z2588 49),Z5410,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3341,Z5756,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3680,(R (R Z5966 u68 68) u75 75),(R u1 Z104 1)⟩,⟨Z1304,Z4432,(R Z6903 u74 74),Z1304⟩,⟨(R u109 Z2121 109),(R Z5184 u60 60),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u120 Z2815 120),Z5510,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R u1 Z408 1),Z3874,Z6152,(R u1 Z408 1)⟩,⟨(R u93 Z1496 93),Z4551,(R Z7582 u92 92),(R u93 Z1496 93)⟩,⟨(R u109 Z2323 109),Z5266,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3011,Z5599,Z3011,Z3011⟩⟩,⟨⟨Z894,Z4192,(R Z6500 u92 92),Z894⟩,⟨Z1729,Z4687,Z1729,Z1729⟩,⟨(R u49 Z2500 49),(R Z5349 u60 60),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3228,(R Z5690 u60 60),Z3228,Z3228⟩⟩,⟨⟨(R u29 Z1044 29),Z4309,(R Z6708 u64 64),(R u29 Z1044 29)⟩,⟨Z1936,Z5103,Z1936,Z1936⟩,⟨(R (R Z2649 u56 56) u60 60),Z5431,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩,⟨Z3452,(R Z5789 u103 103),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z247,Z3737,(R Z6010 u68 68),Z247⟩,⟨(R Z1355 u92 92),Z4466,(R Z7136 u64 64),(R Z1355 u92 92)⟩,⟨(R u108 Z2176 108),Z5207,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u120 Z2880 120),(R Z5534 u103 103),(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨Z532,Z3947,(R (R Z6230 u64 64) u74 74),Z532⟩,⟨(R u93 Z1528 93),Z4594,(R Z7699 u92 92),(R u93 Z1528 93)⟩,⟨(R u109 Z2357 109),(R (R Z5289 u60 60) u103 103),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3035,Z5624,Z3035,Z3035⟩⟩,⟨⟨Z933,Z4218,Z6550,Z933⟩,⟨Z1772,(R Z4726 u60 60),Z1772,Z1772⟩,⟨(R u113 Z2519 113),Z5368,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R u120 Z3292 120),(R Z5714 u60 60),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨Z1127,Z4343,(R (R Z6766 u68 68) u75 75),Z1127⟩,⟨Z1961,(R Z5124 u60 60),Z1961,Z1961⟩,⟨(R u120 Z2673 120),Z5448,(R u120 Z2673 120),(R u120 Z2673 120)⟩,⟨Z3496,(R Z5814 u60 60),Z3496,Z3496⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39603 ok39603)
