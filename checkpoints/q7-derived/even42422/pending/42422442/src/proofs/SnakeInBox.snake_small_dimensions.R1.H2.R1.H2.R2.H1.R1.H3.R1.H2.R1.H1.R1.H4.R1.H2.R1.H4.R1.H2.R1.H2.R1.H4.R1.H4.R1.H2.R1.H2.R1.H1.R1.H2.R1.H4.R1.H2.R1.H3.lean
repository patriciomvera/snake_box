import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s29746 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277089) (lf 57349) (lf 57349)) (node (lf 8191210140077751713934) (lf 702645109854011416) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 101717107974297) (lf 100062001217590) (lf 101717107974297) (lf 101717107974297)) (node (lf 106994141370981130044981282) (lf 1130511270958104632) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1122313) (lf 3457357) (lf 1122313) (lf 1122313)) (node (lf 26940786663433) (lf 6346391615862070296604) (lf 26940786663433) (lf 26940786663433)) (node (lf 8523341879) (lf 85221547401228) (lf 8523341879) (lf 8523341879)) (node (lf 7449976939) (lf 1130537662861443182) (lf 7449976939) (lf 7449976939))) (node (node (lf 14161207443) (lf 734173610880778264) (lf 14161207443) (lf 14161207443)) (node (lf 26941189349415) (lf 9371810767442782191646) (lf 26941189349415) (lf 26941189349415)) (node (lf 5302231115) (lf 698140415144149006) (lf 5302231115) (lf 5302231115)) (node (lf 1135041812513980596) (lf 1098959680723877908) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 31337759301653) (lf 878307491996762156) (lf 31337759301653) (lf 31337759301653)) (node (lf 101716973625493) (lf 94564443062316) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510288981) (lf 101165472088096) (lf 6510288981) (lf 6510288981)) (node (lf 9408965512754617893054) (lf 972867685371478052) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1204363) (lf 3457325) (lf 1204363) (lf 1204363)) (node (lf 1351843) (lf 9297870665461944008728) (lf 1351843) (lf 1351843)) (node (lf 516147) (lf 954868681635692608) (lf 516147) (lf 516147)) (node (lf 1876069) (lf 1044942876092203076) (lf 1876069) (lf 1876069))) (node (node (lf 11342651529) (lf 3359067) (lf 11342651529) (lf 11342651529)) (node (lf 89464347826477860678582308) (lf 9297933718055750565916) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 4362543153) (lf 747682759421771784) (lf 4362543153) (lf 4362543153)) (node (lf 138554371817700) (lf 9002749773083725561864) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 117108525670547) (lf 1135014318682636312) (lf 117108525670547) (lf 117108525670547)) (node (lf 131403384971407) (lf 7084324435803647606824) (lf 131403384971407) (lf 131403384971407)) (node (lf 5704933395) (lf 1130534357884059662) (lf 5704933395) (lf 5704933395)) (node (lf 1144050111280365750) (lf 828744798566744086) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 84122774184073) (lf 954870335063883822) (lf 84122774184073) (lf 84122774184073)) (node (lf 30239992635415) (lf 810743597954924590) (lf 30239992635415) (lf 30239992635415)) (node (lf 1007699) (lf 828752501791981604) (lf 1007699) (lf 1007699)) (node (lf 794689) (lf 9076626837863919976486) (lf 794689) (lf 794689)))) (node (node (node (lf 10000343173) (lf 3473717) (lf 10000343173) (lf 10000343173)) (node (lf 125905424130181) (lf 6715425574329711493144) (lf 125905424130181) (lf 125905424130181)) (node (lf 1466523) (lf 117654187327564) (lf 1466523) (lf 1466523)) (node (lf 15906676901) (lf 1071965573368102982) (lf 15906676901) (lf 15906676901))) (node (node (lf 9887797121270128132100) (lf 3342697) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 3154468875) (lf 85769423798300) (lf 3154468875) (lf 3154468875)) (node (lf 1613893) (lf 1071941932593037320) (lf 1613893) (lf 1613893)) (node (lf 131407344877742) (lf 9076897037348888281096) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1237015) (lf 1134996726765027356) (lf 1237015) (lf 1237015)) (node (lf 62125695672361) (lf 92365419806760) (lf 62125695672361) (lf 62125695672361)) (node (lf 134704738771093) (lf 1130531059751780372) (lf 134704738771093) (lf 134704738771093)) (node (lf 958553) (lf 1044926379994693664) (lf 958553) (lf 958553))) (node (node (lf 221203) (lf 107214598307894) (lf 221203) (lf 221203)) (node (lf 105015642742935) (lf 954858786031042606) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510321741) (lf 891803996086911014) (lf 6510321741) (lf 6510321741)) (node (lf 3326217) (lf 8781695115361749106744) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2617368583) (lf 3408193) (lf 2617368583) (lf 2617368583)) (node (lf 96218610196615) (lf 963853888912998424) (lf 96218610196615) (lf 96218610196615)) (node (lf 12953559221) (lf 116555749523540) (lf 12953559221) (lf 12953559221)) (node (lf 15638257863) (lf 1062977065811017832) (lf 15638257863) (lf 15638257863))) (node (node (lf 10671480967) (lf 3219847) (lf 10671480967) (lf 10671480967)) (node (lf 90673421184014633310388236) (lf 774706002426953758) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 14564253893) (lf 1130504670935449612) (lf 14564253893) (lf 14564253893)) (node (lf 16443662515) (lf 8559964871516177481748) (lf 16443662515) (lf 16443662515))) (node (node (lf 118208171548823) (lf 878296496611885096) (lf 118208171548823) (lf 118208171548823)) (node (lf 8929043885775664726162) (lf 810742496027377708) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 119311441649815) (lf 891797948437413910) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056427) (lf 1107993268392067104) (lf 2056427) (lf 2056427))) (node (node (lf 121506572181645) (lf 117660831187030) (lf 121506572181645) (lf 121506572181645)) (node (lf 4362543159) (lf 98963563315252) (lf 4362543159) (lf 4362543159)) (node (lf 6376054863) (lf 108862053597232) (lf 6376054863) (lf 6376054863)) (lf 3408153)))) (node (node (node (node (lf 548871) (lf 3309861) (lf 548871) (lf 548871)) (node (lf 35736342749209) (lf 702645112269930520) (lf 35736342749209) (lf 35736342749209)) (node (lf 106115288703145) (lf 100063075106870) (lf 106115288703145) (lf 106115288703145)) (node (lf 1876163) (lf 1044936279022436408) (lf 1876163) (lf 1876163))) (node (node (lf 9740061028098481635332) (lf 3408207) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 57727112241161) (lf 711654510547943452) (lf 57727112241161) (lf 57727112241161)) (node (lf 12953575607) (lf 129752774959212) (lf 12953575607) (lf 12953575607)) (node (lf 16040943819) (lf 5534689829625983565832) (lf 16040943819) (lf 16040943819))) (node (node (lf 46731190509587) (lf 756688304778575896) (lf 46731190509587) (lf 46731190509587)) (node (lf 61026184060967) (lf 1144001175227039774) (lf 61026184060967) (lf 61026184060967)) (node (lf 59928551661581) (lf 85221681004558) (lf 59928551661581) (lf 59928551661581)) (node (lf 2023543) (lf 9003056024455457079316) (lf 2023543) (lf 2023543))) (node (node (lf 31337759301641) (lf 107213927071788) (lf 31337759301641) (lf 31337759301641)) (node (lf 134702322458773) (lf 94564443078700) (lf 134702322458773) (lf 134702322458773)) (node (lf 14564384981) (lf 138001997414432) (lf 14564384981) (lf 14564384981)) (node (lf 1040497) (lf 9003056033251550101540) (lf 1040497) (lf 1040497)))) (node (node (node (lf 7158066364012550996100) (lf 3408175) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1351717) (lf 6641584554839210524696) (lf 1351717) (lf 1351717)) (node (lf 1007659) (lf 105560633245760) (lf 1007659) (lf 1007659)) (node (lf 7047258149) (lf 1071964473856475204) (lf 7047258149) (lf 7047258149))) (node (node (lf 80396297311661228071944203) (lf 3490139) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 101716168335497) (lf 810733702350274588) (lf 101716168335497) (lf 101716168335497)) (node (lf 106115624304824) (lf 828747552714588168) (lf 106115624304824) (lf 106115624304824)) (node (lf 1135037413930598572) (lf 9002758780282980319240) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 117108257235077) (lf 878288799225069596) (lf 117108257235077) (lf 117108257235077)) (node (lf 1071961176664260774) (lf 774711502401011752) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1744981) (lf 747682760227078164) (lf 1744981) (lf 1744981)) (node (lf 9372058511608756486326) (lf 8707836062781040951318) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 119307280507017) (lf 1135014320159031342) (lf 119307280507017) (lf 119307280507017)) (node (lf 93696104730989123407855638) (lf 819750797209681966) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2056413) (lf 972867689868099620) (lf 2056413) (lf 2056413)) (node (lf 3195139) (lf 972878680487821360) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11074117765) (lf 3424567) (lf 11074117765) (lf 11074117765)) (node (lf 6641602578041397330052) (lf 7084369463003828371480) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 2056347) (lf 138546787516492) (lf 2056347) (lf 2056347)) (node (lf 1892455) (lf 1107994370387132486) (lf 1892455) (lf 1892455))) (node (node (lf 11610988677) (lf 3309933) (lf 11610988677) (lf 11610988677)) (node (lf 11745452171) (lf 963856088607408156) (lf 11745452171) (lf 11745452171)) (node (lf 11953940565910645915652) (lf 1107970729612066824) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 62129856946281) (lf 1044912086343614476) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 47832447000599) (lf 774708756708950046) (lf 47832447000599) (lf 47832447000599)) (node (lf 11216124826914795126824) (lf 92366493712424) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 9003002018649834406036) (lf 1098963531162615828) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 860249) (lf 101158828245024) (lf 860249) (lf 860249))) (node (node (lf 1269899) (lf 107215269396544) (lf 1269899) (lf 1269899)) (node (lf 9076653869361651925158) (lf 1144009971320225838) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8389369941) (lf 1044926383417786406) (lf 8389369941) (lf 8389369941)) (node (lf 3244301) (lf 9076861042636729712710) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4765048839) (lf 3227973) (lf 4765048839) (lf 4765048839)) (node (lf 100617059360903) (lf 7896161310237346398232) (lf 100617059360903) (lf 100617059360903)) (node (lf 12685058221) (lf 9372081013107238862932) (lf 12685058221) (lf 12685058221)) (node (lf 16040911015) (lf 1099005862830047336) (lf 16040911015) (lf 16040911015))) (node (node (lf 9597722761) (lf 3473789) (lf 9597722761) (lf 9597722761)) (node (lf 95119232770189) (lf 7895990176750040891422) (lf 95119232770189) (lf 95119232770189)) (node (lf 1630345) (lf 972862741059141644) (lf 1630345) (lf 1630345)) (node (lf 2007157) (lf 828743699054985236) (lf 2007157) (lf 2007157))) (node (node (lf 118208171532435) (lf 810740302842593320) (lf 118208171532435) (lf 118208171532435)) (node (lf 31339638464533) (lf 9297969755648862617644) (lf 31339638464533) (lf 31339638464533)) (node (lf 8191327264458147414166) (lf 1130531059885998102) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1139548161054703836) (lf 1108004263508508704) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 8117414155484147122316) (lf 138551552344160) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 35737953542169) (lf 954862083492184116) (lf 35737953542169) (lf 35737953542169)) (node (lf 6375989279) (lf 127553751547952) (lf 6375989279) (lf 6375989279)) (lf 3440925)))) (node (node (node (node (lf 1138821) (lf 3227943) (lf 1138821) (lf 1138821)) (node (lf 53328528777241) (lf 6346391613663047041048) (lf 53328528777241) (lf 53328528777241)) (node (lf 864792845495992488) (lf 1144014369366868022) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1892547) (lf 1130534360702631992) (lf 1892547) (lf 1892547))) (node (node (lf 1122439) (lf 3539279) (lf 1122439) (lf 1122439)) (node (lf 31338833158153) (lf 6420223628153316507676) (lf 31338833158153) (lf 31338833158153)) (node (lf 12819292335) (lf 698134917183275016) (lf 12819292335) (lf 12819292335)) (node (lf 68727060930637) (lf 747672307484590088) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 46732801155093) (lf 783715955561054232) (lf 46732801155093) (lf 46732801155093)) (node (lf 61026049777679) (lf 963857189192777758) (lf 61026049777679) (lf 61026049777679)) (node (lf 43435743043599) (lf 891797947900542990) (lf 43435743043599) (lf 43435743043599)) (node (lf 69826975031351) (lf 891795194289324054) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 31337759285257) (lf 107213927350316) (lf 31337759285257) (lf 31337759285257)) (node (lf 9002839869819446395028) (lf 963864884700430380) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311374647448) (lf 129752774836256) (lf 119311374647448) (lf 119311374647448)) (node (lf 8523620417) (lf 1044926379994775590) (lf 8523620417) (lf 8523620417)))) (node (node (node (lf 2483101701) (lf 3178801) (lf 2483101701) (lf 2483101701)) (node (lf 88255274378863047984037892) (lf 756688307798474776) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1548459) (lf 1144019866925006912) (lf 1548459) (lf 1548459)) (node (lf 7852564517) (lf 1107993270875504708) (lf 7852564517) (lf 7852564517))) (node (node (lf 11476787339) (lf 3408225) (lf 11476787339) (lf 11476787339)) (node (lf 128105521160357) (lf 864776896805077020) (lf 128105521160357) (lf 128105521160357)) (node (lf 12953551032) (lf 891797947497889800) (lf 12953551032) (lf 12953551032)) (node (lf 69826572574767) (lf 1098953083654111240) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 117110136348821) (lf 878296495806578716) (lf 117110136348821) (lf 117110136348821)) (node (lf 8781505959233624260750) (lf 783718701655769128) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327403610181) (lf 1130504671472320532) (lf 64327403610181) (lf 64327403610181)) (node (lf 7986913337) (lf 90163174998048) (lf 7986913337) (lf 7986913337))) (node (node (lf 119309428007049) (lf 98966985883700) (lf 119309428007049) (lf 119309428007049)) (node (lf 101717107957911) (lf 864786793483468846) (lf 101717107957911) (lf 101717107957911)) (node (lf 1826971) (lf 1098968479434702884) (lf 1826971) (lf 1826971)) (node (lf 3482023) (lf 1108004263508508720) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13221798021) (lf 3359035) (lf 13221798021) (lf 13221798021)) (node (lf 8412526040113556504708) (lf 7822284261949826400280) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4362575917) (lf 117654187327566) (lf 4362575917) (lf 4362575917)) (node (lf 7047274535) (lf 1062968269717995608) (lf 7047274535) (lf 7047274535))) (node (node (lf 1171471) (lf 3375473) (lf 1171471) (lf 1171471)) (node (lf 26941055131685) (lf 1144000075715575836) (lf 26941055131685) (lf 26941055131685)) (node (lf 1026937276495052932) (lf 1130484879725854732) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7584210993) (lf 1107963581577822222) (lf 7584210993) (lf 7584210993))) (node (node (lf 84022336846697872777953286) (lf 819744752982736926) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1466419) (lf 1144006672785473576) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 738675561106538518) (lf 1761367) (lf 1761367)) (node (lf 2056315) (lf 130849266073632) (lf 2056315) (lf 2056315))) (node (node (lf 33537319477261) (lf 13087014988) (lf 33537319477261) (lf 33537319477261)) (node (lf 9076653868811560468630) (lf 819754094670823476) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8389369885) (lf 1098969578946330662) (lf 8389369885) (lf 8389369885)) (node (lf 3244303) (lf 9076897092324469669996) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13355786375) (lf 3162439) (lf 13355786375) (lf 13355786375)) (node (lf 8486285992611741450374) (lf 963853890657894424) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 16980091053) (lf 1135024762163953750) (lf 16980091053) (lf 16980091053)) (node (lf 9076870068535266164902) (lf 1071986464089030764) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9530605704) (lf 3383707) (lf 9530605704) (lf 9530605704)) (node (lf 130303739076749) (lf 810734801861902366) (lf 130303739076749) (lf 130303739076749)) (node (lf 1613961) (lf 1062934733606715404) (lf 1613961) (lf 1613961)) (node (lf 7852433461) (lf 738671705970737172) (lf 7852433461) (lf 7852433461))) (node (node (lf 7895918115861830975622) (lf 107213658783784) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 93089501971846011145191444) (lf 819749697698054188) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 9076798001593970114710) (lf 1130538756467507222) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9335178535360133824700) (lf 1099008059235991584) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 86441664234464075638292494) (lf 138551552344176) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 3825639449) (lf 1135006070466281524) (lf 3825639449) (lf 3825639449)) (node (lf 17114587295) (lf 130852286480432) (lf 17114587295) (lf 17114587295)) (lf 3359007)))) (node (node (node (node (lf 1138823) (lf 3375401) (lf 1138823) (lf 1138823)) (node (lf 10625756950164884652056) (lf 711652309108768792) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 516157) (lf 105559559356480) (lf 516157) (lf 516157)) (node (lf 1925283) (lf 891820488761327684) (lf 1925283) (lf 1925283))) (node (node (lf 92919001325701) (lf 3539285) (lf 92919001325701) (lf 92919001325701)) (node (lf 57728186064937) (lf 774704902915325980) (lf 57728186064937) (lf 57728186064937)) (node (lf 17114325167) (lf 1130484879457419272) (lf 17114325167) (lf 17114325167)) (node (lf 110016382146554406048989228) (lf 1098953083653980168) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 83418980840614172431630340) (lf 89620398997528) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 91277957943850287122169870) (lf 1144001175227203614) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12322920488879339946054) (lf 1130531059349127182) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 140204310323415) (lf 1107967979624333334) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 48932092911641) (lf 1144021519279570988) (lf 48932092911641) (lf 48932092911641)) (node (lf 31339772796967) (lf 1144008871808598060) (lf 31339772796967) (lf 31339772796967)) (node (lf 1007709) (lf 135250333057056) (lf 1007709) (lf 1007709)) (node (lf 8389533793) (lf 7231952430489609371686) (lf 8389533793) (lf 8389533793)))) (node (node (node (lf 2483200005) (lf 3326257) (lf 2483200005) (lf 2483200005)) (node (lf 95119098552453) (lf 774702706307989528) (lf 95119098552453) (lf 95119098552453)) (node (lf 1564843) (lf 138546787237964) (lf 1564843) (lf 1564843)) (node (lf 15638241477) (lf 1044943975603830854) (lf 15638241477) (lf 15638241477))) (node (node (lf 42334217674763) (lf 3178857) (lf 42334217674763) (lf 42334217674763)) (node (lf 1044936279962468488) (lf 85769423781916) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1614019) (lf 1044920334828765192) (lf 1614019) (lf 1614019)) (node (lf 110620845065368920025317422) (lf 8707908112678497615880) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 7822230220957885309074) (lf 89620667432988) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 35737416622121) (lf 819747498674798632) (lf 35737416622121) (lf 35737416622121)) (node (lf 102762089264516544363790356) (lf 1130512368053829652) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7986815065) (lf 1098968476816801824) (lf 7986815065) (lf 7986815065))) (node (node (lf 972878684850651272) (lf 1135006073083625524) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 135802102669463) (lf 963865983540903982) (lf 135802102669463) (lf 135802102669463)) (node (lf 1663131) (lf 828753601303609382) (lf 1663131) (lf 1663131)) (node (lf 3211529) (lf 1108019656671526960) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1543577607) (lf 3506491) (lf 1543577607) (lf 1543577607)) (node (lf 88859811084653856798556166) (lf 963853888912982040) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8389107765) (lf 139646433230926) (lf 8389107765) (lf 8389107765)) (node (lf 7986798631) (lf 1098997066737025112) (lf 7986798631) (lf 7986798631))) (node (node (lf 9961448981879698046982) (lf 3252619) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 59926672416781) (lf 6420223629252828135454) (lf 59926672416781) (lf 59926672416781)) (node (lf 12027736550504384708614) (lf 747682759690207244) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 13577312605488510992432) (lf 9076861011850404134926) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 100615582834835) (lf 107212987695134) (lf 100615582834835) (lf 100615582834835)) (node (lf 16308936883) (lf 783720898397323308) (lf 16308936883) (lf 16308936883)) (node (lf 65426915254295) (lf 82471626866710) (lf 65426915254295) (lf 65426915254295)) (node (lf 1007723) (lf 891813885987192864) (lf 1007723) (lf 1007723))) (node (node (lf 85837127663781805736280084) (lf 116561319559252) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 31339772813337) (lf 864790092018352180) (lf 31339772813337) (lf 31339772813337)) (node (lf 6510338135) (lf 101165472088112) (lf 6510338135) (lf 6510338135)) (lf 3277077))) (node (node (node (lf 11208417415) (lf 3342663) (lf 11208417415) (lf 11208417415)) (node (lf 26940786663461) (lf 1143997876692320280) (lf 26940786663461) (lf 26940786663461)) (node (lf 4362592303) (lf 139646433362016) (lf 4362592303) (lf 4362592303)) (node (lf 15638257833) (lf 1108015258624950299) (lf 15638257833) (lf 15638257833))) (node (node (lf 10134659219) (lf 3506559) (lf 10134659219) (lf 10134659219)) (node (lf 1062952877763674252) (lf 864777994974527518) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1777801) (lf 1130537656284774412) (lf 1777801) (lf 1777801)) (node (lf 139104664461525) (lf 7969741118750436147220) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 7896026205551422750854) (lf 783720904101576748) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 101716973740197) (lf 864785693971841068) (lf 101716973740197) (lf 101716973740197)) (node (lf 48934106603545) (lf 91267719807008) (lf 48934106603545) (lf 48934106603545)) (node (lf 1148555360443678942) (lf 747687701318516772) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 855771350710796430) (lf 5829873772398985314328) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 3825541145) (lf 864791190456238134) (lf 3825541145) (lf 3825541145)) (node (lf 843877) (lf 135247849455643) (lf 843877) (lf 843877)) (lf 3490079))))) (node (node (node (node (node (lf 90117) (lf 3178789) (lf 90117) (lf 90117)) (node (lf 18144022470681) (lf 7822122132363240767512) (lf 18144022470681) (lf 18144022470681)) (node (lf 106115288719529) (lf 954863184077553718) (lf 106115288719529) (lf 106115288719529)) (node (lf 1892581) (lf 891813891691561016) (lf 1892581) (lf 1892581))) (node (node (lf 9740061028098481635332) (lf 3490125) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 57727649128487) (lf 7084261378811794538524) (lf 57727649128487) (lf 57727649128487)) (node (lf 4228243487) (lf 90170356359204) (lf 4228243487) (lf 4228243487)) (node (lf 16040960235) (lf 1108016360619688046) (lf 16040960235) (lf 16040960235))) (node (node (lf 7748434236364146507923) (lf 878288798956634136) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 26941189349391) (lf 86867861667870) (lf 26941189349391) (lf 26941189349391)) (node (lf 5302214667) (lf 738675560569667598) (lf 5302214667) (lf 5302214667)) (node (lf 1135041812513849524) (lf 7231952420594004721684) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 48929945346069) (lf 94563100622883) (lf 48929945346069) (lf 48929945346069)) (node (lf 134702591025317) (lf 94565516804140) (lf 134702591025317) (lf 134702591025317)) (node (lf 53332287332377) (lf 101163324604448) (lf 53332287332377) (lf 53332287332377)) (node (lf 1040509) (lf 1044925280483147812) (lf 1040509) (lf 1040509)))) (node (node (node (lf 1335435) (lf 3506477) (lf 1335435) (lf 1335435)) (node (lf 1368227) (lf 9371657641756916432920) (lf 1368227) (lf 1368227)) (node (lf 516139) (lf 9298113881832055013440) (lf 516139) (lf 516139)) (node (lf 7315726437) (lf 1130531062973005892) (lf 7315726437) (lf 7315726437))) (node (node (lf 1138699) (lf 3391835) (lf 1138699) (lf 1138699)) (node (lf 101716168335525) (lf 783712103512260636) (lf 101716168335525) (lf 101716168335525)) (node (lf 4362477601) (lf 1130494775062216712) (lf 4362477601) (lf 4362477601)) (node (lf 1135037413930598572) (lf 747672308155727880) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 86321931657349) (lf 1144003925751349272) (lf 86321931657349) (lf 86321931657349)) (node (lf 131404458746023) (lf 774711499985092648) (lf 131404458746023) (lf 131404458746023)) (node (lf 14430150867) (lf 698140415546802196) (lf 14430150867) (lf 14430150867)) (node (lf 1144050111280234678) (lf 1107967979624464406) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 101715094462613) (lf 95668451147822) (lf 101715094462613) (lf 101715094462613)) (node (lf 65424633159703) (lf 7084369475098456277038) (lf 65424633159703) (lf 65424633159703)) (node (lf 104576584825608356753915930) (lf 882795697320525860) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 7584096321) (lf 9076843010646034153510) (lf 7584096321) (lf 7584096321)))) (node (node (node (lf 11074084997) (lf 3506485) (lf 11074084997) (lf 11074084997)) (node (lf 99517413499013) (lf 7084360455804573614104) (lf 99517413499013) (lf 99517413499013)) (node (lf 2056371) (lf 7516979276) (lf 2056371) (lf 2056371)) (node (lf 16443547845) (lf 1130534361642156102) (lf 16443547845) (lf 16443547845))) (node (node (lf 10537246859) (lf 3178861) (lf 10537246859) (lf 10537246859)) (node (lf 11745468587) (lf 1134992876326469660) (lf 11745468587) (lf 11745468587)) (node (lf 55531042086981) (lf 1130534357481406472) (lf 55531042086981) (lf 55531042086981)) (node (lf 139654017663150) (lf 6789068428839538032652) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 17044108140563) (lf 1144003926019784732) (lf 17044108140563) (lf 17044108140563)) (node (lf 62126769446957) (lf 92365419823144) (lf 62126769446957) (lf 62126769446957)) (node (lf 134704470204565) (lf 1062934734143586324) (lf 134704470204565) (lf 134704470204565)) (node (lf 7852597337) (lf 1071947978161569824) (lf 7852597337) (lf 7852597337))) (node (node (lf 1286299) (lf 1144014371850010678) (lf 1286299) (lf 1286299)) (node (lf 135802505322663) (lf 963865984212058158) (lf 135802505322663) (lf 135802505322663)) (node (lf 8389402717) (lf 1130512369261789222) (lf 8389402717) (lf 8389402717)) (node (lf 3522827) (lf 9076843020541638803512) (lf 3522827) (lf 3522827)))) (node (node (node (lf 4764852231) (lf 3547567) (lf 4764852231) (lf 4764852231)) (node (lf 127005338443943) (lf 83569326800920) (lf 127005338443943) (lf 127005338443943)) (node (lf 12953559213) (lf 1144030862041153620) (lf 12953559213) (lf 12953559213)) (node (lf 15638257831) (lf 1130533264412213352) (lf 15638257831) (lf 15638257831))) (node (node (lf 11745222791) (lf 3375485) (lf 11745222791) (lf 11745222791)) (node (lf 90673421238059478307651596) (lf 774706003769131038) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 15637995717) (lf 882790748511567884) (lf 15637995717) (lf 15637995717)) (node (lf 16577880275) (lf 738671705165398036) (lf 16577880275) (lf 16577880275))) (node (node (lf 100615582834823) (lf 783718705078321192) (lf 100615582834823) (lf 100615582834823)) (node (lf 1482805) (lf 7896017206044386557996) (lf 1482805) (lf 1482805)) (node (lf 135804250415255) (lf 1130512368188047382) (lf 135804250415255) (lf 135804250415255)) (node (lf 2072701) (lf 1098987168514752544) (lf 2072701) (lf 2072701))) (node (node (lf 846763051944411276) (lf 10939662432) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 31339772715033) (lf 1135006070465986612) (lf 31339772715033) (lf 31339772715033)) (node (lf 8523604055) (lf 138001997414448) (lf 8523604055) (lf 8523604055)) (lf 3424537)))) (node (node (node (node (lf 155659) (lf 3326245) (lf 155659) (lf 155659)) (node (lf 53328528793625) (lf 9297861658262689251352) (lf 53328528793625) (lf 53328528793625)) (node (lf 106115288703129) (lf 1135007169977778230) (lf 106115288703129) (lf 106115288703129)) (node (lf 1876131) (lf 1130531062167699512) (lf 1876131) (lf 1876131))) (node (node (lf 1188972293469052934) (lf 3440975) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 31339370061861) (lf 9297870667660967264284) (lf 31339370061861) (lf 31339370061861)) (node (lf 12953575599) (lf 130852286586990) (lf 12953575599) (lf 12953575599)) (node (lf 16040943787) (lf 6051198663690790535176) (lf 16040943787) (lf 16040943787))) (node (node (lf 46732801122323) (lf 878294296514854936) (lf 46732801122323) (lf 46732801122323)) (node (lf 61026184060943) (lf 86867861684254) (lf 61026184060943) (lf 61026184060943)) (node (lf 12249124504285601153036) (lf 828747553117241358) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 8523800663) (lf 9076861015148939018260) (lf 8523800663) (lf 8523800663))) (node (node (lf 48929945346057) (lf 94568939520044) (lf 48929945346057) (lf 48929945346057)) (node (lf 6936804533563976614036) (lf 7896161321232462676012) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311441764505) (lf 118757658394656) (lf 119311441764505) (lf 119311441764505)) (node (lf 1040481) (lf 9076861023945032040484) (lf 1040481) (lf 1040481)))) (node (node (node (lf 1089541) (lf 3457327) (lf 1089541) (lf 1089541)) (node (lf 29140078370853) (lf 7084306412609045069848) (lf 29140078370853) (lf 29140078370853)) (node (lf 94905178124558540946620442) (lf 1135012667535917120) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 7315693637) (lf 1130534361507938372) (lf 7315693637) (lf 7315693637))) (node (node (lf 9597722763) (lf 3539291) (lf 9597722763) (lf 9597722763)) (node (lf 128105521160359) (lf 819740900531290140) (lf 128105521160359) (lf 128105521160359)) (node (lf 106115624304824) (lf 1130504670667014152) (lf 106115624304824) (lf 106115624304824)) (node (lf 138554371768492) (lf 9076545756577952743432) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 117110136316053) (lf 756694358065217564) (lf 117110136316053) (lf 117110136316053)) (node (lf 1071952929991475342) (lf 9297933724652820332584) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 48933972369477) (lf 1130494775867523092) (lf 48933972369477) (lf 48933972369477)) (node (lf 974965) (lf 9076770944255903072278) (lf 974965) (lf 974965))) (node (node (lf 119309428007063) (lf 1144009973803499566) (lf 119309428007063) (lf 119309428007063)) (node (lf 93696104703966975552176150) (lf 9371765740242601426990) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1810587) (lf 1044925283906158628) (lf 1810587) (lf 1810587)) (node (lf 3219847) (lf 1044936275599491120) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221601413) (lf 3473719) (lf 13221601413) (lf 13221601413)) (node (lf 8412526040113757855906) (lf 819738701508034584) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 9224227824150015983770) (lf 139646433361996) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 7449944167) (lf 1130538759688732742) (lf 7449944167) (lf 7449944167))) (node (node (lf 11611119757) (lf 3342701) (lf 11611119757) (lf 11611119757)) (node (lf 15772016811) (lf 963856089681149980) (lf 15772016811) (lf 15772016811)) (node (lf 97926681115943859833552900) (lf 1130538755527983112) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 62129856946225) (lf 1098955282677366796) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 47830836371475) (lf 878296495940796446) (lf 47830836371475) (lf 47830836371475)) (node (lf 11216124835161333678124) (lf 1134999473396383784) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 9002984002601856041108) (lf 1130537656821645332) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 860217) (lf 118753161773088) (lf 860217) (lf 860217))) (node (node (lf 1286173) (lf 105564055928896) (lf 1286173) (lf 1286173)) (node (lf 9076653869361651925142) (lf 1135002771931398190) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6241820701) (lf 1130531060959739942) (lf 6241820701) (lf 6241820701)) (node (lf 3260685) (lf 9076861052532334362712) (lf 3260685) (lf 3260685)))) (node (node (node (lf 9597689991) (lf 3260741) (lf 9597689991) (lf 9597689991)) (node (lf 127005875364007) (lf 954846690329395224) (lf 127005875364007) (lf 127005875364007)) (node (lf 12685058205) (lf 117655261151318) (lf 12685058205) (lf 12685058205)) (node (lf 16577781959) (lf 1130537662458789992) (lf 16577781959) (lf 16577781959))) (node (node (lf 1171597) (lf 3506557) (lf 1171597) (lf 1171597)) (node (lf 130303739125925) (lf 783713203023888414) (lf 130303739125925) (lf 130303739125925)) (node (lf 15638143175) (lf 1130522263121756172) (lf 15638143175) (lf 15638143175)) (node (lf 8389566579) (lf 1062930883167911956) (lf 8389566579) (lf 8389566579))) (node (node (lf 118208171532423) (lf 819747502097350696) (lf 118208171532423) (lf 118208171532423)) (node (lf 64325255864357) (lf 7084369473998944649260) (lf 64325255864357) (lf 64325255864357)) (node (lf 9076798002144061571222) (lf 1062934734277804054) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1139548161054703804) (lf 1062977062656868384) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1302559) (lf 139648916504672) (lf 1302559) (lf 1302559)) (node (lf 4362543157) (lf 98963563479092) (lf 4362543157) (lf 4362543157)) (node (lf 8523603999) (lf 138004279394352) (lf 8523603999) (lf 8523603999)) (lf 3473693)))) (node (node (node (node (lf 1204357) (lf 3260711) (lf 1204357) (lf 1204357)) (node (lf 53330676293661) (lf 6420178589958019465240) (lf 53330676293661) (lf 53330676293661)) (node (lf 864792845495992472) (lf 105559559340096) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1892515) (lf 1130537659237564472) (lf 1892515) (lf 1892515))) (node (node (lf 10268778629) (lf 3375445) (lf 10268778629) (lf 10268778629)) (node (lf 57728185999397) (lf 7822176177757792567324) (lf 57728185999397) (lf 57728185999397)) (node (lf 12819292319) (lf 1130480481410842632) (lf 12819292319) (lf 12819292319)) (node (lf 68727060930605) (lf 74770012176392) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 46732801187861) (lf 810737553325326360) (lf 46732801187861) (lf 46732801187861)) (node (lf 91276186993368266130636814) (lf 9371909846634584522782) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 61029271330887) (lf 1130512367651176462) (lf 61029271330887) (lf 61029271330887)) (node (lf 113039213249465437307715638) (lf 972859988789952534) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 48929945329673) (lf 1135001675037114412) (lf 48929945329673) (lf 48929945329673)) (node (lf 9002857884217955877012) (lf 963864885774172204) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 778333) (lf 130852286480416) (lf 778333) (lf 778333)) (node (lf 1024113) (lf 1071947978161651750) (lf 1024113) (lf 1024113)))) (node (node (node (lf 4630585349) (lf 3211569) (lf 4630585349) (lf 4630585349)) (node (lf 88255274414891845003001860) (lf 774702703892070424) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1548443) (lf 9372081002112122585152) (lf 1548443) (lf 1548443)) (node (lf 6778560549) (lf 1130538759554515012) (lf 6778560549) (lf 6778560549))) (node (node (lf 13624270987) (lf 3440993) (lf 13624270987) (lf 13624270987)) (node (lf 128104447385737) (lf 864776897878818844) (lf 128104447385737) (lf 128104447385737)) (node (lf 1597507) (lf 1130512367248523272) (lf 1597507) (lf 1597507)) (node (lf 62129856700463) (lf 7231952413996934955016) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 117110136283269) (lf 878297595318222876) (lf 117110136283269) (lf 117110136283269)) (node (lf 26941189365801) (lf 7822230227550390878248) (lf 26941189365801) (lf 26941189365801)) (node (lf 48933972254741) (lf 882790749048438804) (lf 48933972254741) (lf 48933972254741)) (node (lf 974953) (lf 828752495148040224) (lf 974953) (lf 974953))) (node (node (lf 828746454143238280) (lf 98966986031156) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 105015777091751) (lf 9371810776238875213870) (lf 105015777091751) (lf 105015777091751)) (node (lf 2056403) (lf 1107975678689460260) (lf 2056403) (lf 2056403)) (node (lf 3514795) (lf 1108013059601662000) (lf 3514795) (lf 3514795)))) (node (node (node (lf 7231862348606289805445) (lf 3391803) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1368103) (lf 864774697781821464) (lf 1368103) (lf 1368103)) (node (lf 4362575901) (lf 117655261069390) (lf 4362575901) (lf 4362575901)) (node (lf 7449927751) (lf 1130533263338471512) (lf 7449927751) (lf 7449927751))) (node (node (lf 43432789794827) (lf 3408241) (lf 43432789794827) (lf 43432789794827)) (node (lf 24741897609229) (lf 1134992876326748188) (lf 24741897609229) (lf 24741897609229)) (node (lf 1630279) (lf 698140415009931276) (lf 1630279) (lf 1630279)) (node (lf 62129722695729) (lf 7969741115451901263886) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 84023517438318590189256710) (lf 878307491057238046) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3691421747) (lf 9372080988917983051816) (lf 3691421747) (lf 3691421747)) (node (lf 48934106587207) (lf 747682760361295894) (lf 48934106587207) (lf 48934106587207)) (node (lf 1024123) (lf 134148203610144) (lf 1024123) (lf 1024123))) (node (node (lf 51129505521677) (lf 139648916504652) (lf 51129505521677) (lf 51129505521677)) (node (lf 1515577) (lf 819754095744565300) (lf 1515577) (lf 1515577)) (node (lf 16980353237) (lf 1130537658029604902) (lf 16980353237) (lf 16980353237)) (lf 3490067))) (node (node (node (lf 10134610055) (lf 3211591) (lf 10134610055) (lf 10134610055)) (node (lf 8486322021408760414342) (lf 9298122867041077215256) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 16980091037) (lf 1144031961552912470) (lf 16980091037) (lf 16980091037)) (node (lf 1908841) (lf 1130534364192292972) (lf 1908841) (lf 1908841))) (node (node (lf 1204243) (lf 3408255) (lf 1204243) (lf 1204243)) (node (lf 846771849111306380) (lf 7084369466302363254814) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 15638143173) (lf 1071941932861472780) (lf 15638143173) (lf 15638143173)) (node (lf 68727329169461) (lf 8560027921910960783380) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 7896026205551489900690) (lf 107213658914856) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 93091568025198314593337380) (lf 9371765739143089799212) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1777753) (lf 90162369658907) (lf 1777753) (lf 1777753)) (node (lf 2089087) (lf 1108015258624950304) (lf 2089087) (lf 2089087))) (node (node (lf 86441664369572614550798358) (lf 139648916504688) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 35737953443865) (lf 1144013269855240244) (lf 35737953443865) (lf 35737953443865)) (node (lf 6510321753) (lf 138004682096688) (lf 6510321753) (lf 6510321753)) (lf 3408159)))) (node (node (node (node (lf 1204359) (lf 3457321) (lf 1204359) (lf 1204359)) (node (lf 10625756967207516225560) (lf 711652309242986520) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 499763) (lf 105560633098304) (lf 499763) (lf 499763)) (node (lf 1990851) (lf 1130512371275055172) (lf 1990851) (lf 1990851))) (node (node (lf 11342651529) (lf 3359063) (lf 11342651529) (lf 11342651529)) (node (lf 57727649128457) (lf 7895981168451274506268) (lf 57727649128457) (lf 57727649128457)) (node (lf 17114325151) (lf 698140414741495816) (lf 17114325151) (lf 17114325151)) (node (lf 110016824868412175078228012) (lf 1107960283042938888) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 86321931657363) (lf 107212585041944) (lf 86321931657363) (lf 86321931657363)) (node (lf 91277957943850287122137102) (lf 1134993975838375966) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 12322920488879339945998) (lf 1062934733740933134) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 140204310323383) (lf 9076536757075279380502) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 48932092846089) (lf 819750800632234030) (lf 48932092846089) (lf 48932092846089)) (node (lf 31339772698647) (lf 1135001672419770412) (lf 31339772698647) (lf 31339772698647)) (node (lf 1007711) (lf 135248185573408) (lf 1007711) (lf 1007711)) (node (lf 8389533761) (lf 8560118003799113007142) (lf 8389533761) (lf 8389533761)))) (node (node (node (lf 4630683653) (lf 3375413) (lf 4630683653) (lf 4630683653)) (node (lf 125905692598437) (lf 7084333434206809341976) (lf 125905692598437) (lf 125905692598437)) (node (lf 1564827) (lf 116554675683404) (lf 1564827) (lf 1564827)) (node (lf 15638241445) (lf 1130531063107223622) (lf 15638241445) (lf 15638241445))) (node (node (lf 42334217805837) (lf 3211625) (lf 42334217805837) (lf 42334217805837)) (node (lf 1044936279962452104) (lf 1134992876326453276) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1630403) (lf 1130531058946473992) (lf 1630403) (lf 1630403)) (node (lf 140203773485231) (lf 9076842994153359736840) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 7822230218758660702340) (lf 107212853477404) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 62125695688745) (lf 864783493874843688) (lf 62125695688745) (lf 62125695688745)) (node (lf 102762974726248130400632852) (lf 972862741596012564) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7986815033) (lf 1107975676205760544) (lf 7986815033) (lf 7986815033))) (node (node (lf 1269787) (lf 1144013272338382900) (lf 1269787) (lf 1269787)) (node (lf 100617327796375) (lf 95663954706478) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956932425629850) (lf 1130504672680280102) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3227913) (lf 9076680890955053170744) (lf 3227913) (lf 3227913)))) (node (node (node (lf 2617319431) (lf 3522875) (lf 2617319431) (lf 2617319431)) (node (lf 88859811120682653817520134) (lf 83569326784536) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4094009373) (lf 139646433361998) (lf 4094009373) (lf 4094009373)) (node (lf 6912794663) (lf 1130537661385048152) (lf 6912794663) (lf 6912794663))) (node (node (lf 9961593105863866925062) (lf 3309943) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 59926403915789) (lf 7895963155152276619294) (lf 59926403915789) (lf 59926403915789)) (node (lf 98531217821735768159698950) (lf 1130494775330652172) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1990771) (lf 6124994653782087483412) (lf 1990771) (lf 1990771))) (node (node (lf 118207768879251) (lf 1134996726899245086) (lf 118207768879251) (lf 118207768879251)) (node (lf 12282388627) (lf 7822203208151649861676) (lf 12282388627) (lf 12282388627)) (node (lf 47834326425623) (lf 1130504671606538262) (lf 47834326425623) (lf 47834326425623)) (node (lf 2072827) (lf 1044936275599491104) (lf 2072827) (lf 2072827))) (node (node (lf 85837127663781805736280076) (lf 1135023665269669972) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 3825655861) (lf 9298023803242437673012) (lf 3825655861) (lf 3825655861)) (node (lf 6510338127) (lf 138001057775664) (lf 6510338127) (lf 6510338127)) (lf 3162391))) (node (node (node (lf 13355901063) (lf 3375437) (lf 13355901063) (lf 13355901063)) (node (lf 22542605918217) (lf 1134990677303492632) (lf 22542605918217) (lf 22542605918217)) (node (lf 4362592287) (lf 1144052852273938528) (lf 4362592287) (lf 4362592287)) (node (lf 15638241449) (lf 1108015261108060268) (lf 15638241449) (lf 15638241449))) (node (node (lf 12013707411) (lf 3539327) (lf 12013707411) (lf 12013707411)) (node (lf 8707709974640019669132) (lf 864777996316704798) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1908873) (lf 1107970729880502284) (lf 1908873) (lf 1908873)) (node (lf 139104664461493) (lf 9002758786880050085908) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1253401) (lf 878297596391964716) (lf 1253401) (lf 1253401)) (node (lf 134702322573477) (lf 94563235102764) (lf 134702322573477) (lf 134702322573477)) (node (lf 6510288983) (lf 10402267168) (lf 6510288983) (lf 6510288983)) (node (lf 1148555360443678910) (lf 7969741127546529169444) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 999886538786652302) (lf 6198808653873847435288) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 94298575369917379513745432) (lf 864791191529979958) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 827459) (lf 135250333057072) (lf 827459) (lf 827459)) (lf 3522847))))) (node (node (node (node (node (lf 90119) (lf 3195173) (lf 90119) (lf 90119)) (node (lf 35736342749213) (lf 7895909108658213191704) (lf 35736342749213) (lf 35736342749213)) (node (lf 106115288719513) (lf 9371900852629469298742) (lf 106115288719513) (lf 106115288719513)) (node (lf 1925349) (lf 1130512370469748792) (lf 1925349) (lf 1925349))) (node (node (lf 1188963496369373188) (lf 3539277) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 31338833174537) (lf 711654508132024348) (lf 31338833174537) (lf 31338833174537)) (node (lf 8523341871) (lf 107762542403652) (lf 8523341871) (lf 8523341871)) (node (lf 15906726091) (lf 1130538762373087342) (lf 15906726091) (lf 15906726091))) (node (node (lf 1220629) (lf 756688302966595608) (lf 1220629) (lf 1220629)) (node (lf 34637904994343) (lf 86868935409694) (lf 34637904994343) (lf 34637904994343)) (node (lf 128656485138570) (lf 747682759824424974) (lf 128656485138570) (lf 128656485138570)) (node (lf 1103514964915290292) (lf 7969822183543728963604) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 18143619768329) (lf 94568939356204) (lf 18143619768329) (lf 18143619768329)) (node (lf 134702591025301) (lf 1135001672419475500) (lf 134702591025301) (lf 134702591025301)) (node (lf 5973385241) (lf 107762541953056) (lf 5973385241) (lf 5973385241)) (node (lf 8523849841) (lf 1062939679261065252) (lf 8523849841) (lf 8523849841)))) (node (node (node (lf 1335443) (lf 3522861) (lf 1335443) (lf 1335443)) (node (lf 1400995) (lf 6346436649659320827928) (lf 1400995) (lf 1400995)) (node (lf 1007679) (lf 963875879816708160) (lf 1007679) (lf 1007679)) (node (lf 7852597349) (lf 1062957274601717828) (lf 7852597349) (lf 7852597349))) (node (node (lf 1006739467) (lf 3440987) (lf 1006739467) (lf 1006739467)) (node (lf 92919941079177) (lf 783712104586002460) (lf 92919941079177) (lf 92919941079177)) (node (lf 96716463925156082222497824) (lf 85221278351368) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 130307833233580) (lf 7231871349203642138632) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 99516339658901) (lf 1144021517937393688) (lf 99516339658901) (lf 99516339658901)) (node (lf 131403384938639) (lf 7895981175048344272936) (lf 131403384938639) (lf 131403384938639)) (node (lf 16309215443) (lf 1130485979774369812) (lf 16309215443) (lf 16309215443)) (node (lf 1112522164304265398) (lf 7969822184643240591382) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 119307280507029) (lf 107214061436974) (lf 119307280507029) (lf 119307280507029)) (node (lf 93694038668630720082395158) (lf 7896026214343152943150) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1827037) (lf 891802896575283236) (lf 1827037) (lf 1827037)) (node (lf 3162371) (lf 9076861025044543668262) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13221568645) (lf 3359031) (lf 13221568645) (lf 13221568645)) (node (lf 125906229502117) (lf 810731503327019032) (lf 125906229502117) (lf 125906229502117)) (node (lf 1400987) (lf 138546787385420) (lf 1400987) (lf 1400987)) (node (lf 16443547813) (lf 1098987171132375110) (lf 16443547813) (lf 16443547813))) (node (node (lf 11610988683) (lf 3195245) (lf 11610988683) (lf 11610988683)) (node (lf 11611234443) (lf 954848889352650780) (lf 11611234443) (lf 11611234443)) (node (lf 11953868503918561476612) (lf 1098963530357309448) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 139654017630382) (lf 1107962482066194444) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 30238650343447) (lf 756694358199435294) (lf 30238650343447) (lf 30238650343447)) (node (lf 62126769446953) (lf 7896161319033439420456) (lf 62126769446953) (lf 62126769446953)) (node (lf 9003002018649834406084) (lf 1130533258775068692) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7852597305) (lf 1098969576328445984) (lf 7852597305) (lf 7852597305))) (node (node (lf 1302683) (lf 1144021519950659638) (lf 1302683) (lf 1302683)) (node (lf 135801968320663) (lf 95665028595758) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510321693) (lf 972868789379727398) (lf 6510321693) (lf 6510321693)) (node (lf 3178765) (lf 9076861034940148318264) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2617434119) (lf 3178821) (lf 2617434119) (lf 2617434119)) (node (lf 100616656707719) (lf 83570400542744) (lf 100616656707719) (lf 100616656707719)) (node (lf 12953559197) (lf 1135023662652325972) (lf 12953559197) (lf 12953559197)) (node (lf 16577847527) (lf 1071984265065775208) (lf 16577847527) (lf 16577847527))) (node (node (lf 11745353871) (lf 3416479) (lf 11745353871) (lf 11745353871)) (node (lf 90673421238057828838834188) (lf 774706004842872862) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1777863) (lf 891797947766325260) (lf 1777863) (lf 1777863)) (node (lf 16577880243) (lf 747678904554356756) (lf 16577880243) (lf 16577880243))) (node (node (lf 118207768879239) (lf 878297596123529256) (lf 118207768879239) (lf 118207768879239)) (node (lf 29140480991253) (lf 810742497369554988) (lf 29140480991253) (lf 29140480991253)) (node (lf 135804116164759) (lf 1130522263792844822) (lf 135804116164759) (lf 135804116164759)) (node (lf 8389566573) (lf 1107994367903711264) (lf 8389566573) (lf 8389566573))) (node (node (lf 990895282651873428) (lf 13087146080) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 3825655849) (lf 1144013269854945332) (lf 3825655849) (lf 3825655849)) (node (lf 6376054815) (lf 118757658394672) (lf 6376054815) (lf 6376054815)) (lf 3375389)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162407) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 53330676293663) (lf 9371648634557661675544) (lf 53330676293663) (lf 53330676293663)) (node (lf 101716973658265) (lf 1144014369366736950) (lf 101716973658265) (lf 101716973658265)) (node (lf 1925351) (lf 1062950677531951160) (lf 1925351) (lf 1925351))) (node (node (lf 1188972293469052932) (lf 3457359) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 26940786647049) (lf 9371657643955939688476) (lf 26940786647049) (lf 26940786647049)) (node (lf 12953575583) (lf 138005084799003) (lf 12953575583) (lf 12953575583)) (node (lf 9224444023324234301610) (lf 9002677715489687502856) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 29139004497941) (lf 774708756306296856) (lf 29139004497941) (lf 29139004497941)) (node (lf 25841409253391) (lf 954849989938020382) (lf 25841409253391) (lf 25841409253391)) (node (lf 100344827939107644646129676) (lf 882790748645785614) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8523800631) (lf 82466593570838) (lf 8523800631) (lf 8523800631))) (node (node (lf 18143619751945) (lf 107213927219244) (lf 18143619751945) (lf 18143619751945)) (node (lf 9002857885867424759972) (lf 954857685445673004) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14564384921) (lf 127553751547936) (lf 14564384921) (lf 14564384921)) (node (lf 1040449) (lf 828753594659766310) (lf 1040449) (lf 1040449)))) (node (node (node (lf 872488965) (lf 3506479) (lf 872488965) (lf 872488965)) (node (lf 55528894341157) (lf 756688305516773400) (lf 55528894341157) (lf 55528894341157)) (node (lf 1564861) (lf 1144019866924875840) (lf 1564861) (lf 1564861)) (node (lf 7315693605) (lf 1098986071620747332) (lf 7315693605) (lf 7315693605))) (node (node (lf 11476770955) (lf 3318163) (lf 11476770955) (lf 11476770955)) (node (lf 128104447402121) (lf 819740901605031964) (lf 128104447402121) (lf 128104447402121)) (node (lf 12953567420) (lf 882790748243132424) (lf 12953567420) (lf 12953567420)) (node (lf 1957999) (lf 882780298319101960) (lf 1957999) (lf 1957999))) (node (node (lf 99516339626117) (lf 878294296783290396) (lf 99516339626117) (lf 99516339626117)) (node (lf 1071961176664260750) (lf 7822203205952626606120) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 64327135158341) (lf 85222083657748) (lf 64327135158341) (lf 64327135158341)) (node (lf 7986913385) (lf 9076861016248450646038) (lf 7986913385) (lf 7986913385))) (node (node (lf 101715094446217) (lf 1144021519413788718) (lf 101715094446217) (lf 101715094446217)) (node (lf 93696104730989123407757334) (lf 864786791067549742) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1827027) (lf 1062939682415673380) (lf 1827027) (lf 1827027)) (node (lf 3350935) (lf 1107986671322202160) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074183301) (lf 3506487) (lf 11074183301) (lf 11074183301)) (node (lf 8412490009117514285188) (lf 819738702581776408) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1548349) (lf 1144052852273938508) (lf 1548349) (lf 1548349)) (node (lf 7986815079) (lf 1044953871208480856) (lf 7986815079) (lf 7986815079))) (node (node (lf 95118293049477) (lf 3244399) (lf 95118293049477) (lf 95118293049477)) (node (lf 8633859947400709554314) (lf 85769423945756) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14295801989) (lf 698136016963354636) (lf 14295801989) (lf 14295801989)) (node (lf 7584211049) (lf 9076861010750892507148) (lf 7584211049) (lf 7584211049))) (node (node (lf 47832446984211) (lf 783715955963707422) (lf 47832446984211) (lf 47832446984211)) (node (lf 11216124835161333678120) (lf 1144006672785342504) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 9003002017000365523092) (lf 1130538756333289492) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 729145) (lf 127550328537120) (lf 729145) (lf 729145))) (node (node (lf 18143888187405) (lf 107215269527616) (lf 18143888187405) (lf 18143888187405)) (node (lf 9076626847213796245654) (lf 1144009971320356910) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8389369933) (lf 1062940781927301158) (lf 8389369933) (lf 8389369933)) (node (lf 3293453) (lf 9076861061328427384936) (lf 3293453) (lf 3293453)))) (node (node (node (lf 10134560903) (lf 3293509) (lf 10134560903) (lf 10134560903)) (node (lf 6715398561535624495238) (lf 9371900836136794882072) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 16980091061) (lf 1135024762163822678) (lf 16980091061) (lf 16980091061)) (node (lf 16577781927) (lf 1108013062084804712) (lf 16577781927) (lf 16577781927))) (node (node (lf 1171593) (lf 3539325) (lf 1171593) (lf 1171593)) (node (lf 130303739125901) (lf 783713204097630238) (lf 130303739125901) (lf 130303739125901)) (node (lf 1777861) (lf 1044920335097200652) (lf 1777861) (lf 1777861)) (node (lf 8389566549) (lf 1107966880112705556) (lf 8389566549) (lf 8389566549))) (node (node (lf 118209782210711) (lf 92369916100648) (lf 118209782210711) (lf 118209782210711)) (node (lf 64325255864341) (lf 819749695282135084) (lf 64325255864341) (lf 64325255864341)) (node (lf 9076770979996205891734) (lf 1071941933532561430) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1139548161054572732) (lf 1071984262045827104) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 18144022421519) (lf 139651063988320) (lf 18144022421519) (lf 18144022421519)) (node (lf 31339638497305) (lf 1135006070466150452) (lf 31339638497305) (lf 31339638497305)) (node (lf 17114587351) (lf 129752774836272) (lf 17114587351) (lf 17114587351)) (lf 3490077)))) (node (node (node (node (lf 1335429) (lf 3309863) (lf 1335429) (lf 1335429)) (node (lf 53330676293657) (lf 6641539518842936737816) (lf 53330676293657) (lf 53330676293657)) (node (lf 833265998702641304) (lf 105560633081920) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1990891) (lf 1107986671658254392) (lf 1990891) (lf 1990891))) (node (node (lf 11342520453) (lf 3391829) (lf 11342520453) (lf 11342520453)) (node (lf 57727112224777) (lf 756690505747988508) (lf 57727112224777) (lf 57727112224777)) (node (lf 17114325175) (lf 698136016694919176) (lf 17114325175) (lf 17114325175)) (node (lf 62129722466349) (lf 828737101985218568) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 46732801122309) (lf 819744752580083736) (lf 46732801122309) (lf 46732801122309)) (node (lf 91277957943850287122169894) (lf 86868935573534) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 52232104501263) (lf 972862741193359374) (lf 52232104501263) (lf 52232104501263)) (node (lf 140204310421719) (lf 1044917583901622294) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 31338296188937) (lf 1135014320024813612) (lf 31338296188937) (lf 31338296188937)) (node (lf 9002857885867424645268) (lf 94565516967980) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 761939) (lf 134150821412896) (lf 761939) (lf 761939)) (node (lf 1024097) (lf 1098969576328527910) (lf 1024097) (lf 1024097)))) (node (node (node (lf 2483134469) (lf 3244337) (lf 2483134469) (lf 2483134469)) (node (lf 88255274414894044026257412) (lf 7895981166252251250712) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 2056381) (lf 6443089996) (lf 2056381) (lf 2056381)) (node (lf 15906709733) (lf 972886381565771846) (lf 15906709733) (lf 15906709733))) (node (node (lf 1155085) (lf 3514795) (lf 1155085) (lf 1155085)) (node (lf 828755251310133384) (lf 9298023790048298139676) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 565315) (lf 972862740790706184) (lf 565315) (lf 565315)) (node (lf 61030076637231) (lf 9076626821371245559816) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 6641530511650192507012) (lf 810737553593761820) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 35737416622125) (lf 810740299420041256) (lf 35737416622125) (lf 35737416622125)) (node (lf 51132995510293) (lf 1130511268542185492) (lf 51132995510293) (lf 51132995510293)) (node (lf 974937) (lf 1044925280483049504) (lf 974937) (lf 974937))) (node (node (lf 972861642219094152) (lf 107214464090164) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 101717107859607) (lf 95663954690094) (lf 101717107859607) (lf 101717107859607)) (node (lf 1728667) (lf 91269867372582) (lf 1728667) (lf 1728667)) (node (lf 3547567) (lf 1108015258624950320) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1105927) (lf 3440955) (lf 1105927) (lf 1105927)) (node (lf 30239724216359) (lf 864774698855563288) (lf 30239724216359) (lf 30239724216359)) (node (lf 4094074925) (lf 7516979278) (lf 4094074925) (lf 4094074925)) (node (lf 7449927719) (lf 1071975468972752984) (lf 7449927719) (lf 7449927719))) (node (node (lf 43433863536651) (lf 3457393) (lf 43433863536651) (lf 43433863536651)) (node (lf 26941055082509) (lf 1144000075715706908) (lf 26941055082509) (lf 26941055082509)) (node (lf 12027664488512300269574) (lf 1130485979237498892) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7584194609) (lf 9002758783581515202574) (lf 7584194609) (lf 7584194609))) (node (node (lf 84023517546404981246148614) (lf 89620801486878) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12282405043) (lf 6715398563727063498796) (lf 12282405043) (lf 12282405043)) (node (lf 65426915254343) (lf 1130494776001740822) (lf 65426915254343) (lf 65426915254343)) (node (lf 1040507) (lf 135247849455648) (lf 1040507) (lf 1040507))) (node (node (lf 85835946946058649289785356) (lf 13087014990) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 35737953558581) (lf 7822284277342989189172) (lf 35737953558581) (lf 35737953558581)) (node (lf 14832803997) (lf 1107976778201088038) (lf 14832803997) (lf 14832803997)) (lf 3522835))) (node (node (node (lf 11208351879) (lf 3227975) (lf 11208351879) (lf 11208351879)) (node (lf 8486322024707295297670) (lf 83570400690200) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1564735) (lf 9372081014206750490710) (lf 1564735) (lf 1564735)) (node (lf 7584161833) (lf 1099008061853302892) (lf 7584161833) (lf 7584161833))) (node (node (lf 1543675923) (lf 3441023) (lf 1543675923) (lf 1543675923)) (node (lf 1062952877763674276) (lf 819742000042917918) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 15637979273) (lf 1130534357749841932) (lf 15637979273) (lf 15637979273)) (node (lf 139104664576213) (lf 9002749779680795328532) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 7896026202252887867526) (lf 1134999476013858856) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 93091568025198314593337364) (lf 864785691555921964) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 53332287348821) (lf 90170355646496) (lf 53332287348821) (lf 53332287348821)) (node (lf 8523800687) (lf 1108016358136594464) (lf 8523800687) (lf 8523800687))) (node (node (lf 86441664369572614550798350) (lf 139651063988336) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 4362543145) (lf 9372080995515052818484) (lf 4362543145) (lf 4362543145)) (node (lf 6510288929) (lf 134150821412912) (lf 6510288929) (lf 6510288929)) (lf 3440927)))) (node (node (node (node (lf 1335431) (lf 3375405) (lf 1335431) (lf 1335431)) (node (lf 303139) (lf 711652310450946072) (lf 303139) (lf 303139)) (node (lf 499755) (lf 1144019866924728384) (lf 499755) (lf 499755)) (node (lf 1990819) (lf 972885282054144068) (lf 1990819) (lf 1990819))) (node (node (lf 1253513) (lf 3424599) (lf 1253513) (lf 1253513)) (node (lf 57728185999369) (lf 774704904257503260) (lf 57728185999369) (lf 57728185999369)) (node (lf 1581121) (lf 85221278220296) (lf 1581121) (lf 1581121)) (node (lf 139104127639725) (lf 738665108900970504) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 117108257235091) (lf 89620399128600) (lf 117108257235091) (lf 117108257235091)) (node (lf 91277957943849737030778894) (lf 1144001175227334686) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1728595) (lf 1071941932995690510) (lf 1728595) (lf 1728595)) (node (lf 140204310192311) (lf 747680004737122326) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 84628054252200188107210772) (lf 107214061273134) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 65424767508519) (lf 1144008871808729132) (lf 65424767508519) (lf 65424767508519)) (node (lf 778267) (lf 747687708499165220) (lf 778267) (lf 778267)) (node (lf 925793) (lf 8781478932684030279718) (lf 925793) (lf 925793)))) (node (node (node (lf 4630814725) (lf 3391797) (lf 4630814725) (lf 4630814725)) (node (lf 99517145063557) (lf 783709904489005080) (lf 99517145063557) (lf 99517145063557)) (node (lf 2056383) (lf 1135023662652096588) (lf 2056383) (lf 2056383)) (node (lf 16443613413) (lf 1062958374113345606) (lf 16443613413) (lf 16443613413))) (node (node (lf 9887652997285959254020) (lf 3228009) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1400875) (lf 1144000075715411996) (lf 1400875) (lf 1400875)) (node (lf 1663171) (lf 1062934733338279944) (lf 1663171) (lf 1663171)) (node (lf 140203773452463) (lf 9003074032256896827400) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 7822230220957683957892) (lf 89620667564060) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 62126769446959) (lf 9298023796645367906344) (lf 62126769446959) (lf 62126769446959)) (node (lf 134704738771141) (lf 1130522263658627092) (lf 134704738771141) (lf 134704738771141)) (node (lf 7986683961) (lf 91262686642208) (lf 7986683961) (lf 7986683961))) (node (node (lf 237595) (lf 963877534855512118) (lf 237595) (lf 237595)) (node (lf 135801968418983) (lf 95665028448302) (lf 135801968418983) (lf 135801968418983)) (node (lf 1810525) (lf 882796796832153638) (lf 1810525) (lf 1810525)) (node (lf 3260681) (lf 9076689898154307928120) (lf 3260681) (lf 3260681)))) (node (node (node (lf 4764803079) (lf 3350935) (lf 4764803079) (lf 4764803079)) (node (lf 88859811120685952352403462) (lf 83570400526360) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8389107757) (lf 963886874932985940) (lf 8389107757) (lf 8389107757)) (node (lf 16040927463) (lf 1108004265991782488) (lf 16040927463) (lf 16040927463))) (node (node (lf 10671480971) (lf 3449251) (lf 10671480971) (lf 10671480971)) (node (lf 90671650296583557193433100) (lf 756691605259616286) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1035945575395639430) (lf 85221546786828) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7986913395) (lf 675621311187435540) (lf 7986913395) (lf 7986913395))) (node (node (lf 87421443301511) (lf 1144003926154002462) (lf 87421443301511) (lf 87421443301511)) (node (lf 16308953267) (lf 783720899605282860) (lf 16308953267) (lf 16308953267)) (node (lf 65426780905495) (lf 882790749182656534) (lf 65426780905495) (lf 65426780905495)) (node (lf 2089211) (lf 1098979471933243424) (lf 2089211) (lf 2089211))) (node (node (lf 85837127663780156267462668) (lf 1135023667417153620) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 35737953558569) (lf 9371810779537410097204) (lf 35737953558569) (lf 35737953558569)) (node (lf 8523620447) (lf 107762541953072) (lf 8523620447) (lf 8523620447)) (lf 3277079))) (node (node (node (lf 13356032135) (lf 3391821) (lf 13356032135) (lf 13356032135)) (node (lf 57727112241189) (lf 1143997876692451352) (lf 57727112241189) (lf 57727112241189)) (node (lf 4228309039) (lf 1144052852273938544) (lf 4228309039) (lf 4228309039)) (node (lf 128108541542568) (lf 1108015258960576620) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 14161191059) (lf 13087014947) (lf 14161191059) (lf 14161191059)) (node (lf 1062952877763625100) (lf 864777997390446622) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 15638143113) (lf 1130538755796418572) (lf 15638143113) (lf 15638143113)) (node (lf 139104664330421) (lf 9076545763175022510100) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 18143619768341) (lf 810742501865848876) (lf 18143619768341) (lf 18143619768341)) (node (lf 134702322573461) (lf 954857684640301100) (lf 134702322573461) (lf 134702322573461)) (node (lf 53332287348761) (lf 16844718112) (lf 53332287348761) (lf 53332287348761)) (node (lf 1148555360443547838) (lf 9002758795676143108132) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 999903581552459926) (lf 6346382606463792283672) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 106115288719541) (lf 100062001201206) (lf 106115288719541) (lf 106115288719541)) (node (lf 843811) (lf 138005219033136) (lf 843811) (lf 843811)) (lf 3211553))))) (node (node (node (node (node (lf 155655) (lf 3227941) (lf 155655) (lf 155655)) (node (lf 53328528793629) (lf 702645111196188696) (lf 53328528793629) (lf 53328528793629)) (node (lf 101717107875993) (lf 963870382258569270) (lf 101717107875993) (lf 101717107875993)) (node (lf 1990885) (lf 1130522266074546232) (lf 1990885) (lf 1990885))) (node (node (lf 1188972292462395396) (lf 3359055) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 57728185999399) (lf 711654509474201628) (lf 57728185999399) (lf 57728185999399)) (node (lf 8523341855) (lf 118757658681432) (lf 8523341855) (lf 8523341855)) (node (lf 15906726059) (lf 1130538762775740532) (lf 15906726059) (lf 15906726059))) (node (node (lf 15944596496403) (lf 756694357796782104) (lf 15944596496403) (lf 15944596496403)) (node (lf 26941189316623) (lf 1134993975838081054) (lf 26941189316623) (lf 26941189316623)) (node (lf 42336231399437) (lf 1130494775464869902) (lf 42336231399437) (lf 42336231399437)) (node (lf 1135041811574325428) (lf 8707691946493453205524) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 48930482233367) (lf 107213927055404) (lf 48930482233367) (lf 48930482233367)) (node (lf 103915996881045) (lf 1144008871808434220) (lf 103915996881045) (lf 103915996881045)) (node (lf 6510288921) (lf 108862053597216) (lf 6510288921) (lf 6510288921)) (node (lf 8523849825) (lf 1098968476816900132) (lf 8523849825) (lf 8523849825)))) (node (node (node (lf 1597587) (lf 3359023) (lf 1597587) (lf 1597587)) (node (lf 1466531) (lf 6420223625954293252120) (lf 1466531) (lf 1466531)) (node (lf 417835) (lf 963875880890449984) (lf 417835) (lf 417835)) (node (lf 7047258181) (lf 1130533261996294212) (lf 7047258181) (lf 7047258181))) (node (node (lf 5033271307) (lf 3473755) (lf 5033271307) (lf 5033271307)) (node (lf 128104447402149) (lf 810733701276532764) (lf 128104447402149) (lf 128104447402149)) (node (lf 106115624304824) (lf 137997836484616) (lf 106115624304824) (lf 106115624304824)) (node (lf 138554371817644) (lf 7969741112153366380552) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 117108525703317) (lf 734173611149213724) (lf 117108525703317) (lf 117108525703317)) (node (lf 855780147877691534) (lf 774711501327269928) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14430134419) (lf 738675560972320788) (lf 14430134419) (lf 14430134419)) (node (lf 1144050110474928310) (lf 9076626829067826954262) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 101715094462601) (lf 107214061568046) (lf 101715094462601) (lf 101715094462601)) (node (lf 93696104730989123407855654) (lf 819750796135940142) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1810643) (lf 1130512369127571492) (lf 1810643) (lf 1810643)) (node (lf 3187075) (lf 882806686598234160) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10000375941) (lf 3408183) (lf 10000375941) (lf 10000375941)) (node (lf 125905692565637) (lf 9297969744653746339864) (lf 125905692565637) (lf 125905692565637)) (node (lf 2056363) (lf 139646433230924) (lf 2056363) (lf 2056363)) (node (lf 15369543845) (lf 1130537660177088582) (lf 15369543845) (lf 15369543845))) (node (node (lf 10537246853) (lf 3244397) (lf 10537246853) (lf 10537246853)) (node (lf 15772000427) (lf 954848890426392604) (lf 15772000427) (lf 15772000427)) (node (lf 11953940561512599404548) (lf 1130537656016338952) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1144045712696983726) (lf 9002749775282748817420) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 47830836387863) (lf 878294296917508126) (lf 47830836387863) (lf 47830836387863)) (node (lf 11215908654132681343016) (lf 954855487496159272) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 8117540287063797563540) (lf 1071941933398343700) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7852466233) (lf 1107976775717404704) (lf 7852466233) (lf 7852466233))) (node (node (lf 1269907) (lf 105564055797824) (lf 1269907) (lf 1269907)) (node (lf 7010591510958326464662) (lf 1135002771931267118) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6241820749) (lf 1130522264866586662) (lf 6241820749) (lf 6241820749)) (node (lf 3195149) (lf 9076861041537218084932) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4764917767) (lf 3195205) (lf 4764917767) (lf 4764917767)) (node (lf 127005875314855) (lf 1143997876692172824) (lf 127005875314855) (lf 127005875314855)) (node (lf 16980123837) (lf 1144030862041284692) (lf 16980123837) (lf 16980123837)) (node (lf 16040911047) (lf 1130534363923857512) (lf 16040911047) (lf 16040911047))) (node (node (lf 783713206178758790) (lf 3441021) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 90673421238059478307602444) (lf 7084333437505344225310) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1908935) (lf 1130512367516958732) (lf 1908935) (lf 1908935)) (node (lf 9224480056519836713138) (lf 81367081943060) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 118209782161559) (lf 810740295393411107) (lf 118209782161559) (lf 118209782161559)) (node (lf 64324987412517) (lf 810742498443296812) (lf 64324987412517) (lf 64324987412517)) (node (lf 9076798002144061571270) (lf 1044920335768289302) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 114852565098911132447113276) (lf 1071975465952673824) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 990895282651873420) (lf 138549404860512) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 3825655833) (lf 98962489589812) (lf 3825655833) (lf 3825655833)) (node (lf 8523604047) (lf 138003205521456) (lf 8523604047) (lf 8523604047)) (lf 3391773)))) (node (node (node (node (lf 1106053) (lf 3211559) (lf 1106053) (lf 1106053)) (node (lf 35736342732825) (lf 6198817661073102192664) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115288604825) (lf 1135007169977909302) (lf 106115288604825) (lf 106115288604825)) (node (lf 1990887) (lf 1071957876786708536) (lf 1990887) (lf 1990887))) (node (node (lf 10268778631) (lf 3490127) (lf 10268778631) (lf 10268778631)) (node (lf 57727649128485) (lf 6346436651858344083484) (lf 57727649128485) (lf 57727649128485)) (node (lf 17114341567) (lf 135250333098102) (lf 17114341567) (lf 17114341567)) (node (lf 1941613) (lf 9076473698983914684424) (lf 1941613) (lf 1941613))) (node (node (lf 46731190542357) (lf 783709901133471768) (lf 46731190542357) (lf 46731190542357)) (node (lf 34637770711055) (lf 963857188119035934) (lf 34637770711055) (lf 34637770711055)) (node (lf 61028197556295) (lf 1130511268139532302) (lf 61028197556295) (lf 61028197556295)) (node (lf 7986667575) (lf 828744798566613014) (lf 7986667575) (lf 7986667575))) (node (node (lf 48930482233365) (lf 94568939651116) (lf 48930482233365) (lf 48930482233365)) (node (lf 9002857885867424759956) (lf 954857686519414828) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14564368537) (lf 138004279394336) (lf 14564368537) (lf 14564368537)) (node (lf 8523751521) (lf 882796790993518630) (lf 8523751521) (lf 8523751521)))) (node (node (node (lf 1409359877) (lf 3522863) (lf 1409359877) (lf 1409359877)) (node (lf 88253503491431971867082756) (lf 756688306724732952) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1548467) (lf 1135012667536048192) (lf 1548467) (lf 1548467)) (node (lf 7852564549) (lf 1130537660042870852) (lf 7852564549) (lf 7852564549))) (node (node (lf 13624254603) (lf 3375457) (lf 13624254603) (lf 13624254603)) (node (lf 101716168319113) (lf 9297978754052024352796) (lf 101716168319113) (lf 101716168319113)) (node (lf 12953567416) (lf 1130511267736879112) (lf 12953567416) (lf 12953567416)) (node (lf 69826572574799) (lf 1044909887320358920) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 117108525670533) (lf 774708756574732316) (lf 117108525670533) (lf 117108525670533)) (node (lf 1071961176664227982) (lf 783718700582027304) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 46734814781461) (lf 828747553519894548) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986913369) (lf 747687700647411744) (lf 7986913369) (lf 7986913369))) (node (node (lf 119309428007061) (lf 819754099167117364) (lf 119309428007061) (lf 119309428007061)) (node (lf 101717107957927) (lf 864786792409727022) (lf 101717107957927) (lf 101717107957927)) (node (lf 2056415) (lf 1071946881670430756) (lf 2056415) (lf 2056415)) (node (lf 3449251) (lf 1044953867785797680) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13221666949) (lf 3277113) (lf 13221666949) (lf 13221666949)) (node (lf 8412526037914533249156) (lf 9371765728147973521432) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4362575925) (lf 116554675683406) (lf 4362575925) (lf 4362575925)) (node (lf 7047274567) (lf 1130531064315183192) (lf 7047274567) (lf 7047274567))) (node (node (lf 774704907278172292) (lf 3285391) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1417261) (lf 1134992876326617116) (lf 1417261) (lf 1417261)) (node (lf 15369543813) (lf 698139315498287116) (lf 15369543813) (lf 15369543813)) (node (lf 62129856913457) (lf 78068547059726) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 47832447049751) (lf 810737553727979550) (lf 47832447049751) (lf 47832447049751)) (node (lf 11216124835161333661736) (lf 1134999473396514856) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 9003002018649834291348) (lf 85222217744406) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 7047159865) (lf 129749620228128) (lf 7047159865) (lf 7047159865))) (node (node (lf 51129505521685) (lf 1135012670153392192) (lf 51129505521685) (lf 51129505521685)) (node (lf 9076653869361651826838) (lf 7084369478396991160372) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6241755165) (lf 1071947981182058534) (lf 6241755165) (lf 6241755165)) (node (lf 3162383) (lf 9076870070726705397868) (lf 3162383) (lf 3162383)))) (node (node (node (lf 11208302727) (lf 3342661) (lf 11208302727) (lf 11208302727)) (node (lf 8486322024707362447522) (lf 963853889584152600) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12684992669) (lf 1144031961552781398) (lf 12684992669) (lf 12684992669)) (node (lf 15503777959) (lf 1130538761970434152) (lf 15503777959) (lf 15503777959))) (node (node (lf 1155209) (lf 3359103) (lf 1155209) (lf 1155209)) (node (lf 103915460010125) (lf 810734800788160542) (lf 103915460010125) (lf 103915460010125)) (node (lf 1908933) (lf 1130531059214909452) (lf 1908933) (lf 1908933)) (node (lf 8389566517) (lf 6125057704176870785044) (lf 8389566517) (lf 8389566517))) (node (node (lf 6715326495144419672198) (lf 92369916264488) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 64324987297813) (lf 819749696624312364) (lf 64324987297813) (lf 64324987297813)) (node (lf 9076798002144061472918) (lf 1130537656955863062) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1139548160517701820) (lf 1108013059601661984) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 86440483642843358226989070) (lf 138549404860528) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 3825639465) (lf 1144013269855109172) (lf 3825639465) (lf 3825639465)) (node (lf 14967038111) (lf 138004547862576) (lf 14967038111) (lf 14967038111)) (lf 3522845)))) (node (node (node (node (lf 1597573) (lf 3326247) (lf 1597573) (lf 1597573)) (node (lf 10625612834976808796184) (lf 7084261376612771282968) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 864792845495894168) (lf 1144019866924712000) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1925315) (lf 1130538758749208632) (lf 1925315) (lf 1925315))) (node (node (lf 1122437) (lf 3424597) (lf 1122437) (lf 1122437)) (node (lf 31339370061833) (lf 756690506821730332) (lf 31339370061833) (lf 31339370061833)) (node (lf 12819226783) (lf 698139315229851656) (lf 12819226783) (lf 12819226783)) (node (lf 68726792233005) (lf 1044909887320227848) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 83418980732527781374738436) (lf 878307490654584856) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 91277957880799342247591950) (lf 1134993975838244894) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 61028197523471) (lf 1044920335231418382) (lf 61028197523471) (lf 61028197523471)) (node (lf 140204310421687) (lf 1098960780235374614) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 48930482233353) (lf 1144008874291871788) (lf 48930482233353) (lf 48930482233353)) (node (lf 1499191) (lf 1135001672419639340) (lf 1499191) (lf 1499191)) (node (lf 761931) (lf 135247849324571) (lf 761931) (lf 761931)) (node (lf 1024065) (lf 1107976775717486630) (lf 1024065) (lf 1024065)))) (node (node (node (lf 4630618117) (lf 3309873) (lf 4630618117) (lf 4630618117)) (node (lf 99517413531813) (lf 774702705234247704) (lf 99517413531813) (lf 99517413531813)) (node (lf 1564851) (lf 7516831820) (lf 1564851) (lf 1564851)) (node (lf 16443580645) (lf 1130522267014070342) (lf 16443580645) (lf 16443580645))) (node (node (lf 42333143932939) (lf 3162467) (lf 42333143932939) (lf 42333143932939)) (node (lf 1044928033423917192) (lf 85768350040092) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 581699) (lf 1130522262853320712) (lf 581699) (lf 581699)) (node (lf 69826438094895) (lf 8707745983091911983112) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 7822122132367603810436) (lf 878307490923020316) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 62125695688749) (lf 819747497601056808) (lf 62125695688749) (lf 62125695688749)) (node (lf 64327135043605) (lf 891797948303196180) (lf 64327135043605) (lf 64327135043605)) (node (lf 974905) (lf 1062939679260966944) (lf 974905) (lf 974905))) (node (node (lf 972878684850667656) (lf 98966986162228) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 135802102669479) (lf 95665028431918) (lf 135802102669479) (lf 135802102669479)) (node (lf 2056395) (lf 137999849750566) (lf 2056395) (lf 2056395)) (node (lf 3178761) (lf 1108016358136594480) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1006706695) (lf 3473723) (lf 1006706695) (lf 1006706695)) (node (lf 88858040197222780681601030) (lf 9371810764144247308312) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 4094074909) (lf 138546787385422) (lf 4094074909) (lf 4094074909)) (node (lf 7986798663) (lf 1130534362850115672) (lf 7986798663) (lf 7986798663))) (node (node (lf 43433863667727) (lf 3482023) (lf 43433863667727) (lf 43433863667727)) (node (lf 59926672416805) (lf 6346436652957855711262) (lf 59926672416805) (lf 59926672416805)) (node (lf 12027736546106338197510) (lf 738675560435449868) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7584161841) (lf 9076545759876487626766) (lf 7584161841) (lf 7584161841))) (node (node (lf 87421443301523) (lf 954870333990141982) (lf 87421443301523) (lf 87421443301523)) (node (lf 12148170899) (lf 783720898263105580) (lf 12148170899) (lf 12148170899)) (node (lf 48934106488855) (lf 85222217875478) (lf 48934106488855) (lf 48934106488855)) (node (lf 1007731) (lf 882806686598234144) (lf 1007731) (lf 1007731))) (node (node (lf 85837127537679366701088780) (lf 116559172075604) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 31339772813353) (lf 864790090944610356) (lf 31339772813353) (lf 31339772813353)) (node (lf 16980353181) (lf 1130538757541249062) (lf 16980353181) (lf 16980353181)) (lf 3195157))) (node (node (node (lf 13355835527) (lf 3293511) (lf 13355835527) (lf 13355835527)) (node (lf 1384489) (lf 1134990677303361560) (lf 1384489) (lf 1384489)) (node (lf 4362592311) (lf 138546787516512) (lf 4362592311) (lf 4362592311)) (node (lf 13282160193960349040680) (lf 1130537662727225452) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 82814444134824463330082835) (lf 3473791) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1062944631225090188) (lf 819742001116659742) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1908953) (lf 1098963530625744908) (lf 1908953) (lf 1908953)) (node (lf 139104664576181) (lf 6789149498030877360148) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 7896026205551489900678) (lf 1144006675268616232) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 93091568025198314593222676) (lf 864785692898099244) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 5973401685) (lf 137999715434528) (lf 5973401685) (lf 5973401685)) (node (lf 115457101795695841518534718) (lf 1108019656671526944) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 86441664369572064459407374) (lf 1144052854756982908) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4362543129) (lf 864791189248278582) (lf 4362543129) (lf 4362543129)) (node (lf 12986944728738600517664) (lf 138005084799024) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3473695)))) (node (node (node (node (lf 1597575) (lf 3391789) (lf 1597575) (lf 1597575)) (node (lf 319523) (lf 711652311524687896) (lf 319523) (lf 319523)) (node (lf 1007677) (lf 954868680561950784) (lf 1007677) (lf 1007677)) (node (lf 8929278100447367282850) (lf 1130522266879852612) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1384585) (lf 3490135) (lf 1384585) (lf 1384585)) (node (lf 89462576903014139050622984) (lf 774704905331245084) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 35737953509409) (lf 738675560167014408) (lf 35737953509409) (lf 35737953509409)) (node (lf 139104127590573) (lf 7969732104954111623176) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 99516339626131) (lf 1134996726496591896) (lf 99516339626131) (lf 99516339626131)) (node (lf 131403384971431) (lf 6420241649148895789096) (lf 131403384971431) (lf 131403384971431)) (node (lf 5839167571) (lf 1071934784895041550) (lf 5839167571) (lf 5839167571)) (node (lf 1144050111280365782) (lf 9076545764274534137878) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 84628054252200188107210760) (lf 107214061289518) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 65424767508503) (lf 810743596881182766) (lf 65424767508503) (lf 65424767508503)) (node (lf 680011) (lf 90170355744804) (lf 680011) (lf 680011)) (node (lf 925761) (lf 9002839861568947552294) (lf 925761) (lf 925761)))) (node (node (node (lf 9463472261) (lf 3424565) (lf 9463472261) (lf 9463472261)) (node (lf 125906229469349) (lf 783709905562746904) (lf 125906229469349) (lf 125906229469349)) (node (lf 1466539) (lf 1144030862041055308) (lf 1466539) (lf 1466539)) (node (lf 15906676933) (lf 1130533262130511942) (lf 15906676933) (lf 15906676933))) (node (node (lf 9887797112474035109892) (lf 3309929) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 3154485291) (lf 85768350056476) (lf 3154485291) (lf 3154485291)) (node (lf 1728707) (lf 1130533257969762312) (lf 1728707) (lf 1728707)) (node (lf 139654017663206) (lf 9076861008551869251592) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 7822230220957885309060) (lf 107212853608476) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 35737416605737) (lf 9371810772940340330536) (lf 35737416605737) (lf 35737416605737)) (node (lf 119311307415701) (lf 1044920335634071572) (lf 119311307415701) (lf 119311307415701)) (node (lf 958569) (lf 972868784883023904) (lf 958569) (lf 958569))) (node (node (lf 253979) (lf 100066497658934) (lf 253979) (lf 253979)) (node (lf 135801968418967) (lf 954858784957300782) (lf 135801968418967) (lf 135801968418967)) (node (lf 6510321749) (lf 1130511269750145062) (lf 6510321749) (lf 6510321749)) (node (lf 3293449) (lf 9002983986652628320312) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1543626759) (lf 3375425) (lf 1543626759) (lf 1543626759)) (node (lf 100617059377319) (lf 954846689524039704) (lf 100617059377319) (lf 100617059377319)) (node (lf 8389107741) (lf 9298122900026426048596) (lf 8389107741) (lf 8389107741)) (node (lf 16577798375) (lf 1130538760896692312) (lf 16577798375) (lf 16577798375))) (node (node (lf 11745222795) (lf 3187075) (lf 11745222795) (lf 11745222795)) (node (lf 90673421238059478307651620) (lf 756691606333358110) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1630405) (lf 828747552983023628) (lf 1630405) (lf 1630405)) (node (lf 16577896691) (lf 7969669061156398088212) (lf 16577896691) (lf 16577896691))) (node (node (lf 100615985504407) (lf 774711505823563816) (lf 100615985504407) (lf 100615985504407)) (node (lf 16308920467) (lf 783720900679024684) (lf 16308920467) (lf 16308920467)) (node (lf 103367511432038939215151126) (lf 1130511268676403222) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056435) (lf 1107986671322202144) (lf 2056435) (lf 2056435))) (node (node (lf 103914386137229) (lf 1144030864524427348) (lf 103914386137229) (lf 103914386137229)) (node (lf 35737953558553) (lf 98962489573428) (lf 35737953558553) (lf 35737953558553)) (node (lf 6510338079) (lf 138001863180336) (lf 6510338079) (lf 6510338079)) (lf 3375385))) (node (node (node (lf 7305658333200028598407) (lf 3440973) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 31339370061863) (lf 9372080980121890029592) (lf 31339370061863) (lf 31339370061863)) (node (lf 4228309023) (lf 85221278965768) (lf 4228309023) (lf 4228309023)) (node (lf 1925227) (lf 1130538762238869612) (lf 1925227) (lf 1925227))) (node (node (lf 12013723795) (lf 878287699444989976) (lf 12013723795) (lf 12013723795)) (node (lf 1433647) (lf 9298023791147809767454) (lf 1433647) (lf 1433647)) (node (lf 1044953874094915720) (lf 698139315632504846) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 1135041812513980628) (lf 1044916484390125588) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 13745439023113) (lf 819749701120606252) (lf 13745439023113) (lf 13745439023113)) (node (lf 103916265447589) (lf 963864884029259820) (lf 103916265447589) (lf 103916265447589)) (node (lf 5973401625) (lf 101158828113947) (lf 5973401625) (lf 5973401625)) (node (lf 1148555359906676926) (lf 9076545771971115532324) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 999903581552459918) (lf 7084252369413516525592) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 101717107974313) (lf 100063074943030) (lf 101717107974313) (lf 101717107974313)) (node (lf 942115) (lf 882806692436803640) (lf 942115) (lf 942115)) (lf 3244321))))))
set_option maxRecDepth 524288 in
private def p29746 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x441a884c6350119441e329851709ad441630a86c0a2070e6c86a454f8446406a2a5c54b0b4e153a87fc06921fd20c606d87d110e92036418880c8fb7237c3ed51018ac60ee40b950ffa18e42f4848c21f212143f63408698a1f71b9422550f98aa21c8a87bc6110c2600a287ac4b7074642c486a90bda17a21da879c56302e943c683a808aa1df017486343c3877a0f0c22548db89420fea389c657096e42c42ae88770e2622b446d4273844609ca876c867010943ae2a183850e0943a601080cea1cf087c02d90918cb24242046c6830d49022e0458001011943961db8272a1c712d401984c8a1c31a0c36050df8346411a86ec65d0d81436e16786a4a1b31f9c3f9507d8596112a433d07d10cd077e0ef813ca1af00cc2b750d5843e196c12d50558cc64152869c4a10699420e10f81890736420c04550d1860e0962867c4b7043e196c12d84d9072e154439250cd85fe039a865c877217a0962864c04720c9431e25b86570aaa1362862c49b0be207f2861c8710312237c3db8088a183407443950bf8a820e1409d50bd915a20522d6c30904b115be25a862f0a6213222b6c56d0b5a15ba85dc58b2173148c2b550b78dbe190c30f50b58a661322859c3a30fb942c632b855d09b142be45f87bf81120f3e45687be879b0f3421b83ce82a7017c0f681528073087401c47dd843e1f723e8c8d90fa142b6009800f02dd42ae00781709027087c1428259210202223eec65100ca096a1cac1551026233c3ee4391872a10bc1c8501b80fa406a0bbc5a90b4a12543be417382ee006c0b9470784420124124470381f204d2355c7070c0e1c0a353c6ab0c0a1a9a410c8d71041308e37786f1184520964318824a1530afc18c50a78c8e0942852c6df0e0109d6249849704e9428e24883c6a1431874014509f81f205c2460c85d118108c610e803505b608c284ec0f90275426e07c80ab00511c9e36f87048e471c8c3078726a13312342564101838a04042dd48fb91f6216e215886310b5425e47a884991ba21227d5c7210e3e0f142b441e78386079a7d4cfa91f55425611282c5005141e602e9078a1273f5c2078134a1230e7412d508f8916129a846c65b09af12dc26b508b896e01a426c508986aa112a843c1af026d421611186690c3d420e12d90818d8a1eda83fc087100b201483ec8e10f7120d646c8834a0f719dc12c86c5117120c646f8830a0f312dc26b9077810e41d643888df0f6d225e46e88968dc7187c3af86e30b7541ce32e867c898f12d4263507191be21c279ad07120e63d0413c8f34a0e70a3c1418f2ea0e33cc47a6827d1e7941be10e8230a0db0c9c360506b84c21b02834c4b50c4e131a501c1cd140529ae0c7853314d500e61b48629007208ca833c6fd0ed9419607c8136a0c707f424d84970d8541862f8849b0efd20be249882ea0bf1d742f6871d0ef941760df847f028a07ca82dc1bf0906035c0fa50598df21bd430f41fd838a07f27d8c75d091e1dfa3d5c55f0f5e1fd23b7c7930f0631e2258c79314ed04fe3ad876d0ede1b7c31e861e827304e4009813e855f0884021864507060abc12744af896210b425747a9801a1eac3d44faf8d1214123f1c8dd0fc53eae7d78fab0e7a3eca7d4d0591f521cec7d850598e9e1ce47d6505789321e0282ac223076a0aac13950538c5208c2828c4950ef5413e1e2903ea09b0d74225504b86aa0f22824c04f0a8604ea823c0f902e91e063ae8780909f233c42750458972088402880288faf23843eb50439a4234742dd486d915a21b2820c8e1100940fe36f8724a07b03e4405c04d071204ea3d6c7ad10151fc62ef85e9171104be09787f0a0771ec43fb50398eba09d4334866d0f0140de3368272a06b088c13a503381fe05ba818c0f902dd04be47888ae824304bc0908028825304740948028a05f0b0c19641278baa049a26ec4bb09b940b625d866f09b940ae111866f04e940a623284aca04f21a43e4c8d90f91409623384aca0472074443c8f1110d1f6646787d8918f236446350218dbe1bfa80fc75b0edd40764708866a03719bc1394009801200043158699098e231c46c8868913723c444d488d8fce22c23d8c7b11119207e472881e913f22d444f47af8f5e227280cc89f116a2132445c84911ba222a808c1c32021405e43688ad101140562318ff8a02720fc46e87e8a023175c808477b8eba1dea808c47303cd403e33a822b1f05403641f88dd11cd402e1618328a0131c347bb50078c1e185435f50058c06181435f48eb83ca23aa801c6650e4123563d888d4a003118c2534fff881e129a7fec40b0fd93fee112822708953fe616182f8866303441984ff788ee22da7fac8610fcf23943f34ff3846e11a41794101820207f241ec8e510793fc625e84bf0b753fbe1a983749fdb15dc28f853a9fd70f4c1d44fe98a3e157a7f3c3791fc53f961aa8fe3858611a42254fe1837a17440ec4fdf88d604947e948b786a60ea2417c1c502be07f23dac8030d8b237c40646c38d86183436247a78f6a20ba300c7a7116e1802415c8d71055209e47888269fbb03e401441ff838a07fa7edc85f1fb323c43f848f991f21fe645a87f891df23c44774fd788121fb623084a68f6711a417a41e58f661fb2093c1c3024e07927eac6150c1a07140fe816102be1c927e9c1c303c91a3634684450b75) (q (ReplayFast.packedGroup 6 0x1f2489580bd1e5a072c0e687031e15063e7b98ecd1f8e00fc7c58fcb08d20be421c8199055e0e047e88f0b0a96078c29b818e83333dcc7da8fc5094e0a640cc849f1455063e0c78a028f8b13d47e6803f1f163f2c3a18fd10e9e0abc7e245fba08222ec33b403f89e200fa02fc1ed014a0b5401a805f043a03d40e680bd0f8a1f2c3e687cf001a200440480d90bf6085c19c906e807f3ed401f828f09f63f320c3c05f0f9e1f6c88980d8807f027401f8f2d04523f2c7da80ef1d9a0bdc7b982d5030e027c512403f9f8e00fc0778ecca2fb00f4319917906d245de43787ad046500fe7da9177007e00f43198fcb05aa41bc40388090f9221b48bc84c91e1614a40d09065039603b405e80a51db100fe1148fcb1f6a010401f809501263c2c76682f705aa28940c78f72a2f70b5480b51798a6613228bbc28f04f20a2c7e68fa520aa3f128bac28f202d45ce0a98f72a02f18cc8379017099145c6331863b04e609c41278fe5049945be323824ea2db10e417c516b8c8e09328b4c7451f89459e39f8fd0a2cb1d247e551638e963f128b0c74f1f9544fe01e84c9046614a489f515f8e863f428aec651051209621b2c7b90f6e4104362823320de096412d845506ca0afc23e87c322b7211c1d4515980b60a2489644c5807613128abc3250cd240d27fbc3251fed060607a818102a144ae033912aa09f19b48275155880a129a176c7ef03b502b617686870159454e24484a89063018c883830b10614546165861ea29f150c268514d8d1602b605682cca297161c2bd8a70a04f18ac052803705b2030481384c6a293401483951478cba450e31a867c898b14cc26248a9892a112a0e9c1d103a622a21d8c3b102e9052e0a587a8a24b126c88ec5f103fd22ae34188aaa20718bc26450fd84b642f426c50f5860e0962868c4651fa5433e24681f8a19714cc85b50c1a182136285fc5f10401369e6d28da70b7542de8338627007622ec80e84c8a163193c26b507b80c20c1c3288258a0cf189c33b5053a17a435240bc817211940e60618028902f21e440b82589fef19a41384fab94a628741028a0691e301a486748e58cda3eaa409c05b10252386328907a91bf188c88e4275838a09d246ec65321951c4e033871291b3088c81c468d8ec21a3246bc1af217d233e02b9124916b1b2c87e48ad80b64342455c4b9216d229e03490f4914b12dc85848a380d2440a450c21d20a5223e3ad906683b306f40ec41ef837e07ba0fac1bf03e91d9e3a98766846b087411a422f843a08ba119c21d0465076e0de81da83bb06f40ee41d5837a07520ebc1bd03ad131625a84c4899712d4265486387aa3fda0fbc1bf03ed07ce0df81f283e306fc0f8425d843e097212bc21f04ad136625b84d884b3087c12c47778eaa1dda26ac4b709a9136e25b84da81ef218c07b40a990c602a23fdc8630ff51fbe43187ee8f4b22d43d24883916a223a42ec8b5110520e642e88388f8321743e04877915a21da3e6c8ad0f99220646b88809037235c40d483f91ba20fa429c8e510a51f0e47287c290fb239443e485591e22152422c8f11089200646788008fff23643ff47c791c21f1a006c8df0019168e45585a290b322942d14857914e168a42ac8a10b45214e45185a28857216421547d590aa10aa3e9c85708551f0e429842a81ef1f5407b47a58fa603da054c7c3015100363d2800ca20f018c88350d580d24352853c221214d08c63168230a11b01a48464faf897a3eba82dc5e920b500e61498038a003122c8004103838e040a373c75f0dcd0b3611282cc8ef31d743bc477d8eba1df23bfc75d0efd09c6111827084df088c1374505897a14120f1c1c303c507a60e181e884a30884128424f8442093a125c22104950936110824c84db088c13644d1897213423b6c75b0ed91dae3ad876a8ed31d6c3b44361844e0d82124c221049107ee0e281fa8403071410041f9838a07e23b8c75b0ee140de03c9036a0ab01e482a505f892a417a830c75d20c140ae03e902a85fb1054230841685ef0bdc21882fc9153168c21591431151451601d90b4a0f70a0c83d4fe589223f928a1c8b510b1450616780bca27f0d8c09d42a980de0aa4872513d83da283a40bc85d102d447614c911c875f0ebc225507b843e0c24367907aa2771b5c33b489d8b4622742af503784460f1481b4275844609d40fc487190e2237c3db817f010944e611183b70cda09ba89bc87111be1edc04250e58446439244ac8e5112942d625a862721693fd67fa84a4a25712dc89551358cda0edc81f51338a6e132625a84c8a2631b3433b425b843e096a897c46d0895432e10f91070622432a893c223224d44b60178193011144ae2ab84d88b5b087c2d6501b84460edc80d51298b46227644e88dd1149449e1da901aa24b194486851238c4e192c3678676a24300cc04350eb88c212b2321c6df0c8643aa872c66d21c923063e088c10ced447e46087c0a23b1b4c33b511b90ce02220c1c0f503060552462c8e111891f3e46f87ce919b236446650fd85b218ac28490fc872b01740bf80f5072944664068348a20306ac88051178042039a1cac3a30aba0e5486a511585b21424060511380160542428c8f110a210aa841c2852105444624784aca21f03d40c181198a6600ec08c510d8d161b02868c21f05024342885c5171062) (ReplayFast.packedGroup 6 0x3afc7da829b1db2055433480571cfe39ec00d807901f209c41398323063e0ed41dd844b1f8a06147c580310c52470c04387b9203a410489f919904663f1c7e88363209106160268387049211bc381401b82a600fc75f8ed91f6a015c79687bf22d2006c015803100663e2c8b78fc6803700fc75f8ed900ae3ed40a98f2d0f7e45a414d80870f721eec82087ff22e63e2c8e188a11ee61f3c0c281ed003628c409a83430396085a8b9c03f1d7e3b6402b8fb50536021c3dc901d02a63cb43df91691fa21894026824f0c8e3f1c264852922e604ea8b4cfd10c4a00fc75f829b06c6461c3dc9041238a08cc8b451c59fa200fc75f803122d33e2c1c09168a30f00fc75f8087011600c48c38f8a8f7f3cb40a9803f1d7e3ed414d8ed900ae46fc7c580310c5247141b1838504663f1440481890f7d471676c8fb502a646fc7c591c322e619cc01f813b0f9e150c2a0807d09fd470e01f8ebf0536011c76691d110120f3c8e651bf809a19141c4824ea2e7006c3e7cf2d02a600fc75f8fb5053605543348ed91ee609d40c2913c82a700fc75f8fb505363b640aa866900ae470c7e4807d237e3f1c01980870f721edc80e90410fb613742a884e51f9642d42b78f0b1fa2054c3e780f301f23cb40c591728f9f189c01f8ebf00661324294829b10163e2c8e8913f008e3b320a9d1bf1f8e189c0aa866923863f2403e803f1d7e00cc76c80571f6a0a6c04387b9203a13242728fcb09ba154485a8f0b0f6e1f3c3ed81530b0205ec01f8ebf00ae0a6c04387bb0ffe1ee4820874f1f8a0a8c0d18f8b1e5a3dcc45081ed0686086a0a9c1550cd200fc75f80570b0a1d3c2c08fc514ea068c2038f2d1ee640d40a981ed05fe002c06c51bfa3863f243a491bea387470c7e591c50c9e00fc75f8fb505363b6402b91d98066475e04383cf117e475636b9066a387193c01f8ebf1db2015c8e187b90f6e407483884d923aa3f1c01986270aee13228eac03f1d7e193c76c80571f6a470c3db907122563cb403c84d90aa21f3c3dc9041096e0a6c0aa86690e9e3f1415183b51f1640d486f821d006222848e882ff1e160b3c76681930aee012c8ea80f3001603640f58178a3ab1f5c3d481170146072c06751c384ee00fc75f8087011600c40cd91c31f15474e7e2874f237d47463148a02a38f191c02884d09f5f02bc7d7516189ba15848b051658b1a45928d9c64f0062464e31491bc859b1a2c166513180660222302c1550e9e3f2c36085410a1f1854302870482ab143c0aa803f1d7e22fc1e79193007e3afc0aa91b31d9a22fc1e791d09f9f18a432586cf0bf6280a287cfcf02aa143c7e691c71f1618a43259130a3a300b404351cd805a472602b8086a38f3f3c2878fcd0d9a47247e591cd079e22fc8e351c9a39a1edc3628fcf02aa00fc75f91c91f4a016c2d68fb4a39347248e683cf117e3f3c2878fcd0c96055483386771f8e1884312874f00a23f447e283830546093a8e7c2a3224d47360aa803f1d7e47348c9c05d01163f2401f8ebf09ca464a8e6c03f1d7e46cc766802d02aa021a8e4c50f1f9a47247e751cb8706093a8e4c6cf1f69471e7e7850f1f9a192c0aa9067238b13b47e351bd9182021a8ddc8bf079e022a8d9d1bd02aa00fc75f80eb1db2015c04391b31f923f3c2878fcd0c9605541e788bf1f6a1b3c83391baa31700fc8c58ebea3870a8c7e251c18336022a8dfc4e11f9546f68d98fc9007e3afc01991bb89be3f1a8d9cfcf0a1e3f343258155007e3afc8dd9079005646ca8ddc51701d63b628dcc6cd20cd46de31391b0a36b1d0c7e551b38a1e3f3401f8ebf006200cc0178f8b1f8e3c2c32384d1031f13b42a1818e8a1f143c8d6c4ef1f8d144e02891708a1f3f3c2738fc90ca600fc75f805d1f6a055473c8e7d006641e4043850f0a261ee43db901d20821b1483885ad09b23e948d68f8b0c66280c8d8c4c9098e171c28f91af8a16220442b518da25646328d6c663054e46ae31d867ca3533e2c0249170a34f138c7e35171854e45c22d6c6550b5946963db8086a34700fc75f802b006200bc7c58f0b23430ac431d919f8702093a8ccc36b2331467601f80871d7d466e31984c6a31f1954016918ea33318c4119519790de1f04043519589ce3f228c9cfcb032e3dca8c8c1951ee5463e1889183810e457e840825882ab457c8c18fcd0056003c13b803f1d7e3ed41408297051a3e947e28f8b0cc6415402682731e5a3c2c1cb805902fe03d404287b70fb605542738fc90aae463627b8fcaa31706347b95189807e3afc0c984eb1f9544ce8998fd0a30f00fc75f818902fe3f141c08f0aa30700fc8c18ebea30b19bc138518385363ed2889c0572225457e01f8ebf22be3e2c1468fb4a2ff06147b9515f807e3afc8bf8fc522be3e948c0c2811f6945fe01f8ebf052e3ed28afcfcf1f6a09dc01f8ebf1cfe39ec14d8fcd0c7645c482a824f00aa01f403a8f2d07023f2476c8f0b005e05fc889d137220d289645c913a807f13e401f4a03806a0b54837480180760da4119406580ca0e6c12d47cb8c8a093a01fc4e9007d1f162348ff8833318ec126418fa2be3f2a01fcfc9007e3e2c0218fcb013e02743e280ed01de13ec76c8ecd1f9a02940c7824d0c8a457a0c7c64f1f8e3b3401b8f73007e3e2c0218fcb059e063c12786451fa215bc432886920e2))) (q (q (ReplayFast.packedGroup 6 0xcc04487b90e8640747e584c9035e1bc4514400ba2c63b640aa801b0f9e3e9432d84b7007e3afc02d8153005e02243dc87b720e2423426c800b0706459a005c5e1007e3afc017901d01a6055400d87cf1f4a016c0a980d10d5a39e473e824f00a201247e38ecd0c4e1324177851f001639fa874d1911f893b6676c8ff7a3163c2a76cd1bf22cd39fe80e805b043e00cc31387a90992131c28188578b8e146c3d88856945b18ec839815482a7006c0aa82770f9e054c7d247cf80ea3fda0a9c03f23023afa00dc03f1d7e006c7d281530f9e09ec516804d1f15259e41d83748f9f00fc75f8ed900ae259c7e38033010e1edc362801b1f4a39fc3e7504986c608ca73fc01b1f4a196c3288fc91463139c7e648cf8c2a1c1240ec031010e0c3e31480310ca2015c3dc87b720821b144508233119e457412d835308aa0c341878851103a0b8a516c15300363e9401f8ebf04f60a141448f8b1f8a46847e64a2b86c6289e0d7813892cf259c2768fca941f183c882496789de1d247e64905805e45e23e7d0f51f69054e78581531f9a3ed400d8fa5007e3afc144802f1db2015c0ef907a82a73ed401f8ebf005e006c7d28ed900ae0a040a991891f92196c1e0c8ad03bf08b440a41539db2006c7d2803f1d7e0a04017805701061ee43db901d0d8a43d42fc865b1f9213ac7e584e322f23f1a00dc03f1d7e3b6402b81551f6a006c7e681df1f8a468c82a82ab0f7e3cb47e881531e1605fc1b587cf1f150dae146863106de020c402823282a7006c7e681df1f8a3ed401f8ebf06d23e2c146815286d301348d0415380363f340ef8fc5234600fc75f8ed900ae41fc0a9422d879e021a0a9c15500363f340ef8fc50f7e3f4431890551e5a468c01f8ebf20de45fc00d8fcd03be3f1415581531f6a05545188337144e0c8c00d8fcd03be3f1482a8f2d0556054c76c8f7303f244f20efc15300363f3401f8ebf1db23ed402b829703be3e2c018919d0f721eec80e87ff07823cb40c484ef06d63f1c1b183690c663c2c116890502710f0601f8ebf2322006c7e6803f1d7e3ed414b81df1f1600c476c8057233a1ee482091991fa218dc80e815306d60da478580f907823b340c38a0287830f040238fc7121318cc89f43878bde07fa0efc01b1f9a0e1c0aa415380363f348d6817b00363f3401f8ebf1db23ed402b81550066054c7e8862f03be3f144848f8b051a020c3dc901d208208cc1b78f0b035e15bc7e5490985561f3e31d90728a27003c12741df807e3afc0198155052e46743dc90412332144a0a9c17b00363f3476c8fb502aa1efc7e287cf054e3e2c1b5803f1d7e00cc76c80571f6a05ec0aa801b1f9a02143dc815320821f3c1538f8b0c661efc7e2829714063b3483782cf0f761ffc79683691e16077c0238019019e24160e58f7303da127c10b47cf82aa18dc83947bf8c6e0aac839431f854e093a0efc01b1f9a39fc73d81df0c6646a20efc363007e3afc0198ed900ae3ed40bd801b1f9a02143dd87ff0f72410480e8e7f1cf61324294831f1f9645e4785804722e23e2c146906f059e077c874813c863f006c13ac4f71f9908b601f8ebf006614a426441df9f6a00fc75f8e7f1cf6006c7e6804722e23e2c14681531e5a05ec76c81550cd2072c7b9827503da085c24f83431f8a0aac56f415382f6006c7e6803f1d7e3b647da81550cd2015c73f8e7b00f241547e2829702a609cc81a82a705fe0c8c18f8f8b0062020c3dc87bb203a410441a91991fa218dc1b5836306d23c2c07c8f73093e0d1c11682d51d9a0f047e384c90a52077c22586398dc20d821e0c047229d0dae01f8ebf052e0daa0a9c03f1d7e3ed400d8fcd20aa3f1414b817b1db205540a983c10a273e2c1c3c63b070d0f0601f8ebf06d7015c01880830f72410411981878c6646b20a9c3bb078205543348e7f1cf6054c225831f2219054e01f8ebf1f6a006c7e690551f8a0a5c0bd8ed900ae054c0c38fc70066020c3dc901d06d50e1e153907286d700fc75f803302aa1324310863320e60a9c7c5418780363f3482a8fc500f239fc73d86390a263e2c1b583691fa23c2c027914e82a7006c7e690551f8a01e401f8ebf1db23ed402b8e7f1cf614a40a98fc70c72144c7c583691e16013c26841538a520d8c0ac803f1d7e41547e2829702f600cc04187b92082054c1538f8b06d218cc7858a0303be3b320a9c1550de241cc31b8fd0803700fc75f8ed91f6a0554334829b02a6006c0bd808b0f6e3dcc1c3827104e60bfc1cb81871e5a06148b141df808e077a0c3c1ed030d0e1e03e8fc90c9e00fc75f8fb50536006c0bd808b0f6e41c403c8f2d22563f2c1e788bf09da47547e342efa03a00fc75f802d01a61f1c125824f059e014405e8fc7096a189c26481130212259c3d440d38c42191c32291331f8d006e0a9803f1d7e3ed414d81550cd239fc73d801b1e160e1c7c580d300f2061413882731f8a0c8c18f83bb0322112c01f8fb51ee603c424f804905de28ac230824881a700fc75f8ed900ae3ed414d801b1e1600bc04387b902a60554796817f01ea241448487a9145a034c06a8a0f144e0c8c0fc4387807e3afc76c80571f6a0a6c00d8f0b005e021c3dc904102a605543348629007208cc4508fc506c60614796817f14620cdc513841504d21f3a0c2c079076a09ca00dc153007e) (ReplayFast.packedGroup 6 0x3f2e12a83a6908717444214fc98a02146a7e3c07500513f16415884a9f6b40ec28d4fa5891212b27c5c35304aa1f4c415831491f71d54388835311f5239e2338ecc90870d4c22c86f302260dd4421883f03ca239c0ee8767016a1a3c17c4f73821a0762796d00d06e93c2e0988fd291f723ec3bb4ecd891612b275fc149075139f622a85c7017639e608981dc9453103c2574a13891e40a2487c7a7112123a644087ea917b191412547ff8a0a16ea3f6c8e91102142a3d2c4890c0b0ff43f64553809a09221fdcae501762a221d0c25f064d0c1631d824a8603092c1248603001e09c210bc48922a9078602d865b011241d426c41d18c66280a0c7c1a1213d061e31d80430499060602b808282a706444008151900a022a079c047027a070c0f085ba815301cc7ee400b815213bc005403f8cb6096200dc7050dfe0d54897400b9f6a00fc75f8fc7006602a400d81511f92002c03a80731f4a3cb432d80f30f6e41c48c640f381e643f2005c03f1d7e054c0798fc70066002c7c5863300ca28a20aad07709b1019683f8a0280173f1c0a88fc9007e3afc01980a9001603cc0aa865d02a6006c15382b121fa3e947e287b70f76196c36290710ffe019412c825b09b23cb417f8301060a0e5c2a886c121d2185c0f58f73032a127c10b91030aa202a400582a71f4a0ac47e286c501e6054c32d825b07320e5c0328f2d043e088401f8ebf006612d473c8e7d039a0744785842b009a03e40ba8029034a028c7e5800d0aa61e920a8c4e7015103ce054803f1d7e01748ca40a982aa00fc75f8fcd030e3e2c054805500b2016c02e8f2d1f4a3f248e7866922c23f12054c0a91f923f340798f0b02a600fc75f84df09ca3b32079cfcd22c603cc0c38f8b009a3f340058153007e3afc15183811f4a3ed43288181117222f445f86c5106a0f3c12d83970826127436b90fd006605420c0c0a91f92054c01f8ebf03020f3c26f91211f8d06067e6800b030e3e2c1518fa50ca23ed41c080f3009a054c40a883704b60e5c209849d0dae419c0a8cfc7214e0b3c1a7414b81f60d82079cfcd01523f240aa8667003601dc8b284dc815300fc75f80a9006600bc7e38f0b030e3e2c7e6818f238d02a601f8ebf1f9a193c25b81871f16002c0a9801b02aa43f43dc87b70f761b1483887db106a13647fb83fb028244ac7e580a922ba3e9403a8325054608647da8fc5072e1d147e8864501e606cc7b9804d0712127c12882cf068d03ce00d814b03d606040a88f0b01e6074a0a5c90f01ce284c051814a85830b34225421980ea455a0e9c541101502a60c38f8b1f9a002c7b980a91f4a0a8c8b140a99f9a193c87e87b720e213641fd855b0d8a3fdc26b85e1079e22fc3dd87ff096e054c00d80d102aa1ab473c8e7d043e435423e83a1029e0534006850305823ed405481d3043102a628180a91122146a1fdcf7300363f34327803f1d7e43f43db907109b2154479681530d8a0fec7d290d5072e457417f90e903d601cc3dd87ff079e22fc7fb86051f8a437c7858fb5220a28a2766cfc710ce3f2a514ca291d9944160e68218a1d301cc88b817884333f3432781871f16054c10b8219067a19dc83386251f8e15ec7e88fcb0a7a471a302c03f00160f4c15c43fb803601cc0c38f8b1f9a43f43db86c50c9e41c426c8ff70f7a213c3dd87ff0f721f1c005815522ae0c941518fb51f8a181478581871f16054c7e687451fa219141cb801b00e63dcc24f83fb06c643a4881c0eb1d9943a624f81cd042e07ac0738011014645041284605830e3e2c7e6800b05463f143a28fd102aa006c1928669071218127fbc551030e3e2c005803f1d7e440c8828f2d1fee0a8c8744ff7807e002c0a98fa5057243541cb90df1fed44160058153007e3afc0c481491f8a43541518fa4a207054c00d807500e63e94796814921a943f60a9919c830f3f340c38fc914523b3401f8ebf02a601747da8a31806241fc8e841878452002c00d8155007e199c03b84dd030e3b3405582bb056e455c1928a310766039c76cc5ef03f928c68ab832502da039a0c3cfcd02aa006c03b803f1d7e00c4114800b02a63ed48e882bb056e20248ab83cf076a021c02c8f2c80173ed401f8ebf02aa006c3e78fa500b6054c0058f8b0062021c3dc9041030e28a47668a0323a218cc8d38fcc945303ac00d4275893617c43be418794523f240c3815500361f3c7d2865b007e3afc0058f8b0062016c0a980d10d5a39e473e80870f721edc82086c520de08cc86a825908aa0d4c23e82bf0f8620a418c8337236609d2514cfc9030e055400d87cf1f4a196c01f8ebf00163e2c018805b02a639e473e8fcb010e1ee43db90410d8a41c4837823321aa0964895845506a611f415f87d510920f6c1d4418780163e2c31481871f99002e0058fc909ca28a478591bf1fa200fc75f815500361f3c7d2805b00163f2451891b51f9928c60268153007e3afc27184eb23423f1c7e58fc5145b00cc0cd911b0add28a60058fc914523f1c518803f1d7e055400d87cf1f4a016c0a9886709ca3f2a433c02f225a219c85a4a2980163f24028864709c613841278fcd1f961d0c7e8838323a5002e0058a2d1f990bbe29b910281a715441cb90fc801700fc75f815500361f3c7d2805b02a63b648b1800b1e1601348df83811fa2093c31286471f8e)) (q (ReplayFast.packedGroup 6 0xa9c65e8e6100ba021c367911f20cd252e219844505f225e40e481c7044200a43048251130e070c21d81c5129624c44c28d911fae08144c049858866111417c81c9038e25e41108029132208a44bd843b240e0ca44c4497992f610cc22282f9038e16c421d85ab0392261490189790652088c014877f203e26643c1899492f3480c0e381c912f248744c48e711b5a0c2401a8dcd044600a4308921104e2398413b9212931325e40e481c501ce071c0e4921b044600a425c8988a43b25e40e481c519e60c2c0738ccca40748749018cf0a43b0b5416c8daca437486c18583071b9d486e2dc85b10b5616d468283092085482e0e481c501cd2616219844505f237b44c28cdc9353039c684497b8866111417c897b1bda33744c889859b3e0b6c0e381c9130a14246ee84b90052088c6da84f109de329415b827b12bd264666e8ded0866111417c81c70392088482289870052377413b84bb0a1218ac01b8de1098e027c4378ca50f82483a4c3c1c7039226424bdc97b0866111417c920b038e07244c382d705b2335c11080290c12093413b82d9097633940e481c705ae335c8228ce319b2111421d921b064e33344d483070d2e267290dc0690cb603b46488033230526a666c8445086610ec2d58327199a0c1c80f89a8a30707240e280e705fe460a4c8c24d0442182401449878866111417c897b038e07244c389910051261e36a898e930b071c0e48985130e00a24c4c1c51312261c4a580d71a1a14246665219a43209e41468ca0a43336741408c9ea42b485414782831b3948566d582791b9125ee219844505f2482c0e381c919e237344bd8029044236b416a827912be48547128221013e13bc15b52158866111417c8dcd044236b413c8cf105aa257c0e888030d8a485471e84e7242f027c15b52158392071432d8069242925ee219844505f2482c6e68cf10d5a07240e284b90976389471e80370cb601a44bd8dad05aa18cc13c906f242e200a4bdcdcd097638f4034865b0972389401b860903920714126825104ee25ec73082b3197a021c3db92178d8a485687a90cd84b2433468d497b84ee373425d8e3d00d2196c25c8e25006e322422281bb038610ec3139215242e21b443b84c9098e135c26c85c70a0e147c2f088531112146c0688307064e24cc05d897aa42f205483d80ed1a35485625c8e25097638f433982771b9a01a401b8cbd05720e041c180871a8639d43dc901d05dd482e0e381c9044600a425c84bb0c12482c6788e251c7a00dc90a8dad049a09dc15282a7197a39848ebc05d0c9e475a90ac4b91c4a00dc16a92111cc2484c14684fb1979484e25c8e250c660b5401b84bb1c7a258415692091979484625d8e3d051e22844b08809013e0f3c65e920f80ba021a905d20b240d483614785fb1141482e16b89918daa2642904c05d00c9481e30484bb0972481c16c89870a12368c12682a71c421b4c4c85207838e070c6718ce519ae18ac126827705460a941538cdf192233b4019805d0da6193c33b88bb117e40741e784c9011214a40bd8191026e333a902c06911c125e60e381c912f625e4014520385ae335a116c223038e072411682770536324402180290c120932116c1c9038e4114671864b0446480401484bb0c12339412682a50cee324445f803300ba08b2900c1c9038e41146718043009a324466790b70cee14dc45f8cf7079e1914045819119be0a8c8ff41f1828e07c2447c5d308da223a8ffc383049547f605d81daa3f7097c20382b8a3f3170405d81db11d247aa8fbc63f0c7a15128fac76123e71a242dd51f1844a088c19351ef8b8a3dca8f6d011008e47720b5c16902d600a2164c2c9065947ae2e09140a3d31bdc37d861ea3cf124c2f7816d03f94796249815f03f10b9e2f7816103f90b86173841d05c11fb628f85790a7517362e687ed22c147762eb91dca3c7175c239876ca2ab175c8aa41258bae0492197c5ed0ef90cae197843906554636235918ca3c31c243be51af8b8e46ba8efc4990efd049609291dd88e63f4a285c0b50a15476e075832ca3a70d4c88b51c5908a20ea8e1c405095d46d6336826e8207149c08151ad88ce085a8d4c467203d469e03a826ca3470cdc15f869501760b8a764c6750682403c1248707009a3b240e68efea343103c847519d891e12aa8cac5ed1f61464622a822b07de0dda8c6c12503c5243e06b83198632243c28d518b89163ff28c4c63d119f233c352500f8682403a818c3b500f240c28c3c4611d9923e63bb88f903ed460606b91168ff31fe418c47d38c82092a189c47f037e1f543e9884910560c4a8bfc8490fa91fe63fc882ca01b40341b9517386a60f6c1b95169881212ba8b3c24b22cb19143208770a2c70afc19b82e2a2c31a5c2e68766a2ab11cc80f514f88e6049a8a0c5010a1544fe28f85770abd3f0631e808c9f370e5c12a83e51f3644147e0513d891e118c25651338806129a897c40b095d446e064911aa2430b0c24c832ca2370314014511788fe17940a7870f03ee0ea4886c8490fe94416334826ea20701d41964f9184f63e4287ec26901c60c9a44cc7ef113143a606590e886270e940f68312a1d3078c17c82f3024641d2853c5e901ae07da84fc2f320eb1904127438d846e0e327fbc4631d993f7629185689fa30be417a876b01921f2a7e6c0cb2021) (ReplayFast.packedGroup 6 0x252c01581c9038a139c03291cd00ba016c68882351b811b6e3768b848d1b12845bc452f85b2252c0158433088a0be40e385ab0b6a0724297868d04ee1b6c822804d0c7608f415887c7107214246ff8dbd1a66064402d80830f6e1b148488e310dbe1c1427b8546907310cc2d5901f107122d60e18a990b5616d4089810d16fa28cc2c7854690732e143ca8b808f8f16ac21981c30b6a1dc42a687c716c22a645c28b7d0de6044c6a447c78a1237fc7168d3306da2d9c3488b688db700ac6ce805b04ee1b6c2778da30c56465c26346db8a1213bc6d1468d8a5e0b640408433088a0be434692190daa2ca2346c2d9129610cc22282f9038e16ac2da81c9208a013431d868d0db647fc3b8854d0f8e0a046de8d291ba214243e6c53716f91f1e5918b2b0d222ca236dc2d91b7237fc140899c8d1b0b64219843b07a60a5c25484a1164114be004822d069707240e28235864a039a116c08101e103062849026814f11042da90e5069500264a58015002e10cc22282f90b7216c421d85ab088216d434682350652002413b80a7051a0a6c14b852f018236bc732822d1c1d14be22085b519ae33b466f822d8c76198c872852e818316ac2dc894b0b6216d43468445087608d4194800904ee029c146829b052e03040158015002e10cc17c82d9045a1b6c3e3850909ce38623e3c5b10b6a25ec6d18dff1c32473c872902d09d615aa36dc1c31b56388402685091a7e2a640e68d8c845b08b44c08e20845b194c25b82d90d02198c1168da11bfe18ec31588b50a12187c46189830db61802116c663088216d482a90e5045a18ec297c61f069747fc373422d8b62134c2da85711b4635446d985090aba2dfa060c05109de36aa053c00912961f1c05384c10d320a3c2778cb8814f1f1c64882d918fe10cc22282f9129610ec11a832d045a1b2c01581bb03860714656862b116a142446488cb15322b843e6886d1072132c2e580d105fe03041a58b7b014e11ec22982050bd207d43f987e710a614bc0ec47c7812e252a116c1c319e6330416c8045008238a46a3850913210026222823505fe252c21982f9001200ac11686cb0f8e3244022804319c6480c66b862b069241bc462d04110651f1e36582d9069220cc4629041116a08c434cc69900a2011464f4699995a010c6d1422d99e6330416c80450d3238a2004c445087608d419482ff129600ac0049203130a18b48378807106a0d2436986cb1cca33cc27392091c810026222843b046a0ca44a5843305f201340e481c7208a0bfc0158009045a1f1a4c4c3b5215908b636581c9038e411404387b90f76407441a834905b2338c667862b120a33a411684f719d91f1e6798e2905b21424591823d04be0a8c5b08b6d07b6383a004c1c9038e4114002800901161ee43dd901d0f8e20d44c48cf3222a38a24c4c05d0d960d2416c8ce3199e3394315890509ca33a2004c05900ba07240e39045038a05ec4c4800902e205bc4cc83b51a6e0644701499980b200248e789990ac206440cd8d3a80131b2c3408cd3001235724ccc6cb0d02337c6ff800985b21424004498980b201746a38e411ada06448e78e0e930b480c66b8daf0d960d244198837118a0f3c45a8da3009e349c0458811838e07140bd819102fe36846a883b502dd203688f8086846b08d40e481c50d73039c07842358866111417c894b0d722044901823519ae261413b828f04f233b44068cd8930b18b4365802b20de201c41a80ed1312333211ac94b008a10cc22282f90d7220443659203046a26141188807118e20d445a898901da34324c4c30b069126160228da30d33142404a8b22846b011413b82351b4614245ab8309130a367211ac277008a0a3c13c82350a1238844068dbc846b09e4316827700821b2c340802b03862a6434c88cb0f5a024c4c28235146604346944811a40633cc6d78999131233040228e290a122c8c1478279102126264cc8cf303860a3454789891a8e013c714899d8a122c8a4c4c98919e526663168cf3005609dc1188809079e21b44cc8045009e33046a382770b7216c42d585b5039207144ce8181170f039c821499d831a364a4ccccf3005638a44cac509098d1ae64a58433088a0be40e381c30392411402686b91c5233cc6a3850905b2264654c8989839a364a408cdcf1cca203633182708d7307240e39045129601340218433088a0be434086cb101a20446718c91199e18ac35c8cd904e219243318ced0536480235cc2810d7120460e481c505b220442848b57130a039c90d498596ae16c421d82710cda1e045c386b716f5204616c86cb195a20446de82710cc6388414d8b2890230c241408b1e901b1b2c02680430392071c822802b04ee204416c8981195a34cc4c28dbd0612195402d8349101a09624c2c2770392071c82282a3054e37fc71081910c9646ec46f49818a1225ee3158979916a2324466c86d098d204613b86cb0d02013402181c9038e41146718c91199e18ac35c8cd9054e33b432592008d7307240e283090caa016c12c880f1022407446689050d7233a40738ccd0a2e1394672494b8866111417c81c7087607244bd8979044208a48228987132200a44a5898105b2481c6798cd906521b2c18489a6930312ec22281c3087633c47388e251c7a26041948dcd0612267405d89329303194c01b8277054a)))) (q (q (q (ReplayFast.packedGroup 6 0x428211ec53f0a7a34b41b78df482671cb46fd400999ba07240e38009047a00a430b805f000a18d4222843309ee1334099424b80ba0a4412544cd8976378425c8ddd1bca00dc30d84fb194a017433e827705620a9c6ec8db5099643fc3db8dfb0d8a41c447844cb850a092e0cd8088847b0884219844505e6186400286350d49068e4af892b02a302ec4b6405f838e072487b4009800a33740048277012e329431a867d088a10ec32e86630cc237c46da83291bc2016c9058d09014a0c448854009800a18d4222843300121a0c02f8ca5008604ce17986a480bf002432e80050c6a005400b86830c3e13dc6f284ef1bba139c6f0805f017f01743dc87b7203a41c486b90c71bea1b7c6fd40bd9aae40c46da400989de377427b8de509f6329401580050c6a11142198009009a0bcc6cf863300be1ee480e904121ae13241198df50a520d8c467405f9bca022c0cb8d7a801313bc6ee84f71bca13ec6528df119ba111421d85ab0b6a34b402985470a6600241538db50652017c2738de08013070c0048a9280bf01a40e481c5231e26a2003c1c7087611040e2817102f206ac1e440058866111417c894b000e37b466e80051bba13b402f4083900a020a02fc045194a013c6968de5032601446cf82db038616c42da805f04ee0a54148827b099a37a46ec8db521ca41543318dfb0ad6355c1398559153628d45c5811308022d8a02fc151046100160038cdd1bda252c315850900be0b6c6cf804d1a5a010c652802b098e21a443787c90f8202f40428005001202fa05ec04d1a5a010c652818d1af5017e0038cdd1bda1424315894b005610cc22282f900be010c0268ca51a5a04cc6ec819103462d8411e8b23053a37a4263886f0f8202f42758de100ba021205ecd2d098216ac2da80bd1bc9068e69684c1116904ce0998d2d09820e0c45a8b60826734b426085ab0b6a37d42a687cc80bf16ac260800719ba37b4284894b005610cc22282f91b3e017c65280530496068c099838516fa1dc436d8df4849732946cf85090c5637641488231046b233440441a38a1218ac11a817b0346355c02c90ed098d08d628481c515c218ac0e18a33027214a4265886f0f5a08c413d8db52062355c0a3818b16fe16246f2405f83862a640208d2d001307346bd40078012252c0038097197900360be805e800f0024219844505f2252c0068e2519e200ac11a8dad009a350c0038e610536092c2678e3d09e6138473844f3a4160c942978dcc89c31b3c32590b70a66139472844cf853607240e2805d0c9e021c1e780e7230622fc6e69123064a39c2125c0090866111417c894b001a38940158cf1046a36b402680071cc20a6c3138d431a36015c8e68867079e394445f913b0c9e139471e40079c4a08d46d680070c7609dc1408dcd020f198c33e40079c4a08d46d6863b1a86041c3dc87b70f7a40743eb86c5109e0bbc73a800709ce38f408c8dcd054e198c12591ff04e60d8c70683970322236a08cc1c9038a196c45690cc800f18ec003805d00b6016471e8dcd1ad61984153818509d6092c7068e5106c6064408c4107820e021c728805d09d638f211ac28d03a220241e782351cc2139c9078e3c846b0a340e88809079e47340438fcf1a36016c738920b064a3732006ccf100a2480c006422f80b205fc04141078326022a006c045197a01446d6828d009e350c01584cf099a00343dc87b7208241c4837822f23a218c41b18e611cea138c2798e3d1ca243bc38286df1cf5003604580870326017472884e11c7900264a580971296002400682350a12041a11ac699195a18b427784df197232c4369828f0c9e17ec118410792960024219844505f2003416c81c515c2070c54c8c9d040e2e02006c02b19220114021804119c6480c66b8ccf001a13ec67640bd8a8e14cc5be400d851e2284404886d216a13e46744009929600ac006800919ca02f46768623053608d49018cd7020e20241e784df09ca022c6718ce90b0a405a11ac02b038e0724822804d19c6333c14d84e519d242d40c9818190de1f0404540bd801a00242738ce480130034004894b005602f4676865d030200ac05e8ced00ba021c3dc901d208208d466b862d020d08d60e381c9208a01346718ccf0c56241427b8ce8830333b413b828d2356335a083d20320de335a060c05d03920714073832501823362006c009129600ac219844505f208d40c0805d001a02f468b920b064a3724060c2810cb6460a05ec05d0da6188c14d864f2379003602e84b705b200ac05287c701823884028804f1b5634fc10e828d0462200c4038809001a1f241e780bd020e020a3e3c6d30c460a6c32788c12399060601587c705b238e4369829b106e1ee4407883306920bfc41c804f1a6e482c688907b030237040bf81910cd240d46b088c3876a380a41cce190a122e0a41bc6230b72071c2d885ab0b6a072480e90410462369c82289951c311f1e16c81c30392071433384df09ca1f1c41c80e7064a20dc2848a9915c22e0c5c086d3040e363241bce211b7a0a6c29747c785b203043e38e2105fe1b4c14d8349239a0f3c41b483985b2343468b85090da62e0a3e3c057018238843e3829b060e457484091cc8f8f015c7108dbd1c3a188c14d827100ca368c151874f1bfd14be02d8651230508d6297828d0c5a280c40483cf0012) (ReplayFast.packedGroup 6 0x128c3e3483184ee0a0414b8dc921ca38223e3c05d005a021c87087bb05fe20d41a344a389463632266c4f709991eb613b867c899b19742798009000a10cc22282f30c8207240e39045059e19f411c82370d06197435084cd0cfa09dc0e38433038616ac2da86c105fe1db43828547026a05ec04587bb106a0d243cf834689e703040028433088a0bcc2798cb88c430a9c33e44f38cba190433e84f7196a0ac4192c74d1951030600481c703921d24310829b10624114060802d064a1f1c279864f00ba41e404387b90f6e1eec1e7901d20e220d445f852f0f5a20dc89191071a1920de8ea8e288f5b17840dd81c9038a034407382ff106e0d343678c8b1c52189c26484c707f7147c2838856869b070c0e28349069a1eb416780bb07f6083456648379b26448c6c247c7864a18840048749106207240e3904504420a6c25d8029009a139469d87c70f9339548918e1c8c9b015c2728d1489e700b40e481c7208a0a6c0e28e411c32448c31388bb117e40741e784c90116021c294817b00b601642798dc11ac234dc0b7819111850c963a488310c9a188400480c1000a07240e3904510661a0c32082210b6210ec1928e350976199c30f84dd0d7e1c543be43258d06190414d84e50dae1f2432486510d82370417f83251a2247343dd883521b60d22419ce1d09ca3862326c62100121d2441880c1005a07240e390450536193c02e80870f6e0f3c3629071117e14bc2a8864d106e189471688330e961ccc6ff8e310cca23c489a8dbc906f193c89d464d8c4200243a4883101820a6c01691d6818307240e3904500120a6c002868f19d2338c019864d19e613940608ce50c9e01740aa464d80120014367864c818300cc2728ce500ba193c640829b037641e404385e10f72030480e8ccd0a2246da418c0090dae0024310829b0e9220c4016887110d2139441b8da890e3193c02e87cd010e36a41e788bf20ce13b46d1483180120a6c67484e5106121a614d86730b7216c42d585b51b4e28c47e7805b00ae01647208dc11a2235843e79157076a0aea41cce190f9a368a41bc29b14623f3c02d80571caa37141a58d1490671ccc39f8e310dbe38b2326c29b106612ec0e381c904421904822802919c600ac0268ccf0c9a022c117817b012a334a326c7b9079e407445f82ef2246419c67b8cf30c9a19443418cfb19b21b7c8424833838e072467288310c9e01748228ce300662034833483199ae33943e6c05d23651f26016862720ce22ec45f901d079e132404580870a5205ec02e84f31a6e06346c347c7917e0f3c045818d1b151886004862119821b3c21981c30876071464e84ad09462bf4559820718511eb60e181c515722c141038c428e4f0294381c5171061188600286831922188465680370c4e1d2465a8009088a10cc2d586d709ca32c4327870320ce22ec45c901d20821b1426486990a52327c11086410d4a1a843b687270cca04fc36f87051fe625ca393c64f0b6210ec3be86bf0d8619a417f8ca100d20962381c5b1087609dc1418299194232a433490e50db71df435f4699851e4742310cc910012001422281c70866072482282f3193e0a3c7e78cc10bf71a0c31f86a48ac3013c381453f8a7e19a43328dd48a7f3a0c3368dce8a5f017426c44f3838e070c026813685270e2409e42438d0642120d1c1c3038a23fc4818205122d014e25c84bb09fd002602980090e9237a2099c56b09b9014e0048de91bca068c02980bd1bc204cc27c8ca4826709dc0158295053a0a2402e8d9f1bb236d402690e51a5a37ec099817b0356355c11ed137114904ce02e802b038a26246ab8871114902f62728de4812b071c0e2856102e1014e6f284f9001237a40d18133012a00ac6f28ca5017a021c3a580531bb104ce31386291bba01446cf40538f72410480e802b0e6637ec099823d1bba014c0268d2d05de37d436f83830e09014e01581c31b3e014c5158232847b00ac028804f1b3e34b4119836306de1c9c6fa4133a08240740158529099237740288d9f047a08ca094c24305e502f60e381c500ba016c02c8de11b6a355c2b08179078a0ed46fd873b1bb102560d1802b002a005c6f280091bd200140e481c50c4218fc320863d1bba367c6fa8133012a329402982930a5204a4264886f0f821eb48cc8dd9010e016c02c80bc899f017402d80591bc236d48938d56852732946cf81c305262024119919906c6289c6ec4293879e021c02e84e51bc102566fa8d9f1bba10cc2d584410b6a0104696854d072614dc1b78095166504ce6cf8df505260a5413e8dd9194a36d41548132834737940e381c9034600a430481c9038e37940d18029097637840048de909da377427c8ca500ba189c66e80370b5616d42678529099221bc3e0808704ee0a7414a84e11bb2367c8e5854c89c309dc14e82951bb2467c6cf44cf9bca00246f484ed1bba07240e381a3005213e465284cd19ba133c6fa84e104ee0a741448dd91b6a439409944e1897637846f284f9194a017401b81c70386021c3dc901d05de1d1469690871bb1068e0048cdd088a10cc11082f31bd208846cf82231b6a09f40e184f9056e068a267cde909da377466e870509f23294267874b1bb1133e1b18627006e071c0e2838311ae367c69682950466202439983cf1bf6022c880817f1aad13360e381c90c36)) (q (ReplayFast.packedGroup 6 0x88c179921512be011416a80ed0446336421d91f1199a0c1c4b14045838624ac110815119ad00360068097000d003600680090392071c014818f053218240038005088a10cc21d81c501da13e4022809d05e6093c02f8349039a360425381a30406083c1088afa839b16ac2da82af070215143e381cd1b161d0c6ca41cd838a07346748a6b0a66081c4ab47c79a761d0c6a4434999c637fc6c281cd070234ca0c7c00d00121b5c4b940458c2e1824352400d800e063c022800c831f1eb46768009088a10cc110801504460bcc6d5921505aa0d22006c7ad19da001c0048005088a071c21981c303921f1c0768d17031e36343ed805f05e636ac00682d51a7e24c4020802880bf11140e381c3087607243208043049e017c014893f06760d144998937064e1e94139400da42a36ac334828b001a38240c28d668fb7071c0e481cd1a7e0104014860900821a0c0e381c30b5616d404e8137026a13e42a286fd0d41063e3d68ced000e03b468b8005088a071c21d81c9038a36343ed81cd1a7e010402f802921c2251c19381ed040609cc6b3890b02ce063a3edc7ad19da001c0048445038e10cc0e181c9125a00a402182f31b560b5454747c78f5a33b40038009000a1f1c41887ad1cca0024222843b065a345c18587da906303b400347db8f5a399467680070012111421980ed230a09c468b8e3900be145c02182f31b560b545ac47c79cca388422281c7087616ac2da81c91b920ca418487c7242a09fc3208043049e382401482af070239a42a68d3f0a6e26823e3c1c7038607245488965005201046c681cd1a7d1eb627d8006846b00dc16a8633046a41ba393cd9d060e340a389c68321b91a366ce921520f636aa022c1c7039212e402280288bff111421d85fe869b246c49d820312b10d260e381c912be258401441338b7211142d8843b0b5616d40e481c506522e1a060cdaf1c1e0da46a340a79a76066c69740078182002400380a719da399465c802d069a04cc1a48dc90502016c262c1df0b590d2625d81c70392088c014804f009a38846d5828d03a220241e784e5011639340cb8d8c82670d3406080a71972001c69f80090b6216ac2da84e509be151c1a4827705020a5c4188dc91c1219bc89381328693002467684df1c42139472685330d1a36ac0c98e650386022c3dc87bb203a20d4262834901761b4456343498392071c25d82210052399400483492416345c1858b5b04722cb21a4ce6500120bfc1a4468d805a0a348bd434d8182029c65c800919da001c7328445038e10ec0e48e3900ba1a3417f832904460d3425c9045005236ac027828d05aa34fc2768e4d225a1eec41a83498da20d221a6ce651c72194c65c805d005a13fc6c68713010e1eec41a834c8e2701740e381c5051a0a5c4188dab1c1239b43898d3f031a02143db90710a5e22942a88d67076a05e2389c1c7038601341c081af02691b6e14b8e088d1b030405380071cca002467681c9038a1c9c0738d168c4333646e78dc10e4e3412053c0a701e117fe194920a899b00b40198ce2814f10cc22280a705e6001431a8007099913ce331849e899b0724222843b038a039c0c183288947070c0e28b5f17622bb45528bbd176e114410291f91789029e0e481c7000a18d435286170c3200a4015860d09de029c0038009088a10ec27b84e701e2482c17f83290306127c25184cd0bfe1eec279883519ae36bc6ba834d8da20d322ffc087011601740cd8e3489e71eec41a84f319e61b4486944f38f7620d43dc904105aa05c41a486d11c5113362518cdf1c0637fc6d0805d0c660192251c28d052e368224fc2ab0cf90e5628b84e71961029e0048007000a32446568cc10c6a111421d85ab0b6a029c0c18ca106520c241ca82b123fe0da46628c970a9a14dc5ad8bc106822cb21cac635030632841848ca9086610ec25486d109422ec20c1c6630c41029e6608635014e060c3d68c9f014e0b541ca8ca9086610ec25486d10d190e562d885b5055643940c284f71992326c2b58cb50ab22c920c1cc9f05aa3304222843b19420ca418486d116bd029e64f86490cc61984650921919620c2403481d10f6a0962003c005000e44240534171851a0742053c005000e17ec060800919da32e4710802d014e05c46d581d10c6620241e78065239a016c68b834b1b9105c6320808c82871b144568d16814f1a0c13b8281051a0a5c6e48dab1c12088c3348641130e029c00b861e800f00140608009088a071c21981c9059e0bcc82284f3099a33b4710802d000e39340a1827705020a5c4188dc91c1239b433487cf04e6061468b83971ace015c0c58559010a1ee43db901d0fb615bc0c18e69237e34fa0a1c2cf0d06190400381c9038e41140168221028613fc33284bb09ba187c38a86be8287393434185b1087639b406c8e390cce1b6a06cc05d20ee43ba003c02d0392071c8228e2109ca38e402e80d90c92017c3328669009a39b46e48d3f05020e540438d670f6e001c83885510a5d03662728e3900ba12d40168683094639b40b8827705020a5c6e48e090f9e09c413981851a2e0bfc1cb8d67014a2294439887510f21f443e086bf01b202143b981430e2617fc3d441718cae01740e381c5010e1edc3dd9071106a1b04452852f05fe359c2a8834702e206ac6c6849f1c11128e2728e391062) (ReplayFast.packedGroup 6 0x18846da405f8b56157404882770462003434d866300be18d4003800f049e0e0c30684330eda1e6e31a86a080bf1e6c02f8db48f370a041428dd88d3709dc8a14231809208c22aec0910aba09dc33191428cff111421d91392206439224fc6630c6a127a2aed2191b6a367c13d8ca4809f18fc6d4804f09a2150c1e0c7431b610d963c58c5a8693163426e42938cd24382118c64105e2093209ec13d032f065c102820d1275065e49b8207139104f60e181c50233254c494821312b1042e21985ab0d4e1a9431e876c81e715745dc40b98cca1b02048c0ef0122001a002c005197a13a471e84fb1cc2193c27c8e51038e071405c886520e244ac39c8d6b1cf61d3c0368e0d0772069c0b740b9800a32f427d8e6109f239441b28e25023236b4319803d038e070c26491790a52350c0208137035a19fa002c3651c4a04646d68633007a087425a8c890376001471e805d01e61ee43db901d208241c426484c70b8e04f42b984f71cc2193c14a907909b2129c11985e10a02147c37888552362224c05c853b02161ea209ec3651c4a04646d68633007a03cc3dc901d099214a43db90712082001471e80811ca213fc86b90ef1cea39ec31b865f0dbe19f43828277209103ce0028e3d00ba0d9471281191b5a00f4043828d1bd900161b28e25023236b401e84e509ce39447308295000a03cc04481971b2103ce1188d43023236b42738e61052a0d947128633007a11242dc81c7038616c42da87b9203a410426482330a520d8c09e80f3069100161188d430976015402d8dcd0a0e011c0024231823236b42738e61052a139472883651c4a18cc01e8193030245e208cc119001e0124002411986ca38941188e6109f613dc2738cbd1ca238f4019805d05260f041b491bf1c1a09dc153819b023202221e0c2311cc213ec65e84e71c7a01741b28e25006613dc7288d430d3609dc153912d023337b46e687b707821b1408c469b8462398427b8e5105260d942da85ab0a8e18ec219824f0706383439e8e7b0dbe407c37f42938462398427d8cbd09ce38f402e83651c4a00cc27b8e511cea435c43787c10526350c0c98084852713dc7288e7506d21d1c7064231846232f427c8e510f3608c465e84f91ca20abc33f423186ca389431386730442071c0e181c900661a6c71e84bb09ca141c0148e510462015403d88671ad6350c0c580890f72407426490d70a520a4c73a469b8d36193c1b28e250c4e1eb43e391cd079e22fc33b86d71bd91f1e05a836500ba193c7128033096a32240dd8d1b010e41e40038ded0f721edc1e7807300ea1b1483888bf1ad6373429791230fba156c2f0814d1cfd1eb667887ad01d6346a299c2ff0a651eb61b28e25191206ec02e8033010e41e43dc87b70a2a144480e9071236214ba1b2c445038e10cc0e181c909de137c27684f11cc238f47288cbd0c9e0d94678804b019e03ac68d8d911bda0bd40cb829b208a022c3db86c520e241ec8958dcd00f235aa1b2c4f1197a13bc73083650d370a6c6f6436589e232f42768e510d36350c0c983651b5a07240e39045005a137c71e805d09de398432780890f6e1b14838912b1ad601cc03c8d1b1b9a41ec6f6469b86ca36b402884ed1ca213bc73081c703861d0c73a854305250d962788cbd005a0d946a1804f09e232f401684ef1cc213b4728869b0f371d0c73a469b86ca350c2778e6109da39440e381c30a8604f41c2867f8e9e38321b2c4f1197a13bc73082950c52137c71e805d0c9e13b47288c89037644b43db87430e9e1ce48388e751c1a39ec297912b0aa20d9489a8dcc8a671b1412c43c18502015432d80091ad601cc1e08d1a8a0f071c0e4822300fa00a2253c633007a41fc83743d184f6021a1a4c00f000908c66e682891cc1078600780e6839b188c1448676833301d4073418f9c8235b46e780091ca9054603e9184812f025c6da829b1b91025e14082891bd1017e14b8db8801b001c0068c9500ea32840398c9b02a2066402f82b119520e6c6488ca5012e32f416c8433088a0be4220843b078e038c5aa8b71067a129c5b5405f800e003c652800d192a01d40a88433088a025c17c818f00aa32f464882d900be197403b8cb11942196c21d8c9f0c5a08c440188070d8a231c12c82ff09de1b04656867f0a1212b434d8b830f362dd20ccc007001e32940068c9500ea05442198445012e0be40c78055197a324416c80771962328432d80731936071456b8199193e08c440186c520e243540a784d8831f09dc0cc921880bf328465284450876330419483090d96017c13b81a2812f0544003800d192a01dc65880751942196c0398c9b194a0154222843b0c6a063c66083290612025c32f867d09ee09dc65a85ad217a44aa0c7c151000e003464a865d031d068e18491190b59063e34180e30d810546003800d192a01d46508ca5192205441848cc105fe32e41418073193601dc2228433193a063c17c8cbd05b21b4c0e181c515ca2a7c1038b94831f32c434188a70d8219946644151992a01d46508ca519720a0c03b8cb10cb601cc64d805504b220543628877117244ac65a84ed23aa32b204bcc9b194232c42d8843b088216d466483d10ae215741d18ba480bf066490c8b1e808b141c42a400d81a203c2004c18b0aae0782003c00709e2027c3d6800700121114219800d0442))) (q (q (ReplayFast.packedGroup 6 0x29c6da805b043a011c69688670179087602f81c70386072401480cf04420b3c085c4a71b3d029e075921b014e015c04380f38f6e0f3c36288bf22ba03ca053cd05014e016c4704095812e000c25d85070092011c03e862700be001404a821d1a5a349c8918d470d060d2c67f8057094e0b3c085421d80be000c25d8507012e011c0248627012a08743dc901d20820bbc8a2822d00be00142728da91cb208be450863d059e0232116c0bd098213943e4421d8976141c02380490c4e025403e80870116015c0c9818d0c9a0d2c05391231af5029e2dc85b10b5616d40759042812b003c0e288bb117e407482083cf0992021c045805902f608746918989012a029a10ec21d102100e60e28da31a6618a4714864b0cee22ec45f9041079e00e4045822f1bfe05ec4c48d5c843b0444119404f9b4634cc320823105e209441c082b88007025c00280030d0608b4027802b006600c401780050386072406782f11b46349c31f84d109da150c1e08da8809f190c02f80050386072434d805d010e1ee482080cf009e0b3c450855a809f017c02e80870f6e1b143dc9041203a001434180b5038616ac2da81c9019e0b3c17888a1043a1a346d182230cd212e431f84d109da1a8402790590a911a6e02f80050386072407580cf1a220b3c17880571b4a021c40288a08c87001434180c90092011c02580b500be071432187b9010e022c02e805b00b205ec70c8d371b4a37046b0862702a62624701464380be001482086431a66368c31482330d4a0dbc31e8e2c8c874074002821d1a6e0bbc72284cf8c7a1a9210ec627096a017c0dd805d0c9e021c83c87b720e213643d687570eb2320c10e8600845b017c0028de100ba04cc04387b92082042c02f8005059e0bc44508d9e8267070c0e4822c8007025c02f81c7038607140998223099e000c3218e410c961b3c34d91230c4e22ec45f901d079e1324043808b0a52015402c817b1ac205bc1da8e030322432469b469b80be00140e381c91c3212e402580290d3601548c9464380be00140e181c900ba193c83c80870f721edc1e7901d208241c445f84d90e061f1c32188a10f9b0b3c06747ad8bc2189c3d684c68f8f322c2f080b50376012c0248e291b5e189c8cd87ad8a0246c2381c05f000a1b3c28b91230f9a156c02580491071156e075855a8007088c02f8005038e070c0e4802b000600cc01886430d9e1a6c381855b00ea00a425c853310711a6e2dc81c30b6216ac2da81c90a66369a321c1c3039214cc6d7455b838607242998d02899f025c02f80050386072407584cf045b00ac2ad4133812e017c116805b026637846f888dd01d634222adc0311b3e14ce17880ce8347016c007802b230504ce116805b012e02d402f81bb0346322c299800f005601240438daf061e04ca299c1a31916016c05a805f000a06ec0e181c9019e03ac1788d1d103a36ba0d1c05b00be070c0e486cf0b5a068c40a82cf079e021c01580ce845b025c02f8005038607246da8dc11b9e1b3c3e68d9d029b0bc402480ce812f017c0038055012e08b403a80730a661a6c0a68db519b237046a9802d0c9e021c3db83cf20e222fc89580f309da37120a6c05f000e08b403a8533012e1a6c03980550ca20534266802d005e33746728cd30f5a33cc66792052106189466f864319ed0536328800700e6015402f80870f6e0f3c36288bf22ba05341848de11aae41e400486b31bca13b48338ddc829b001c02a805f0ca2021c3db86c504b641c43dc807500e603440dd8e411ada322c0c784b720f213642f0855b029a13b473f8e288d37001c02a8de919da3724732802d098914ce11680050d06001c0398075012e015402f85330d3633946e08d61005a021c3db86c522ba42cc17f80b91c911a6e02f800700aa025c116807500e6001434185330d361eb407180b88d37193c002868301a2017c2d8843b005a021c83c87b90f6e0f3c3629071117e1f1c6a9915d05fe1a6a3e3c64f09b2178425b80050d061ab402f81bb114a44ac2ad87c722ba435417f814d0172323c72e8e7f09da38c23e3c05f1b6a371427691d51b7914ce71c8ced1b92359c016865b114e021c73687b70a6602e23d6ccd319b2229c67d46db827e16c421d877c8d371b0c05c877c8cff196c4564621915639a2270cd03220e36ba267cde11a1237a46f8864b0883145c83c41858caa16b412c83111a1103ce6e48dcf224636f206dc6830cce1b0204bc00700ee08b202fc00504ee017c0c28097088208c4003807d04ee017c0c284410c8208c4003800f0c42093c1c1809700ea01e422285b1087616d4267829b1c72359c68b84e101b619fc1968e650ae239b418580f289c338e432084330b56145c2708e64899f017c0c2809704ee1104118800700ea19040078621049e0e0c03c84330b56378468484cf0a2e37c4270c6830eda1a82220c4411bd20a546cf444185360a346d5418580be024413b800d194a32e4118828f193d036e341805f04ee11042da80970cd218840c284cf05360a3471c8d171ace36ac02e86410462001c676801f001e00b40529085049e0e041c18d3f0dce05fc89c82ff01b61f443dd8084899f017c31082771aae37846f484cf052a193c6cf84d70c8208c443c800719ba1f04007802d010a13840bf8d2c8c43188414e829b1bb1188636d8de88abb) (ReplayFast.packedGroup 6 0x2fe2d880a50b5616e42da8005000600e42778e19009e339403b80a700be001c02a80870f7241040b88da70f6e1b1431a80bf1c8206140c18dc0809f017c00281c3039203ac0678d1105e2015c0278da4814b00140018039014a029e01880330386072427784cd0a66368a052c05d0072000c02f80050386072405280a709de03ac06782cf05e2021c3db907109c2129c68691071c5103061538230814f001400186350d061a84001865d000a1a0c05280390c6a11140e1843b0392029c36082ff01d60c9c84280cf0972017402f8005014a021c3dd883500ee0b3c1788347093a03046c284a71ae903060e1813c814f1974341861b0c3a029a052c0050006001c00f801d014a1a0c32e80a70181036634184330b561b6a060c007000a000c05280bf00ea18d432e868300ba017c04387bb106a1edc3628077088a10cc35182cf05e61b0417f8347007e451c15884a11b7102fe32e8683088a10ec83691470cba1a0c8358006814b017402f80870f7a213c3db90710d8a1ee400384b700ee00e400280030c6a16e422285b1087616ac2da80d9065a02fc3318079021617e42fe865319e6410c6b68065014a13843d482a7063e03d4137836301820e5c0c488da8217017404387b720e241e426c810b1ada155c27b8e548217145c68084f70aae345206cc05d010e1edc83886c5000e01d403980d909b2042c2d68d5309ee155c6e2410b800e01d403984d309ee063a06cc6530cb6373a05fc4d30aba486c01f409784c20c9a03bc005007201dc6f0805d000618d402f81c3039213bc6ee84f7012e033c16782f10215025e6f280331bc201742d885b5000e021c06c87b7017e37ec36290710cbe23c433e8db504ca01e42b4872480ef000c0a9809700ee342421d84bb0072141c22283271b6a016c001866100be00140998cdd231e050a099c09700f6355c0c5843b097600e4283844500ee0c9c6da805b00061984002805f026602243db86c5030a050e8708df0812f12ec01c85071b6a016c001800709c608746ee4039801e001c02380971a5a01246cf804b1bba000c02f8005007237840a1849f1bb245f40a9c4eb1bc9050e04b80391bc2003c003804b1bba01246cf8633008e34b4015800300be36d402d80870f72407427589051bc900e60078007008e025c69680491b3e012c6ee802b000a000c31a805f00ba00e46ec849f02a636d46f885ff11ba342204bc00f000e0124023804b0056000c02f84450876025c0d1866302860c3c196827105560d2402e834b06d606441e0808900721edc83884e0878338a48898d0c86d7003c00380470056351c0418cfe8697383c68580838ca6110201cc0390322020a1a4ce191a6e369404a8e02861f003c07580068467084c10689f8845f081c4ff41438006068c33180050c6a1a0c0a141a38346025c00280030c6a017c0a9800f1b8200ac6e785ff0ca6110468241a3812e003c001805f000a094c02d81a30bfe486c11787b70d8a16b412c865b1c8108be0158086845b16c421d877e834718d40a9c6830cba050e0a186a0829b196c40b41438d06005400b80a7886616ac36d86be812f139c00140958c66054a01cc6331001000e04b805f000637a401c8e210066029c6e4814d1c72025432d805b010e068c0a187b6812b000c0538dc900b6025c6f480391c4200cc040805f000a02540438dab0f72190411882f104a2407415c8381070634fc1778e68829b000c0538dc900b6025c6f48005038607240a6800f012a14cc6d5414d8976000c04b81c7039205346d58221009200a20a6c097014e000c6e48de900be016c01c8e210066021c3db86c50b5a399433387b92082407404081c3045218cc04a82b7099208cc0238d3f22f204440898e4d069227ea053c003012e37a401c8e2100be071405384bb0a0e011c0248d3f1b5618cc0a9814d1c1201646b3898902f606ac0458e4d0f724074482414d8006025c6f480391c42029c25d8507009236ac31980471a7e00cc02f8005010e129c3dc82cf203a410426482ef046614a47348363231103ce30a86a4814f00140e181c91c72029c0a68daa814f017401c8e21012a011c69f863300ba00cc02f8005038a021c0a987b90f6e382480e904120e213241779179046614a47348e4d06c618f438286df1cda22946b381ab1311025601c8e2100be013e0e181c90f9a129a01cc05f000a071c0e181c90972012c06782cf05e236ac01880391b92088c28380291c72015403a8079010e345c6b387b90f6e4104838906f220e22943188e651cda14fc31040398062016c04387b90f6e4104362906f0bf222b40758d168007025c0408005000612ec01c802b006600c4017850709be013a01cc003012e001404a8039017a029c00284bb09a6017c283834b0096011c0248d0d1bba34cc6d180571066021c0c987b906d641041178e2c8073025c00180950976017c07985070096011c0248ddd1c521b3c01c40f3812e000c04a805f09be36f4075805b010e377490d80f2814f001405a805f0376070c0e4800f00aa01f403b80cf05e2137c6d18087190a36f41878d0c812b000c04b805f000a11140e1843b0392130404a80a7001e015403b832701b6033c16782f1010e129c6cf872701e5029e04a8003012e001405380bd888a10ec06d80eb064d029e04a86270982000c25d809700be)) (q (ReplayFast.packedGroup 6 0x21be367886e82db17bc0b68200918711f42428c0c8a871acc2a148c196321e2458a48b58f122b32455c70f0a3e15dc0a7855e914b18fc16e47dd8fde1f72449c5a50a8d21d62d985a90a8d1b3e3c686ce8f0319743c048718e1e147c099c5e502650e162e58870852b47741c291e284fb09f47c18f911d5d09f613e8289052a3de21eec3dd106a2cea438c10f03b121be61488698f1230b242bc75b04ea41842f886650db517fe2ff8b3b07f2294a3edc75b08d2129c17a85ab07061dc21bcc46906f21f6a13ece9d04fa3a8a427c6110c2e1afa41cc3e7166d20de42283a4906b0f941fc8a4a906711a437d869f0ed520c66068789181120765a687891691006600c826c84ff09fc752481788be3f82388c71102923a3a408c51f0265201e2f691de90031c2c60347f986aa0f1a3eec8ed0ecd1f6e175844a8fa307f403981fe86233cf476783111ea11f363e48cab053232ea3e4cca71bb60a746f5406d80da05ba3c0c65f0f011f1e33e90730cbe1dea3dfc65f0e411ef63598c588f7721143f247ad87ce294a3d5d105236a1dea373c4990dcd1d662bc8fe88eaf05141d4449f8baa127a393c5eb20b915b6007826c87e746d4815826d00f215b21eec3dd07e60f7c59b43dd94960f7451745fd8be2126c2fe47038e3a1e02373c6bd0d76156a34dc7970d351b6e7f8813e8d9f1e7c63c469b8f3e31da035c06b00e606d2346c8eb014d19363b082c70895190e0e383571fc506de2c681b68c7f20843f546398be220ba318c11f025a00a2310c3f707c2292a2ffc3f507ee28ba2fec8d900ea44722dcc43f0862111429942bb94de053c50e40a1847e028415d45b59496301c0a38af48b470d64373457593c6279430f455d8d262e022adc4691fc63fec1ac861e8a87416c24187f888771c6c21d453f89321d7438d87170a673fec8a8844a8a0f08dc15b44e386b2112a270c6070c061c92253c469094d135e3c98c2889a301bc13644cd858611a40018fe705e5132e2138314894f0bd4251c3790895127e09881e888831af430f443b8e2e187a090c5d502410f063fd80c087631e5c616426588d609921d6c14f0bca07ca1d5c46b1fa50e8616182f480cb0a3403241a3831e068a0e6c65103990e5622d91f8871b016c265437d807a45d207ac5d901e90dbe02e84d686d708448f741f18bca07c21a5c4571ee50d26234838c868f00ec8bc432581fe0ec2030c06121e903de0e080f6863f116c0c140a788be029a01fc069007d0c3e32291fe85df119c8ce42b380760bba149c45d22c109962ea8f0a84c7158c827421d850641ea0e4c0671149049e232812681231904048405386fa014a0ddc05122d5061e1598186834717c48308275105e1994392418f891a0b9a0c2c4990d7a098c80541838b9e47f20a9c5cf1fea47f2090cfd303ce02ac090414d84be428a0a1c0cb231904f66758ce90b7504ce3d581f2821710e421682f481f717940a381f281eb15d47f440d989220e82060c5010b8e168a05fc43f085e08dc17a40bd86520cb40558fc6814f17440ed40a5893642fa048c04905e2094203dc0330c4e193c03d80890f721edc80e9071099215dc297407b8c9e00cc31385850afe43042644055875a10841d5405381f618e2027c05b22b9012e80e9041121100ae01e86330991003634180058cce1afa001c0a500060244222843b00f60c9c0028cb9001a32c425d850709be00ac656400d8006024400280a5087601ec8f88055009e0034269804b038e07240298028800b00140528445087601ec196832700060244006804f196a017c06084ef2212327c65682cf007a405c2988cc50f7e0c9203dc055014a013c0018091001a017c002807b014e198c06090e10cc609c41558ca9001a13bc6568c9f0446325465a8ca5038e0724660830b072a267c8be8029008e325a053c07b044601540018091014a32540278cb5194a003402f8cb9014e330418586cf0c9602f465884bb0a0e137c0238cad2196325a05ec1c70392134c28b899f0052012e02584fe814f01ec149800480f7000c04880a5192a013c65a8ca500be0014650830700c201ec06c8cb080f732840068ca509be02f46568cc100f6139c65c407b8c4e238202ac09100060034002800f193a07240e180cf05e2007c0528c95194a017c222843b038a029c02a8cb10a0e01ec273832719360adc0f68ad880ab000c04880a5192a013c65a805f088a16c421d85b5038a134c02a832700f2098464d85690aae07b456d4055800a000c0488ca5014a32540538055009e32d402f80bf00f2328406cc8dd007e330440a868310ee02e48638cc8817f134c65a85b10b6a071464d85690aae07b457440a785fe0c2c1838cc105263282052c003012203ac006408d881e0ad2027c4e509f2013a03bc0690299018e03488dc809f13dc0018cb11972193c001800d016a31fc02f80050376070c0e484ed195a03ac64a80630056033c16782f1193e00f401c8803101241c443684d70f5a1362015c003001a03ac64a8627000a329402f8445086610ec01580470092032464b8c9f009e331431e808d095a330419686d70616128a027c2ef06de45da01cc03d0c6641ba001c00309ce00140018039014e13bc05280770c6a017c70c804f000e007c00e8055010e1edc36280bf00ea37042d68e410d06197435f80d90d41) (ReplayFast.packedGroup 6 0x1ce639d87391c0d332633286c699831d843af82210972191c30f48df8ec21d7446f8e012246001470848df89761d842db875f089216bc2d4822111be1b8c30f86671982331639d8e329983448c39d8e84997b39cc8918e2691bf190432288df0ca21d146e948df91be1d1473b4cb98e9e1ce470b4cb58e96380203bc30900ed189631386251c5d1ed632d827900c21ed401c48c588ce1db21a7d06f118a0d3a658c46503c532b608783210709150e06b85428dcf1d743734ca9828a41741ec88ea994b00cc31584c8877f0b5c14683be92af0e0c4ab4ca180660a7432790af20cd1b062348fe30c9a1b0264fc3970d8a435264dc02d19350f4601883d0993b016c64dc281010d325e32d908a92f3142401b8978965b2cb45f54c9583ae324644685f6991f205c86c81f299170d2c86c80fa991312643bd4c8581ae3ed2289c45703b109be137826d0c06144a455c5e5115501ee02e807a849700c41254c5b8412316a5bec47f16f9320e231909889e718dc279436b88ae0daa222c44500061a3c21982f8926f11f47c540bd926e02f247dc48111f524a617f8f9a920711bc874415388b6054a47fc8ff1252084448148ff840e082c47f4c818dda3e7a63fc45b03b509fe13f8f9905023aca13fc29704fd2c4e7568f8f050a3e9a2eec5dd0bbe17645894c5b88f603ea61ec66f0c3d2ef61108bbc8f9b175c3b847c98f9a1f22615c461211d127e235849e97d33a4c7a682891e791f363e682970536382a5e0c45303b52ef611282f49773043c0ce433f88b60cfc0a94b9988da47a43b84b8b97163a9c13c8e9e97170a341408f7a846708841194a8386aa12541e34a338c1618643544a178b8617142e08aba8467088c15a422f846608bc1198a1704222a0a119c215046508be105822e8e2f125438b8a328947161c2514a69825e07ca251c57b0b0229a21bfc37f094522a63ae835511510c2e18583071e852e1e30786030dfd29462c38a50970b11f47e54b838b8617042df8c3c94a3160452845cd8d2e11742e64b7fa1b20eb20f7c483037e07ba5bec5e5029e07da0c1c0bb0d2a060a5afc1470afe120c5af4b7b9e660c147ad431586660c5207fc1c501fe08025bad1e31f8245525b6c2f9009a41d218ac2bf06292dae5718203146d2da62e990590ed92d8e089898113111f862c2819d0fbe1f8442287e70752106c1c24a918de22a425b0c57f028e2d7e47580fa874b29e4186cb1904062b420f7cfd9108a21440f7830d074928be1a98ae08e0f1c1c2a981e28b6b070c5af42bb857616d2370ca2f0dc12d7e2eb86da964311fc59049478d823ec2482c79f139120163228700877f0224402906e81ff03fc22542bb928e0aea160c02106b60b02091c49b03861d742398ffb12090336066812303c503fe1df80fe8f971f2c12786410ed52d6e0878be881ff03fc372836092f711fc4bd4b5988ae172c73c44cb84aa0f942658fca96af06f40df8a8696ab01e48194b3783d246fc1794a2b821a28aa596cb4904562e523e9c8bd0fa61daa595c0b520212ca61158f30964b426458a4b239e5a2b62371c66b0dc51fb608887ec963f2c7c3934b218fea21243ab4b1f8fea2124587c70d0ead2ba623f848718192b8615f84550f852b6e23290988eaf0d4c1ec875695b311643b347f78b36417209dd1dd23da04ea1b3c47321310b7e40f87c306ce0b7a2aec55d188a2e5c34a8c768abb1fdc348855c8fef1fdc5ca4ad78ba6307a370c6e108812a6e238844a95331b347a64a938c821a82548c457144e2622547c69d0d3e10ea42bc49b0eba07147fd8857203d29ae1ec83a890af1a7442b4a4b88ae04344c0834a8927292c2498bd694970fac1ed8bf894670d741e44a3186a60dca400c70d100128be30d802706c128ae0888ac4944f044c3ee4a038d5e2eea4ffc48d1ffd27ee0a3819c93c7294c3cf8a7493531e7c58a49a18ee621ba36fc6df0e41267e2e9876c8e071254381499d891244ca330c1130de20dd231fc6610c3d0c6e374831a89270f845e8416d892605b20c1d1630c7e060a0a6cbeb0f122fba06cc14d01b123760688326829b10fc0a6432191ba1fa2058c321016110ae83082751faa02e2168c2d1085526661ad844a8847010c127431b84520dca18bc31b08460c5a4c8c83d06e5262622b85cb022607621d6c47f0759261e3018700930b050485d8c1e930701448b749818fd220fc1b8497b829e17941d4910d03e5259631b87008fbb404c1ba40a78ba2117c3ee80a692c30be417a895780921f2a4a9c79f13c9252e386870f18dd110635d844091ab27243c6c78d13d91eb683288da8c43188446a460589221812255c3fd0955188631087ac91ab18845fc47f78d2e310a286c8d50fed1306260850c928f05240a28b0e8c2b18543068724927f19b43924937844a088c1944933a21a0e9246dc38b11b60932498c6410d4524b63b0907c922f236403c832689c71d7c27148d9865a0c9c334827289af1a6c26b42cd891e43aa058c0b105990ec61d888d89213161462e49058bae070c8aa88570d064182375c6eb0c010ec63c183b091e31c3c75f48eb8fea23763f1819c91b70e2c322838e89af135c61548d998561e3463d4543857e150a46bc7891631233e3c48b98919b04148ee48118bca15e440848cba0be31aa464c51b0b3e157a463c48d1ff9))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d7c2d7875d0b6601ec7118033012239ac3988e6f00e6154429788790f8202244728563031235a2048c03300120a9c1518e0b04ee1d843af875b100a1bfc11b83890a5235040c880890f72407465286a91cc501ee00482a70546382c3af875b198219b45d28e6e80a300240288cc10cda01ec3a2874f0e76397c39c8e8680f700240288cc10cda0a8c29e8e1680a3193c02e8009054609dc0288ddb23b23802028c73f001209dc028807b0122396c09e81891ade1cec74381678ac601ca09ecdf700ba1b5c650409180ba002413b875f0eb619140488389027a44c43dc901d0dfe14a43df413d80f606440c48d3d1a4a098c39d8d4c81231d7c3ad880480a31cfc717805102f6066c0c881891c3e34d46af854120790146327827721e214bc2a8800900a2357c662875f0eba19b41e2872880a315443af875d0392014471940738ebe1d74028c66d0e3d0026004805100e6196439f8dd280e7027c039805101221cfc66340918cb20022039c0090cb2014403986c51172002409e851702ce20541e7805b19361d843ad862501221cb467c82f11ced024602880730d8a22e413b825700b6002409e851711c2059c40a83cf193621dc64b85510eba096c26d87230cca0ffc65e809119e9136e3b0875b001633f4178c2f11261096e3b0875d0d7e01dc742413d80a2002432c86af001201440398815079e1b1445c82570cb221dc64b855100b6326c0b3813d0e8633e426d825a827b16dc2d785a90b6617ec2768e53012204f22fdccc109a6014400482b10eba0ffc11b84db0e461cb433885fb0015096e0488e7684af01cc36288b9102a0f3c407901d00a2002413b825b04ae19644538ddf1bce435c6fb48a78c4a016c3ae884f00661324898912302ce161472b8e37001a394a427ce2f0e86387a3dfc62721c5095e3af875b04ae137c72384c58e8638da12dc4ed0012196403986c511720144328827704b6419c36b86ae84b71cfc71741df9c8e1cb4725407380121d7c3ad8257001201440ef85170f7e22fc1e784c500b609dc004805103be145c45f83cf117241c42d6821d0ca2096c1cb804f05fe38ac687884f2166357c03988a71c36325c2a890df010e00bc69a48a78ec21d74666484f9c561d843ae8cc91c651efe312827700b616b4328825b072e013c17f8677109e1cb44538033009e0cf464e87b9203a1efc87148a78ebe1d7471990031c55213e3ae86c31d011efe3ad875d0de21bb43c48c3308122fd2357c73f1bed19663af875b04ad077e028800903be145e3af875b0e7e095c6fb45078f6e41c487c8c9689b7191c3b0875b070608dc3548e7684b301cc8234257870620120efc27700a2087402d85ad03be22fc1e78c9b04ae013c17f875d0d85095e69080eb19e9077e13b805b0b5a3304323805100120ac404f87610ebe1d6c0b381df0cca39cc2768e570d521d0c28388051d01077e0b386470ec21d6c39986a10015059e36981cc80a30024158809f04ee08846f58cbb1b96059c12c84b900a2330432486670cca38ec73788a71ad2136c40a88ad1a32077c12b44db90ee43bc2768e4e84b30024158809f1976388c01981671b9637ac13b8257102a0f3c64e425780b61d843ae82571cde196412c825b05fe1b1c3338e3b09b621e43e08c9c89b71c3c64b42578ec21d7c3ae866520061b1c1cb82ff04ad059e00482b1013e32ec6e5805b1bd609dc73385ad102a0f3c0b38e23098b00cc64e41679b96016c6f58e670b5a20541e78c9b19de012443b8655044212e427684df1c9e38ec8468517225634646b4816703bf01cc016802f19de426c6a041679b96016c6f584c51ccd034e04481951b1d01de3af875d0e3e1c842a8839709b50026004809f0571002633c82210c7618fc06989a700121d843af8cc10c3e01dc70d803304ee1d7c3ad875d03be1c7c390856302ce1abc71b41df9b86016c72581df21cd01de3df873704ee111c21e875d1bfa375c427832900ee3a123dfc2770ebe1d6c3ae871f0e4215442b18167072e136c6e386af833624943c1892089b7414c64b40d399be269c04f8221197618ec31f8cb301a6328c32d8069194e09dc223843d0eba110c32f865d0792332c1948cc321220e74184881517521efc5d588770aa21abc26d40d38c7e32cc65187371996196c03482770ebe1d7438f80d30e4118fe3b0875f097618fa5c3c7610b6e11242d785a91c66386c25d86e2938b1d3c3a28e5a935b066c0c88d3c8e73191c3af875b138914f63ad872d0e72384c29e8b86934f027c15c8ce31c0a088431d86791bb636ec13b8761088e1d7c21e875d0c3e213c1948e1100ef0c2403b89ad0d5e269a427c75d109d338e3b0875f044212ec66f8e0b0c7618fa66fc09f0ce60ae25d2c7310e7a39ac72789c58a7a1bfa4dec7610eba0012004c09f057219e400447bf974a1c2c5d540098442110c21e83c7013e0ae431d87bf0ec21d7c660861f057213dc25d8443087a0f1c13b89bd195636ec6ad8e071c0a002470049bd8b5e16cc25d8571138a35546e18dc71bae15541cf89bc938b12ec2d785b30ae227146b88d6521fe358a4e2c4bb0eba0e6c4e289bd0e16332c7258e331cbe002601980088f7f1d7c3ae87be99bb08bc7d58cd999b208241018ab099b32bec1078a8699af1d2c3998e1699a71d3c71b4ccf8e76392a666c6670d8d) (ReplayFast.packedGroup 6 0x1ab4004803300cd021e0e48d2a80cf111c21e80eb193a021c196805702a2341a031c0370c4600bc70d897919ce018c89188bf079e03bc659803301d6021c02b8d1280c700bc14c8283053638146e18067196500de017803700c638fa033c2a9055e077a01bc0090ec21d7c11084bb0122019c7118e630462190467781c90c3e37ac01b8dcb0c92199c733830900e601ee2748cba80e70a0402d915f1939019e3b0875d000a0884039807b03921904274806680f701dc6db828909d2329a03bc283053613a4651407380e600bc1108e270c8206045c3407389761d842db84490b5e16a4110807300ee32f4891864103921b8c46f8e850cb204f203bcdf30c9646e2039c8bb203a139403180091ca645143a185fa80df1d944ee40638ec21d6c5494043806e2652017c02f0e92010a028c74300dd010e031802f0ae618fc26980090b5e16a42d98e2300e61514735853109fe014403b80430ad235a42ab8b4480ef382c7358435088635041c7836d166501ce017857309b5018e31f802f0ae6134c03184fe80cf32fc14d8dee80c700bc2b984db005e15cc31f85a90b6615140318e231cd601443a38e0a8087010c21a85a90342419407781e680a314c4317857309a616bc3ad85b300ce35041a3886510d641c43ec80510ad235a42ab910f0dde317a028c0430012111c21a85af087a16a402881a71b9603b40778c9703fe079c12d8d8f0aa205cc1fe8cdc80c700bc0048447087a193c31280631c5e01cc8958d6f00ee01443578dd280ef018c037802e80e721cc80e83471a96019c037c74f1c25019e0048195070219041e2855280c71d0c017405180de0ed407688d909a100be028873f005d0146028863f1cde393c711825d0ebe10f43ae844300c6180c38f87210aa2158c6b483c700ee019c7058033031219c404487b720e21364329807b1ccd018e028863f1cde09747058e4f1c4600bc00487610ebe088413180630cda059c039861f1ad213e465d81890ce2163448540639c16372c031807789f232ea031c06900660a1403b86651cce018c68c81a50f6e034a0d2c6c520e2228c86a8c971ad20e5c2a881a504b1098e7058e230dd200243b0875f086a16a422185b304420e3c2a68d41049e0db429b801700862ccc30f8cbb0cda0a146e5402f84ba18fc0178e4f0ce200bc31f825d00121282017c25d005e189c65a402f84ba01443a88287117622e445f901d20e20f3c32b802f1c26323471784b704c613e466342638c9e00cc87182570a5e0dbc263851f0bc214042e3889c805f097400491bf04c61ad47008d3509f232bc02e802f0322022235ac009237e19143af875b0dfe14a426487bf007600dc64c80ef19a10a1e32b864f04ba00243ad875d0d6a098c33b87930f122d4a131c009237e1914327825d00a21d7c3ad82871c2e3804698803b0dfe14a4264886520e21b3413180731ab6154403384d88d9b36ec14484f919550a1e14e82870d9a13e465146cd8c8a1d7c3ad84f919961bfc2c480728d6b1d2c70944b7853237da12ec0510c7e196412e8e6b1d0e193c31287311ba612dc45c86af00ee19dc33286cd1d011abe1418df6896f1cc46e980690c9e1d7c3ae907109b2154438f86651d0248146fb425d80a218fc12e873f1cdd097635786590c7e1cfc12e87291a810976711862f0e62372c034865b043e12dc2d4875b0eba16cc08285370566153443286c520e21cac64b908d0cca15447338723072e097435b86b50dd631a2398c75f0eba19b41db87208e571d7c3ae871f0e4215441db8c971b951ca631f8009032a0e040d785530c06190420a83b7078a1cfc65d8dcb00ee0a046f546af8c7e196472d873f1c9d195e72d84db8c8a136a250cdeb1c1610d421e875b0eba12a42508657167d19c627c87c88caf2cec3c38b3c80a301443388656832b01348cf40518c7e014432c81948ce319643848cd68caf18fc028c73300a118fe31d84f70012136c33e865f0c7e195c39a8e868caf13dc31d84db001219f43a0863f8cbe397c3958e5a89b700243af875b237e136a2fdcd45237e39da29ece330016142467e4187830e0f1622384350789136e43a86fe878b03bc17c425b8012111c21a8249049e190417c41958e6e382a0c0c73b0e5a380432c8e2e827b1cb47404091844218ec31f40518e5639aa004c13d00120a9c02881811c76378c1518e05012209dc03d8e43032a448a12bc059031244c2120c7610eba1b2435f8df28303088400481c90c8a0a8c12d827700120a9c1518091044207243228257027a090411f8181006639ac6b48059010e1ee41c4d01d21ae1394727425b84b60bc6709874309ca381a12dc7450e9e139472d41818b5216cc272854505e200cc7058e6b1c9e096c0c0856e85e3271470987431c0d096e0bd909d135904f612b805100120a8c15382211c36380471181c90c8a04f212bc05100120a8c15382210c8e33040e4866d1c0a333c71d4195917e0f3c04581951b1107263b0875f097630f209ec7451c5d01460288091813e00241538cbb05461d2c655407b8ec21d7433486be80a3002415380510ec21d7c3ae807b0c92195c3298e6f1cce1c8412f86c680f7002415382a300a2382c02e827700f619143238e6b1c461cc43a380331cde393c03985510ac614bc8618d6880f7002415382a300a2382c02e84d304ee)) (q (ReplayFast.packedGroup 6 0x95e12b89c8822b12e425f86fd016f174c2a6406384b2272411e8573020a018c04e81b3028216342c789e113b2147c05b83e11382057c4ac847b0e6e04ca05bc23d04b227240318105013a16344f0858f13b2147c0bd88fd0c1212ec259861b097235fc7ab8d831eb23a5401d85370a6a01740428f5d0f721edc37f901d20e2477449d845302121ea427b8f5b216241a42f080c1016e0bb2031c61100c626d4206801f080209cc4e08971047a06c430d858d13c21c943878f471d360a047aa4063847a06c40d5817b0c1212ec00f80170c360d8c2c782a913b21c1420386f1022a3a647b18f1712e2093c0318f391eee09ec8728f44855327041b186110c12186c2c6858f13c21c944ec87050e1e1bc47bb428b851617bc2f889e10e1627b2145c709097612fc0fe882f0ae2126c4a589c085130d4c1ed870f12f5096612c823d095e27a43088609003e005c30d81b10816101420789b50e0227044b88273049e1bbc143822b131a118c88889ed0e421c347dc828d1d810a1e7c38f7d05023a8213fc78313d9096611e86110c12007c00b861b08ce239c10b89a5138240d4514912f222212bc4b8824f13da1c840d882550e1a3e5c7bf828d1d5508f6082823d0c22182425d84b9013a096427f840f0cf908f64e4823d020a095e3cb91dd13d108f611e89e904ae098e3cb89c884af08f449d81050c12186c25c825706c6044c4ec87010a95095e4da840b04b108f649d8105047a2764089825684bb477449d425b8f2e27a212bc25704b302740dc4257936a184430484bb0972103404e82418cfa13fa11ec4b9097e174c2a342318eb6070c2eb8ff083bf0d541fe838e839b27a434b898c83932764087891a834f08440878c94834b27243ce89cc832f12341c34067897612e44ec806713c1029e16a80a6830f23fc1a641818bda16ea0b3c6170c22182430d857513a21a444f44151892e07fa09ec49b21d5046613f8b1281a718b41df40918416081c504408787660eba03dc6830d0e0cb203bc6030c1a1a92037c05900620624148808880cf148c4498fdc80c7016411e405188ca3b32021c62b008500de01b8f110ab23d9201bc5570aaa3c62004c62d001100be0cb811880130b5c145906e8003000402880370012260c1c191bf198213c427784df005e1d3401b402f8eba34c47058cab1c0a32e43368dbb22b20a24017403780a200240008983006e0e0c7038cc10e6e1d2c72f865f1c9d014601b80090002191c2d485b300a206542a491c680a300dc00084ef00ce0004277803700a200dc03140518e8a014472d406380c639aa033c0670e7e384a033ce6b1c16018e3a38e4e806f13b4000402f8f6e327c28340058f2a1dba000c02f006e1a3c000800500c601ec71d40638122061c6594005800200dc01787610ebe16a43ad85b30442001470d8e3b096a18ac31d806306d2196469c854d1c8e0acc29b886500ce01bc30f40678c92197432f86631c86392c6e186810dba087c3004063805e381427b8e3700c6197c39e8e4a80c700bc702863b006e00243b0875f0eba088430f80631bc625cc36586bf1c85018e01782971bc500160488001000a399c7118033006e18ac0048447087a37ac4bc8cef00c6019c8ed815080cf382c6f58e671b961954184881309ca066c72740638002018c0488deb000a399c711865900ce39ac6e5805b0b5a0e244074063812237ac04087c90502019c6e540058002024425d87610ebe0884333861f0c8a139473587411c9d00060178001000a386c4de8e2a800b0004031802f00ee00146598e0509f2334a002c7610eba001203bc7610eba01dc002c4e9000a330a03bc659005e32cc72384f90989018e017806300ee196439f8e4680ef00bc3a58e0480c700040318659137a3a043a184e51cad018e27284bb00021d843af822100c6192430f864500a2381c3a2865680c719cc04087c9006e188c031901d117619dc36982410cd63ea2031c67301021f2401b86230ec21d7403186d30cee22fc1e78077000a395a03bd0d7238204f2031c4bb0ec21d7c1108df31bce199c86b861f0c8a37da000c0370c4619cc364864b0002018c03b85171bbe329c6ed87c90066034c33b901d117e0f3c2728de70e8645141c68df70012088432291bf010d04f60048e011c0e384c8a291bf1a61034e32586c90c46088445d8677039a0a746dd81c90c8a0bc203bc02f1bc5018e01784e91bc5000603184e900c6192c01b86c90c4608840008caf053619dc45c86c500ee36fc0e4864509ca213a03bc309009d019e00485af0b6619bc2a7807d239e0edc26e84e50ad5000603180370c4600244bc80d300ce324c4ab8cc70002407445d912300ee1cb43988cca8003002409e856f0e5a000466588e12036328a09ec4e5196d019e31189790d5a1a3c00480330536448c45d88bf203a0f3c0338009088e10d417c830f19f20acc66883810aa5034e01b862312f2018c33980090f92448c45d88b9117e407436283cf027a034c6498ce10066095c8348cd502ce0bfc184815119b5059e01b868f001208840278cdb039240dc27286450a7a33ac3978cf8827b19cc3e4912311764074031864b006e1b2400485a90b66329485b8c99237e2d1c272854481a719cc3e4912311764074031800901a6139465b91450a6232648df8cc681a7448c45f83cf00c6) (ReplayFast.packedGroup 6 0x5c3ce879513e104ae00082f48233116c0c14115802e1e840d24111891e4092084c5c50422042205bc0b720b504262fb888d06d502de09785f6810312542f881fd04ea0ee425740638906322a017c6f11fd9009e4c488990a75007e1f78f32802f005c49d86170c12018c8aa8fcd0d49006e05a9140802f2794482861b0c12184430b8575095e0f4c04089a5003626d422b81cb005e005c05b801f081e100c48d89c106a611f41ba883b108a1e2447889ed13c217b44a3401f8c36182430886170aea00bc4b8867d067619d477f40178c36182430886170aea2694013801f002e04d40d6840f12e2093c138867d067609f205bc4b9097e1ba437786f113d202dc4ec4081891612b4233806380c627a2033c0e52249018e30b86110c12186c3c985748037006c8b489708037018c4ec8277039600bc3088027003e005c033891b026e161400d83fd138209cc04089a504aa3be42c88611003e09cc0178ee5030e12342f781fd0212058477e4081804e007c245808101ca07e40cb81748103184413b801f04e627044ec891b0b0a00bc013895902de051476d8edd1dbe0a0c1408ee109fa3a2200dc06712360fe413b8461005e184400f801b138209cc77b8255211e269200dc02f1a5e12e47818d3108c2182400b861b06aa12240ef801b0716236c17482eb1d863c1c28489d080cf118410b8277003e18448c58271134a102c4ec84610c12186c4e083e504aa019c39082ef13d24084640406787ca3e84386919d13d9018e031811513d211840e5802f213244bc48d818700cd018e0958063111e27a2031c91b005e018c033c8170fca3f6423090990f0625644f6919d13aa0ff42f4905d1381018e23081cb2132061a017c105005e020449d81c9123604344da8067047a272403181ab12e1020608291dd005e246c304861b097212fc04089b50e0204441264081820a02044e891dd13d209944ec86ed0c36182437f846b03c600bc48d818d0c2e032c0e686a904623af2040c02f12360414304861b0352175c2ea89d113d2276408889b508d61bfc37686170c12078c06581cd0d523dc2033c119010200bc48d816712e206c449d810d136a08f44e484612132067c03389e0833f00bc49d8959030e00bc48d8147020a072408689b5022a27a41fc823d039e1e0c2bf89c913da067c3ef919d1fb20ff41d689c080cf041401781c9123604344da811513d2043c013801f0aa21624033816f0f06417c4f641b1823206c411842418bd206fc28f83c118b508c6082802f1236276408889b508d603bc0f14167813e0466017891b020a04644b881671276072408689b5035608f44e441ab822a27a423084090952123c13f4167805e246c08286170c12186c25c81670362276408889b508d627440d485d703c6032c0e686a91d6e14dc37f8ebc83530414017891b0362276408881a882cf0414304861b097212fc0d589d90baa059c2a641b1820a12fc25c85d50a9a182430d816784ca059a0d5c02f123604444da811912e214a40d881ab0812254c4e441ab805e246c0c8818d097206ac7ab41b18a520414304861b04b1059e8ee8700823309dc3088609097612e4120802f1236041430b86110c12186c08c81b1031a15d40b3893b039204344da81150f2627a20b3d1dd02cd07a623981e882cf182430b86a102ce3daa0d8c119005e246c08281b1119a24ec0e4810d022a26d20d8c6170c121a840b38eb8823300bc48d81050c3612e425f8119136a0434088893b13b217542a691dd12c9046608c802f020a06c449d82571392096c3cb89e9022a08c42f6859084b7041408c81b11276235412bc46b23ba444413f89e8836300bc48d8611004e007c30d81c90b12278411e89c908c21e9488889c102ea1c9438889ec823300bc48d817f0232095c0e7825b1276072411e8589139206c412ec3fd22a5096e08286090c36099412cd1dd0dfd095e017891b020a186c4da8965021a097208cc02f1236041425c84bf023226d40868111127609364ec85d50a99046613b81050c12005c08c8355039e077c1c989c9049a08f449d80cb03d2175c12d423d805e04140e4811504b5073e236846104c627a208cc277005e04143048017023211a417e824d072104664e0802f123605fc0c6861104ee041430d8119082e06c42c489d9039224ec8ee911113d227b439086ed201106c63088277003e09cc4e080270c3627840ba87250e1e3c8c1408f1e8233184413b801f04e62704017891b02fe0fe4013861b097204640d5858913c205d4392870f1e4d06ae017891b031a276429b8f5c83530eac4da41619382105420b870d027a27b2084c027003e0ee4879402f855226d4084840d12e200bc031c6170c22182430d86750ae900be0318259020a08f412b802f021206c415489b5081a06ac145897108020584308801f04e613dc75d8fa305023eca0b0c6110c361c94390815f89360b9a084c06304b2041412b802f139204241f083f5138225c40af809b036504260828109013a06ca084c063020a08f412c82571276073c0de802f0ae605ec47e8611097612cc30d84b9028206a40af816113821c944f0870f1c2a3ef475a8fbb00ba00cc04287b90b1e27644ea81090a3e17843d4855f0a0644a2154c06304b2041412b802f1276272408989d9038a12f425f825b0eb6174c2dd85f10f19))) (q (q (ReplayFast.packedGroup 6 0x262a00ac015000e1ba4247842d00461db42e9878b13761bc44ef40238dd226cc378899f13ad005600384db1466187424784890c261c8428480230d260052011c78913ed005600586ef13761c344d7400783060054112801d044e008c053846709fa001c22540a78c161874053818d095e0a040d6846108ca0a0c38080150442008c09a80cf035d04d609a84d90eca09ea141c09d031906b600a8225003a089c011844b0386001e0678006826b005401281ad02690a0625e898e84f708844dc894113ce04341088282835f06bc16d82d91f0d06be76382d71d95063605384ad095e1194230818d035e182c111861d04421c0413d897512be1a5c4b641af835e0a0426d8765050e26e4378858f13b50a063b289b91282043448f41af802a009426d8281026a06bc143c22304421d944dc89750e8208ac5c58f808503088c1108765137225d41158ef11dde0a04745418d8c160054012861d04ee02348498701093a0884143828d09a206347a982d71e71063611082fd1d42063425d42fd802a008c16d82d7019e3b2a146cef51e023a3431686d505ae00c41a742878442136c26c87651372250408682830a76279a141cee705ae3b8a053c0031ff60a0c053846508c20bf4143853513710a1e305861d0e0202342838287098a136c11586ef0de2276c14683410a110a3611087410b1e3e02143c60b0c3a1c0404682230442145c4af827b850e0a347ca827b1d61145e305861d0e02023429889750a2e251410385368a2f18740d1878312ed141e49785170a6224aa17ec2fd014d12e6072832685fb12bc1e9846508c2113417e84030a6626cc48c85071272279c4df810d0ba20d4c59142fd895e187430584610e02119425c84610a6e14f417e853b0a6114f64958211120d14c611182210a6114ee26c82110a2d14de11182211366141c4b7853184560a1a141c4fb050512e629b892e8507000c7fd846108ca029c257809f0a6212e414145379316084448642839326257c3058223002a009430e87010dde027409a84d11df63c041418f0889730274305861d0e02088c00a8025044204d42998537120e136411584b91f0d14de4b7822b0a6e043449c4537844608847788eef05063bca299c533042225043cc893c8a67247c3cc891c8a63027417ec4611372119449a891305fa080c4a780810f0626ea25ccf8905063df2053c0a704ee184c3058223044219f479a40a788ca1184305861d044212e404f892b12d225d44af87010dde3d4c0538f38897311942308223002a009411084b912fa257c49782b5011a424c299890c89731194230844d0446005401282210a620ad404690930a7612e429b453b92821e4c49e45378a761a3429b453b923e14cc4dc44b98c32182c11086a3097114de2e8876709b214cc29ac795136514ce30c860b021a1a8c775453188ca1184495896912ea174429887ef11da1bbc56c4531863e25b2046c2230442023228bc6ef128114264db86ef13dd141e4d986ef13cd0a3614682791d510ebe2f28147075d140e184877689fb070c3ad84731ff5136e4be86ef1325136648986ef123d13464be890d021a24ba262c6ef12e912fe2ef85eb0bd2316225ec793132512ee48e8693123d12e625c8f3705aa3d3a25cc2db05b23cc225bc35314d512ce178905089431c641d94099813208e415a4449865a090c1934443891a4092220c14f07b61c3c23f88b6887b15dc43841f9892e03940fc41ff981207fc21dc7a117f50a5614a84ae83ff30240ff91e322aa1d6c23281c323ba40440298ecd015a112c24783c4880304fc3be41ff981e40a42478783182104860ff87d102410f463ca8c0e878b1e2c60843c18e321c5414543bf965647aa127c2c3205e0c9c7fc824f05e50ede2a485610a890ece2f6877884fb00046be812b1aee09f41478d8e875f082423d839f91d607ca1cecc8520b5009e2e58113004d0e6e0a3881082ab00c40aa4397873e0e6c7cb438f9e460e7478e40ab850216b2023c0ab008e005a14ec29d23810e2e0ff842d03cd04fe332901f0d0604fa1c4c6830cce0a2a057c5df14d217da054c685015e141200bc01701510e1e00b8b988703005c5b4436f802e18c21b6c017151d0d3600b8440864b005c3734311802e156a187c0170a650c2e00b85b885e3005c21d42ed802e14fa090c017024102f600b80bc8487005c121416b802e05aa175c01723d10ba600b911a85cf005c84a42e1802e4212154c01720b104fe00b813e8517005c30f4029802e00a213fc04d22e1012e26391af0991010607c81a10082012a13ec7610eb61e6a138c05b07a1077e0ef8b6b1539098e570886084b725144a6833312910406369862b007a0b5c90640fd81fa04042168fd283af043c0eb4259887e10c41c5425784560b82063c017018e40e2127c0170c82090a126c013215508f600b8717088108c65f482311d2e0a047a0423185360a0c74841df83be2a041088a1083bf081c10589fc839303948f241158bde04da00bc0170229067e4478590825f03440e44017802e04bc0cf41cf8be23ec20e6c48b2015072618583108363032c17941ab87fa0bba0d4c45b0709069e192844a833f1e740cf41a5891e1dea0cfc78b13e904ae223812a830f12248124183886a12b20b3d1290eb10586230909882a3160c0d3413781ca0542097c48f204a) (ReplayFast.packedGroup 6 0x3d9401b805d20aa3d7c0ca8a2d1eee18dc33e400180560002025c4fb1d3500ae27b84f31ed21d047bb40019ebe00047b284eb0e9a3da2000c4fb1d3601747af8d99032a00ac03a87cf00023dd479d865302a900ae76884fb1d3601747af80731ec213dc7b4802b09aa21cc43c901d0f82435c1258f77237e3cea015c19b00ba01cc7b080331b2e366c28885151eaa0a5c8e08a2d0f721edc7bb901d208241c48df852f1e7617e4069802b03a214ac0254195852e3d520c9c2711e75040678c80471da103be151819481db1d0c7b44035806a3d1a074cf6903260abc3a18f7680e713bc7b784ed072d01a60758ec4806b3d54018c0351d3600c4030c4e91ec900d601a8f6f0062013e2738f64806b013c7b0863300b600c47b28651020200d4470800b05fe036c7ba404f8062137c7b2403580b609e402786c501d900c601880351d3500c6074865b00d200c40308ec500ca01cc316840105fe002c3898f7480c300c413c80610f6e472407740618cb61b1403080ee81d301a47b78629043a3a6c03280e8843b3dbc314920504f2365c6cd843d0d32200c40486c520e221b410e908d192e13c42f08f61046a0fec015443d9ede03a6762806904f203a474d80ed0d8a19fc077c0eb1da103b601891a481d318a432d8279144a1b14074821d1da100d632d827901de03b47628ed105aa00d403087b5101e3d8482084f511423dba200c271210202aa1d1c7451ebd0e5e3a48f6883271d3c7af418b8326062c77680471e3109fe2e9827e871f11cc3e6427f8c6e18d43b441c7838e0ba4222424f89220b0c19382690eb611c412782e9038e2662127c4710eb612441618445209a093a0a1c1431205027e23f809e83af172c0eb4001800209fa1bfc3370a850de602d8c9a814319ec05040ab80b602aa1a7c6372149096e21c825a83ff07fc556412b886a04aa16fc45505bd0c2e3ad86da86131d6c2da430788fa132a160c1c70581089e11386e085fb11bc59b42d98bc623ea149c27712510a4623f8b1e851b0f9c478428780020de2050c40d0141019601a8064812b0a4404a428380020dfa140c47f0ead09ee238885684b7111c18542338bda0f043be42258f3a2a5a0f4c79d0f162d420d8c5ed035f119c24784011f6106b63ad8a9a831b1264225418388de06c20bec6190c161a845de401d82fa00743c989ce82fb00744e5416f82fa060c0c689cb02de05f40c69025139506363ce8183830605f44e384670f1244444f541838c32184c305861d0ae905f630c86130c1618743cf87a10ae905be247879d0f1627ca09ac7331eb504be22985cf03b1033e3598318814f0cd4252409f829e10f2046c145004500962bf83ae80471614656401d8f421e5c4f340158bae07a2003c023002a001c2458489091e1234309801d004a187439080a7132e25744d5809f011a44bc0b7408d84460234204840b12ee04bc491409f866625dc204809f0465029e30e8007091e1224309872100460054245848d08ea088c00e8025095e1024205816f014e096c2f580cf12c6241c38681451e3e0c1c18488f8819f088c110870d019e24440a28f1b04f23c7a067c2230666095448681451e3d029e053870d019d04be12a81451e39033e1118f971e4609544a681451221029e4a289070e1a0514791408d811a029c1c78f20814f0e8c1cb8f8c811b3eb41cb8f228047001c244848f019e270a00ac00709161224305861d044200540118763011a1c04053897f135e266c4b5833304563e1a053c08d000e122c24780a71376265c4d5812f12ed02360038489011a123c05389c2811b0234053c7830045023604681bf00461d4c00a80070916123c23a89bb132e26ac22c8353057e216c476829313a502360118763002a001c2458489091e123423a8949129e25744a8894d011a25444ae86130c16187439087010e1a3ee2046c353057e1174046890107b2029c3868134814f238c149895480470054003848b0912123c2468475003a0094011894912b6253c4ae8951129a0afc1a98455025e2514046816f12020f64053870d026a20ec1ba8105021a477449341358eaa23bc4228851074e167428140a7891a12244a883d9091e25743aa835308ea184c30e87210e1a37e47aa8f2310a205f44b34023800e122c244848f004626ec4fb8997138626ac053812f011a25da097c22304420ccc12a822b1ef1029e003848f091626ac4cb82bf1376115400a80a7066e27ca053c48f0912270c49183d9028a009400e848d02de0d4c0df84751ab2214441d8f0d06ea080c08291dd1285008e003848b00461e2c4d14023800e1224053812f0046033c0128489003a12340b7861d091e184c3908475026a244c38681451e3104d63aa81bf06a62b8458f890c8047023409780a7000e122401180ce811b026c04640238c3a001c24784890c261c8423a802312fa25a438683331ea9008e3aa81bf004504be00384750bd6029c3f981f50916123c30c861304461b1c09740a7814e182c30e8183137226cc1058207122604d449a41838eaa06fc003848908ea033c011c35315c2008a067c78b137d029e2f58007091211d447980a7135e1c343bb86b71361029e003848908ea211c053878b019d04d6093870523c5033e4df870d07b60d4c7e58a2912dd029e42380a7161e1e2c48c40a7937e082c48a40238f16)) (q (ReplayFast.packedGroup 6 0x14943b6824f203d06363ae82c3031909de05184131f7d09ce19280bc81671a240598504814709dc051827284ef028c1fb83eb148109ce52483f1179d09c66118bdb0dda2f52136c3610c1e09ca110c6b1186d008601085270ffd05960b28220849f1a7c382424b8b0e299a0dac5810b0e29b2038c1650ad201c40da423b8b7e08ea124c5870b02297a11ec35b035908ee2e08c3e846b1c34183423387ca2e12111c79d151108860ad8028843f1e543ce8b1a82971e7450440f38f162832029c05302960e3c30380f2843b1e7458842198f3a1e2c63942018946242453741fda3c646248aa41fb84be2a0a0edc6b32151074e0c281d18d3e1a7401541c785763c3a0d8c1bb0f4606c20ddc79d184d06c63d08c26835f1acc7e441a386a60f6c54841a187861b9449f419b88ae076a0cac46313fd033623780cc83271ab438481a483231d7c826418b86a62e120c4cc070e46252c000417f8f2a05f20b8c17118ea1e64639417d8f3a31c20bac145015d05c63c7878718e105be24d875b038a119c0e781a3016243ec13a4079a34e09b403c90ce82d717a40b3c6b301ae416c81d8fc882c72c8482e415980f205d20aac6650eb602e436083550c29002612488bd001100e61d984a10071019602e80650acd04fe2f6842d08661dfc8fa806e826317b429185d30eb61da480f86f9085a10cc03791f30efd048629285a280731d743bf822d085a00e42dd8685203d040629185f10b1215aa07ec10d07e23fba07bc5ef006e0802076c5ef01da07ec07b838a808f17bc0cb848d2022477402381fc81f3175c29186fd026216242a440f7818600da077c15902c60162076c0e101ba00a203ac5d300e903ae16a837080b71194246805a81d3095402a40db851207fa013c6f1004d035638e90b881a702740da40c788c24222060c3b10f420ec43ca878b186502ae1a587bb096d028e1f083e707b6290a04ac11b00b1022e0e180fd0b7502263568806810b126480540839f9a01dc8aa4007800e093a03ec007038d01d600381ae80e7001c0d8406f800e08ca023c007008d01a600384b280cb001c1c44061800e0f0202ec007027d016e003812080b3001c0634057800e08f2027c007070d012e00383808087001c1b74041800e0c2201fc00706d900f6003834c8077001c1784039800e0c2a01bc00702d500d600382ea8067001c1744031800e0aa2015c007051500a6014800782de001a00ec46d1151001e003801c802f1c3c0004007800e118c0be400d84124172005c23b074100260dd804d0a9500067aa801700123a6c0398f610066003445f83cf23923b4445d901d0002010c03440018016005c0048e9b00e63d8400688bf079e22ec80e80311eca13947b490d71eee18f400688bb203a01cc7b080011ede189c1a38eed002e002474d8033117e0f3c8e48ed1208200ac7a3822301160a740c58f5f1d8a03bc0b88f3a806300cc907400d80023dbc36b800d1ed2005c0008f6f00e63d8431386770c9e13947b2400d802e00047b780731ec2448c7ba802b1e8e002474d800d00161d3c7af803100ae01647688f19076a0862018c0011ede1d0c7bb874f1ebe00ac7a380091d36005c0398f6110ce3bb40188f3b0c8a03ba018c03305ae034c2c2837c801b000403980090ae613fc0158f470cd201f426e80db001a0c8c197402b80123a6c02d80731ec200cc00b880d00023dbc00b865100e647547b0400980023dbc7aa80091e8e00c479d84f901d100260008f6f0012193c03040099eaa00047b786d70012005c0398f6100023dbc313867700e63d840008f6f0c4e22ec80e84c90a5222e4838801709f213a47b48f650e860d1c8958f771dda3c640d0804101f2202c79d400980023dbc0398f61007600f47768f3b054a46fc7bb80090745005e0008f6f1eaa0a6c14782991d363cec7af8009855e3ddc0008f6f09f203b2000c04b002e3d7c0008f470056002479d863b05623d5405590731ee900ae0008f47102a0f3c0c98815079e203c80e80011e8e005c7af80731ec20da41588eed05663ddc4ab8ec506f23d5200bc0011e8e016c0398f610066365c6cd828500123cec00b880f102a40741e78877071a02247b4817b032206247768f1901f213ac0e98f651eee325c846862f0bc2131c87185010b8e14b40b3401780023d1c142805b00e63d840199197009e00047a3828500b601cc7b0803320ee00047a3828521aa0e6401f82ff1146002479d8c97211a005c00587131eea02ac7aa40178bc2016c0398f610066087c6cb8d9b0c563294263851f0b8e140400b88590f721ebc1c6855e802f14042f08f19044201cc7b084b51b2e366c28f84c30b8e21643d7855f068e3bb4015804d0f52028c06a80171da100ae29080f70181002601a800180563bb40398f6100020a9c79d8633055a3a6c1558f5f1eaa09dc11184e71eca01740328ec5006e1ee48208008806f01cc7b08033239201bc080400980e63d8400082a71e7618cc7aa82ad1d36139c7b2805d00ca3b1401982ab1ebe09dc004803900160b3c88480eb1eea020c768402b80e63d8400082ad1d360aac7af82a7012a3cea000c02b09f63a6c0398f6100023bb401d84e71eca017404287b9203a0acc7bb8637020d00ae27d8e9b00023bb40c8817f1ebe415478c40018002198c0398f6109f63a6c27b84e71ed2) (ReplayFast.packedGroup 6 0x1ecc064824504e50ace3c587a11601060e16181828507032c14142a5806e0a94473821e854b00dc15982a4858f22bc4588fd90fce417416342b391ce00da152c20b09160c2c2f6905f0efa1c248c382b283bf190c3ed868f0d3e000c26684e30066038c224405b8422082c546404780660a9201bc037008e284c02d40a98416087a02dc0a9006e011c02d811106fa08440ba4197832e28641038a00832f08441058a84815300dc023811105aa00dc02381df02222b6c01b804703be016c8f3819701a244f417882110f2a2b4c5578ac3154211f42ed85010d6602a20efc047006e04440ef43838f3a287a0efc383006e011c02d8a13227a44440ef8461070e28844fc8a1b142a02ec28086ef0b990e1e103879514150e0e02380370222016c01b804714260e0218ac47d06290e0610582110f2a2a2a18ac2550629011e023830885af0cdc15f84830a021acc4874047806e0b5c1c0804706150e0602d830784160bfe3c5830685af016c184823b842208863c5824a836b1e745db41518f3a28fa02dc05b05fe054202dc05b05a9054602d80838f3a0ba202dc0370106165c2de85930b82170c0a887730bda3ec403982e70d5a016c583839d1871054616b80830476223c2de803708ce407c3b6863d0b8217cc2e28381061206d4352805b21a21a0c08285411ece0884584815117c908ee3c5823a870317042e28fcd03690b5e16b808286fb1e5455d437b8f3a2b021bcc79d171d0dbe2c385f684db1e745ce408384da020c17fc111006d06d63ce8ab882eb1e7452e40d58f3a2ffa041c083018f1e2c056c79d1895020e0418037022209b2041c03704da119c3c5808321320c1a041c30904da1d6c3c580370bbe120c06a824b038645548f1808323ba404408280ad02ea223c06381b506da1b7c0a280010e6e0e7a0bad1dd020a0da42c381518bbe32a41b68489205103560ba830908ce03541b4888f04ba177c0a8905d0f3a1fcc63382ff1739035624185df06120d2c3f28fd920b607cc82e814106da0354084417582ea3f34125c79d15a905d624183090496223c3d281b502ea0db63ce8c108497177c184836906961f947ec905b049604221b4c79d17e505462ef8b7302a230121a6c7950f3a3122191c333165109b601b82f1061617b4247905f0efa3ec4384834d043e17f483181410ac61e5456d826d22d21e742c38b4f0646303a1aec7950f3a2e6a1a6c037061617b4247877d0e12417c17885df05661e543ce8c0f20ba05141f387f51092015412a9169169d0ace2ef87950f3a0acc60743478f2a2aba181c79517e90bfe3f381a883071194065818316da32c217dc3e301d10bde2428755145d016e2f7805a85cf17142de8a1700e62af202dc04700b62e0a110c6b7044103562b9824b049217b406a42a988be0aa2163c1ff063e2dc2123c03303a20be417b82c705ce091c01542c186ba074211cc00f0471093e291824e81fb115c07e40c78912031a151c29b09ad0a1e1dd8b5485074004161848b088a118c141412b8256129a031c20300c509de1018c8a808311cc020408b88da00d43b640378f420a1c0458037175a28ec57385c104ee417c5d1829788fe0bea143c7a1006e0b04143878b182e17042ef8297054617da143c16d058200dc045828701d90bee2c38174850f161c2e0905f0906177c05785f7028a22bc7ec82868583022c19742a3915e3f6482d8c1c850f2bcc82d8bf684f30c0c42841518b820542096c88f17b1022e3d0808a817309d438a871920c2126c0e28471025a09ec0e8876b0172174c345850f0c9a0dec17d408b81160a6a096c0c9018a09e2045c08b025a05b20a8c0bb02a109de3c58bb284e31e745d8412d825a0a6211fc46d0df61daa0b4c23f072504b6076803704ea418438c90e1026204b43ce8c1a825b294483086ad20be17042ed85f7115e22cc44387e305fe034405281410f3a2acc5fd8c2107ce2ee201bc7a1025a030482f8036825b00dc8f3822f1f9a04b410581690f162c020b4d01108e6175c3ad81c3092a17b438182c11f5e45342dd88a90277148c09d412da0be02ce3c58a56806f03b4143820b04220a8c06085ef038a1d7424d906104ea449486287d10166158c06e81690aca00dc2dd834700b21754528812d04e21aac13b412d88d604b40f143478f2a2ad2143c0ed04160844143832f8f3a2bf2143c08b04a31e7455940ed8f3a2952054c2bf066e0c62045c5ef0eb645542eb901123da02a404580ec82db1e7460a404d8f163072024c251009a012400a4019a34e006207bc28707061daa00cc16d003203da191c2551e7d0c263c5830886171e743c5879518f90c263ce8a7c860f1e7458e42ff8bb63f22178c79d0f2a29ea175c7950f1629fa174c78b17990b5e2e185c10f16313216ac7950f3a2f2a167c7950f3a319205cc6c301720cba159c16317e10ac659c81a3168d09b63ce879515a62f2c53d8c0f04da2fc2157c79d0f2a2d3a136c47d015508e6009823904d90a0e14182f283031d740c042ad8bda1c0a07bc16d0ada03da12cc2591fe50aae16380308553116455442a78586118c84f9014854b0be432082f285471e5457f429da01a2b6214dc7a10f3a1e5461742998f161e7461842978b0e295a147c58118410a2e2f6869d0d3e0c940309056850b42b48324279806e4312127c4710b4e)))) (q (q (q (ReplayFast.packedGroup 6 0xcae5c48c51065630021b4c367023207145dd4367971205ac5ae42598b3607ca098c237081a0962025c47102621a740254345868a0cf459743438686054a1a6cc1f111e2f5a1a4c09f05120d1e630888f17d50cc60138c6086572dfc18f42fb96ee02ec55840278a3e15dc01340cf8bc214040674235846a1dda16bc9e303ce29d416b8a770f0a44f453c42d7865629d211ac8f7105623d4424823483cf079c53a89e305f629e447382d685f7278c53a81110961079e51b8a75147a296c34a81e7140e173c22d80bb22c6208c42e82fa83cf28dc53a8a3d13c6284c53c81e705af1e1453b41e793c6079c1b38a1c83cf29d452d85eb05ae298a08fc5e905ad016623583ab023e01640f3432f8176229418f426388f20f541a98263014d0cae088878914f107162e7869501760c7c474914082ab126c8308275038a20cc19280b902a90c8619086d115310c867a886d71ed90c1e2e78bc0801711c434f800a847b0b0c248823c85f74504531419f833e3c4a051c17301450b1e02d824b0159095e42482fa8497073c08880c684773f1418a422f87da05fa0e7c05b069906a61ec817f86420d2a063c05b018d056686c81a8826711fc387813280b71e8402d4109919a0eba07acfdb014f114423c80a680b7011402d810901ea048c14541098f3a042402d85c1006e2acc6138b79042217642be82ca82131e7407a805b008a00dc5598c27042215f41458c2704f6174c610851f20c209d424d8ab3038a009c5ec815902a903d602d829a81531f9444d80f480b7011456d80a9008a00dc02d80b1990602c202dc23b006e0d2402d85c10432013411085d9059503ee3c583688153011456d80a9042202be3ce80fa81531e7401b805b015217642be85c106ba0b2c07d40a998e22b2c5c98697072a314a02dcc83008b016c0228a130152082c19740a980b60114509832f00b601140548a1322aa478c31e8473038600dc08486a50d0e1a0c3ce8c27028e15f42ef875d0b8217dc05788af058e11d42418fd920a2112c5d881f1077a0cc2084c0451f9a02a602282a30152087c01b817f028e15f42e080af0906014416a407b8fea2124074404580b601ec022822f065e00dc3ce8ab3184e051c2be85df037e17042fb8109015e22bc5ec8425111e073a022c0450422082c1114045806e01143ce913d060e051c2be85df037e119c2e085f7015e22bc1638419084a092c54f837b0a02215428f899d158e0bbc3d28a970ba60f4c554822b04ad092e2e085f711621f9c1258385063e223c1bc4307806e44f43ce85df0b822b2c5c9914b0597324418f4045843a1e74544857d0bb217042fb8109115e22c457887e7112a223c022407b80b60e0414d913d006e01ec0bf424b8b8217dc45887e702120c7c5b3407b86ba01ec10f40fb8f2a2b4a03dc1470afa17642e085f7015e22c423f87e7063e0d1c3d2879d0fce1e54165405b80b60cac1838037061608648aa91e30c7a1a941a485dd0b8217dc4578fd905fe03ec0f884750906034403d808280b700dc1a485dd065608642e0836f00b617dc45887e704960c7c026436f8b820bfc1058147090e02ba195c03706160d241954321821a0c821a4c57d04310cae2ee821905fe170410581470bee02bc4578483090e11fc7ec81f101a20db400380828147028c2098f0e84af095c195432d84560954797432b8bee02bc4588421132105d61f8817486071e2c181432787fe1fe218dc6151911011654480451619075e23881d685cf0bd418d877082b3126c0e2875d0586190c0728fe5014a056419341d786aa19340eb424d88fa0ea20e7c5d90b82308428f88550a02306a0d3c46102e609341aa83fd133a1eb2058c5f109361f448629125038a1d7423381cf05de02c40d342cb97e20dac56941d786aa12541ff8349006a1c6c133904a808b06f428f838503ae043c02242978de21fb212bc6e91189065e496808a808b14e420f804482eb15f410589fa82db0d0412b404181ca245c0fc4037808200dc056c7a102d900de0568051006d02b60568041006e04540cb40ad815a01040ba40ad806e045401b848b20521e2c02080ad01ab1e7458240ad80820b9c056829701a902b682f80ac85930d0459442a58f422aca136c7a1183504de3d08b7880eb174c8fb8130808301042f78137006d010603a8041070501d60208075041a03b401b88e705e109861a0822b1f0901d6136804100ea09263ce87a114a9010e23984990bda415c196832b05921c5438c843f05960984021802a80eb00dc24c85ed0bbe1704178905f100e40a41be807300ea1ab42d382a50fca1f9c7ec8887116217dc2b982490a0214642698569028207cc23f82b38f3a2932152c79d02d109b6020830882d328e418f8a08809b1e2c1364041806e0a941c3804d0bda1264403877d05461aec35e8040809b013415282b30416177c2e0836e809b0e1c15287a10182455434788b110fa0efc02640df81be038c0144043808600d40b4408b8bae455403b808a870f0a9401b82a305160df43ce838707131e8457e4387845e0a2c82f83870bbe1704117836e870f177c3ce82c686fb12642f691df0d7601bc3be87150d7a1d6c161847104e607440058fd085171e8414c427388e21264161864304e616ac00184450d1e03243d98771017a091437b803c84e71264161828b0f8a) (ReplayFast.packedGroup 6 0x4341a58d830fca3f64074801b0686302200ec0e106c6127400582090eb6007424c879f03fe2b341a481c308e645548f181fd18d601dc31e86f5100e089c18740ef80ba1df200ec3e906c61e7c1048b95178a03d400e40e98fe200345b7401d841206fc0ff87f70039038623d849d00160384367849d00160fa482f879f159a31ac2bf8108809311cc2eb9165009103862e7827701bb033436740cf867a0cd45ca40cd8f3e232a05ec83d0f860af411e40a1886e10fc1ac84488137163c0dc408f86a61d5449b87d50eea21245c2405f8d6e0b6202bca8715562b1404f8ac880530b0c014814280833f3406c400b8016310c3cf8c1280630dfc61a402f85860102014c46f019a032c0f1812f0236037a005c9a1001500765e28b9517d6098c604401b8b9e02ec63f87e9107e07941ea835306e20b440a9400b85460b5c018801d185a30640178bf91f9a2ac4238801b00162cec1f2802905863fe405a80c9009e2f5c4b083530ee200fc56b404f88e20b0c17a8ff909321d743218245017a1af435d83250b56013a014cc29175e1acc12a833b012a0c5c4168883035e17a40988afa8017006c0178bf91f9a2ac42388029058612641d08ff9001608dc05a8bd709260d4c01f8c1f0ba61dc437a803d23b500a600d8c29183214040178bf91f9a2ac42388baf0d6600a41e9840d17ae115c1a9809b012e30940af871915f617a406b851b111220f402b8c1f0ba61dc4155823c803730a460c802f17f21d74347869f00362cec33a805f011e10440508baf058612643218325099a032405e40a18d66095419d86d911a2209c18b809581a2035c8928afa811f1a3c59d805f17f20f9461486750d3e11c40478067031a2bec050835109320b0c387911701a2448422491470dca3f0a047cb3b07ca30a433a8c19175e1acc12a82930e26041c7ce401b8d1e30a460c8501005e2fe47e68ab10b9e000c04783d3081a2f5c1a9809501362ebc0338afb003602861be8c2480370d4c2209117108e034443e801b025d026e1a9847d0d66025c61285ed02be2bec2f480d70a362224448883d0ff6015c4c281f6812f1c3c04b40958d3e1a74238870900c2309404b8095175d025e2f0847d0d66460457d9125218a03440a0851b11160ea2047c68f00061a7c34e8c29183214040178bf908e21d7405080290586019c24c818d030a0d440e8831106be124c1be8afb17f23094387814f222e3c9c068809702f100a604d8c29183214045d78029011e11f43598afb184a17a406b851b11221fec0fb8141036d028634780030d3e1a742388061184a023c04ac18d030a1b940e8408f8bc22ebc01486b315f6035c28d903b16f901fe38783e5029e22ac80c80e880af115c330403f88ae2d643788a26805f3f3455885cf037a11c461484950c72021457d8baf0906306428086b30bd2035c7e488891122221c3f387fb0f4e23440fb8141005e00fc59d833b063210a482f901f10a630942e9851f183d00fe5d78afb1832035c241809b080e06cc082803f016a077420e8457063a2f5c1298326807f0be4078843f058a06641e3402f892a1a3c01f802f16760cec33a86d8805f101c1e683cb04ce0b0200ec2a318522ddc34a8c2d0142019c24c8afb003a2fe423f802f15620bec2e7845b183214042f49141038a21ec4428887108a226c3f780cf03ba309408285ed100e1df435686bd0d761c2428d806103da01d460f8e7d17ae11b401a823f0c820e4c1c883511fd500be5fc8695202247748a78125016a041460f8bd70926171c378845506a60dd442088812282306200ecc2916ee1a5460c802f15620bec2e7845b22822214412805716760d0402f816d05c62f5c15e801c80af126404d825f23f6101c15a82290c760b9402b82bd065100be0338afb0bd2140480891dd229e049405a80ef020a025460f8bd7011e038c134807f0b8e134c8a0887b10fe221c44b8519005e1ab41568c248143028461640cf888222ac1a640a196ee2ebc15f8c29066e02845fc847d01ba2bec0af9125184a03440678c1881bb2ddc614809981322eba050cb7718522ebc31c8afb0133047c60c404183f2072424b80e502ae05740208033025d00a689290c50c7217f407080dd02ae00a2018c0310d3501be5518a9d023e2afa018c06f1f9a1e7c63c8acd0062019c58a8205010a0284604403198f20b5c0fd8fcd159a31e416b81eb040a00c2014c099005108f623882e6810b12641618471000e038c03e823d0322091c13586bd010901be16b879f18f231541278067162a2e5406c806f1599093e62a8b9501b22b3403781fb962a04c62f8849b085501be102806e825f026c07840d98bae3f7c8a781fc808f0d6c02340a186fa0d246354031962a11ec62a847108a62f1482d80d70fe63f643f3885f060e04bc05a810503f62d240988beb07d6262406c8c611812174c1a99117203e1db4635869d0d3e1bd401885ed049e162c05041fb86720fd425240d9978a11c422983eb1312129463083390ba62d2480f876d0136101c34e869f0dea01a417087130571028603284a080df0c7c3f28fd920b62f1424c85e908f607cc0a081f501a2036460483ad07c231ac19f880716921aec037807518c2068c0508bea80eb162c291807481b303641e983eb07ea2fac0fd8b4881b30cfc5a4840701b10dbe57181c51615)) (q (ReplayFast.packedGroup 6 0x30a2021c18f0d8601bc3918fb68063027404d401d87b2023200cc01911ce0064221801d11ae0074467801d0f122f2462c811f188d00760888019815621bc00c800d16ee048c033912515622ebc0688c19066e1acc00e8bf908fa42a4414881f1826008622d91a2803b003400c8067175e30645bb912501a2048c55891e7184a1784609801b88b61a5405d81af2046458a00cc86f001a2ddc00c8a5319b2304c34a9011016a175c00d8031003a099402c8c1f01c6171c0108c19228221f4469804316760d0433a80890db1010e5ba80428043294c60f858515f62fe40a28c2502e616443878f2b1e52138430a86a4803b006c00c800d14a63364239803109322fe480880c323ba175c0e181cb15f62ddc3ad80f100a624b422582bd003a30942f68505004204ec0c0401d88fe06fc2f2801c806300345bb8c1301322bea00ec45506a6033a00dc00d0032294c66c8afb08e6006c24a81c3003a0d540cb401d801a294c00c8cd915f6038400dcc1301322dda00cc019001a2ddc08888ce803303a400e801b091a3f5c08880f50062045400c86c300de3d0c3c480f880df01bc3de8bc881f32f246068255169903d600d801d01d2123423684aa81d321bc006801b02462ac40338baf0232304a067c70f029215fc1468847109a1f0c44f85a10abd007600d801d019e063c23380e9042e00c2074c16f2249033e055801d803a110c00d40318312033c39180171819007600e886f0036104c86283b904e9007600d801d00ce21ba00ec00d175e0cdc0068a5317ae0fc47a4401b803600345bb88e700362b8c1b38b808037006c018801d001a2bec20582ef11ad033e3918801000100c600e800d00362bec577846700622bac8d080cf15b900c62338aef066e03a456e867504560fbc018840515ea0d4c12a847d0542206441388450f120c541d38193163103a62078f49133a0f6c57a401b803a006c47380aa819f0d0433a80a5059102ae0bd800a814b0c147a640578de2044c4c490132321006e00e801b01b21e24052403184560fbc33a8b7a803700c4509801a803b0074467801d00ae235a052cbc915a20464623408d87e22f4202bc01d00ae1e245688c47038a3162037c6b11405015e02b8051003a1e245e4837f18b100c6006803080af003400e8868806302ac5d7401d801a01bc00e8b7715c628dc509848f153a223c5c6810f00622dbc23f8145013e2e442f6877d0e120f9c3f04031911e284c51b8ae308da0ff482f899d0b222e440d38b270afe051c1fc8f24803b03a4509801d025e2a1a00ec06f01d2223c2478a13019e0b5c00e85ed232a1df43568715003600f4177823f07a61024347803108b6015c0e28c01011a313a018caab157e2a542f483410cea1b64286905c8037006c018405797fa30ec0a283e70045007603780cf01d20b5c4478a1300ae239c00e8159014903ae2bf820081d3033c037800d15f6304c006869501d603a455840eb801a294c5fc814508fe18840758c2501f2307c2e38585183214042f4905d073e1fcc082887d0a160052075c5d7028a11fc2bf809f075a2d840998c1f0fe604142cf851d0b2a127c37e887d0a9a02d426040cf80de06ac0068afb00de0d5424a846d1826306408f81c5175e2ac40e1819681570dfc60c406f801a079c0378b7717022b8c5b28a13153a1fc42e782ef06960f4c3f28fd920ba2dbc82f8b91028e15fc0bf406f83ce0034037811b021203d4247812f0156033c1ec8bfc819f043422d80ab186a2ff42f4847f06a641743f987e7107a033c07581d48157173c0e2832b180217b423f814523c202aa084c109023504be1b78b0282372f7c0e28be68213125400680f520be119c4ce87d3021231045a08027201e30ec13f87c682131a5418f80bb038a1fac5a1882102d903d660980e9838a3062037c1e7001a03a4078806f01ea2ac455b8aab091e006c55f85e902c61c240d2877d0d7616948d484cf118903d60f3800d01d201bc0788a1318262fe45ba8c19023e17a45d781630e123222037c00d00de03c65eb8a13154d03a657d8a13150d01be006905f00de03845588ac908ce26743e98a950afe0d04115900f09ee3e02070d05f092a1d6c0e1847316ea45548f18c8900ee18f48c486f505da096c0d0832880df01bc5098c13175e05ac60c400d8f3e003462140cf837a04341a980ce80632c0c0188bb480bb11b402e901f0486412a067c83d0fce07640ea837106ea166416d82d305bd029e2f285e918a101be551837f157d007603783ad003902965df837f189d01be5e1837f18a100961fb8024803b2e9c1bf8c0080370da4037400d8d9e006c3cf8c0908ee2e54228800d162a1274005817b0c42048c566820f063e054c3f280cf108a2f1413a80e50e1202940a084b717d6223c0118c6080371b3c006849d0016417c3cf8b95162a31ac22883f7024615fc56685cf041e0c7c3f38861014e2f1407280a5028205fc6568346801b1b3c24e800b02f60074310801b04121e7c5ca8c0917d631542f4800d0fe63f643f3885f06920c7c0538c6b159a2f1440386bb01150076367801b08f61274005820902f6417c3cf8b9518aa2fac635845107ee11b444781470afe31842c88cad073609046438acd0e1222a4045868b20a1006e24e886f093a002c0bd836301c2104c22783e908f608240df801d0b9e) (ReplayFast.packedGroup 6 0x4e24190a6801b11542e7832f084e292a005c35304aa0eb40a78932800f00440f04001800200346418013001a00040aa886e8003004c00684710eb6000400382c31856122c0ef4007802600048b48007001605ec00a8013000e000400c800d22d2223c7e6800b118200741868203116900764608831103a0514574801d0e4e1e2438687f504ae2f1200ecad118c603e408785850046067420d88370fbd006689e800c802b20d441c4001801a004c00080070586006400a886e8033032c2eb91e31fe60bf200ac00b02f6337400682c308e21d6c24c82730c4205cc15d80151a9e105c09584e303a50006005817b000e00041ee841700b2337400e8f48802b05cc0e3400190de00340098015000226a457d4015906608dc238901f0ed602fc08585a50b561bdc326877f0efa19940154001801605ec0068013000e3f3466e888f10661a7400080150dee00d400c84a104861c4c012401982f633740b98019183e1e7c6304025801a004c11b9216800300340098237000e002c0bd84710d3a1a7c00a800102e60a142f6806102420e4c0e8843706ae0a1c3c0806d056d0006005817b0002164400c8f130afe3172000cf17001a1a7c34e801300c2048400081d10e5a19e478a401982f61644789857904010056003800b028a0062003c013001a001c3d28014800f1d6c0038fe501c601f200ec01d068a2f1419c8b48802b0054437401d975e30a419d8b3a802b004c1aa800b02f60034238875b092a016466e8833111e417c00a80250c9a01a401d8a0f0d820b840bb81d70cba017407b8f35003a2b72012c5ab0b6203bc116401d82f617fc00e85910086043c7a58c1f068a318200ec02f004a2d842418bae802700740068ff7002500665d3801915e90076016814d007e00340098fcd0016007464188b50f12302458a820305210076005803f003a00b400680131f9a2f245688c47181a230c2e78c8306a62b4422b817b074a2c641a581450fca3f6412c81ee808705ec075403f801a004c2448471095900b6006913d0025005655b8acd15462a1c0b58abe802721bc0098059002a002c016806719b100b60098499001a0b0c238875b005a03942f880ff04e900b6009800b02f600341be802c802b0034042886e802721bc00a8013175e304c02c800b001a2fe46148ab10b9e05ec209803f19b22f5c1a983d91832140404b80b9184900fe5eb8ab1021a115c1a9847d07b205ec23881d903461f943f48c1f108a20fc2e98789051a03f46168c250dd2148c3b8869d0d3e018401f810102820edc2b9817e807f2bec0a28d8303dd004e00a801300162e7c5e88beb00b22a9c10783df067a05ec2098f48803330245fe816b1801004e00a800b02f6104c1f4800d00b2004c36789a904f6174c09c8a2b017205ec2c880eb1e09004e02c8015001605ec20983e9001a11c40f58209005a004c2e986cf203e012c25087190e2604d400040159342002c0068015003230b46148baf17ae304c60c8afb0d663f3455885cf23ce025461285e11f92222444a8297183e174c13d4019802a002c00680590d9e1e7c0668beb162a2b3413d820f0ba60cc200ac00b001a07ac00a8c29175e304c60c816b1f9a336200ac47b00160054367879f019a310c5f5801915990056005800d01960054082802501b900be62880a7178631ac0b38c40802705ec09c80491dd22d6c553400b801a002c009847105ae085c6418a291fee12b4257847507a6102c3c48b1518aa2f146048beb169217ac35b870d06a61ddc84b8b8480270b5c009800d005e017c00581950222063c5a68c0d18f22f244a5833b0085004e02f82d7001644bc00681111632004c06280b51f9a2b4462385cf15d231e46068b5708e22fbc22b835307b600fc63185d300a61dc462c84bf01122f2403786c301ae46040d78c6f1112162c3f380bd03ba347c082806b01cd022616191a112c1014e00681111f9a2b445f783db016a0d4c01f8c6308ae03240628c470b9e1a3c62c914110fa221442387ef08820774637810502ca014a009d12f001a1114088847101120b0c24591a1054e0bcc0d6801304720d8480381cc811300340888c7908e22f2451484ad00de1b0c5a680f908720cec179826f1f25017e00682d708e2085c00540599f9a003202bc455057e017a029c58b01a5012609c8a2b1dd100b615d80a28033173c13b400d8032014c63c8b95001a30a40168089011e2d241998c0909021c3462a85e70d6e08d2016c02d003200348b48c28805b00645f5805318f22e540068c2900ae05ec02c8b49165a01240468c09011e0d4c38683ef08aa1d5419982bf04aa08cc18988471096086c40f883d05ee206c3fe82dd06e60dc40de81c1053e1f5c01686f1022d023600c800d185246b402b404980322fac02c8b4907de2cb40068c2900ae2e540298c7908ce01246b98f33080a3024046808f91ce2f12046c48107de115419982bf011d01660068019185228a402bc019172a2fac22a805318f20034614846714ea0fc402c8b49165a022460484150e1a0d4c8478bc5066609545c28847109620f440d83730e7e0a82024cb4917d62e540249167159a174c02b8c608113003400c81871851016600c8beb14ea2e5422a805318f21d540068c2908ce2674604870d0902239c5e282bf164a0d4c0df917f0501014e00c800d0222))) (q (q (ReplayFast.packedGroup 6 0x10c01285df0f3a0a9400c802d012e223c09b828f003d009e00181bb20be17b4151804902be0094020879d054a10ec0d1809b0ba6148c03a858b027e1db437a80650071009602180490546081c0208250802f2604289400b88aa01fa001c00b00060234473830a80071e7400b800b0052000c033802b007e0094013402b802e002c8c5802791ce00ba001c57b00160a8c00b8019000604dc01482a50bb2019c030802a80331e845ec40178f3a002c00b8067093200a42a88031004e452c01f88e70b8a002c01482f10032087c0a3836b045e1f941578fd9133a097c0f8843111b9009e00591c311ce0224013821e8063002c00b802911ce02ba00bc79d0016019c02182a300520a9410380170876021409b85d90af600ae056801f8b8a0b2a00bc029004e0a92005c79d003e00a4110800b0612017407d830b006e119c00b8fa50789007e005805d00561e7401480370016007c01885510162119c4ce80350b8a00fc8a5805b008a018c0a3822f1661011601b800b00621544058802900b6452c01f85d9147e29940488a5c806b01dc0a54031803e00dc005805d00520bc405782d5005e17140318081043d007e005805d003e00ae03b879d1489007e00580370052154400c80b1003e00ac1b5810d002e1fa43f1817500a500ae1c180270565007e00f82230f3a036a00fc79d007d00661788089015e005e10885c50139002e3ce800b006e005c10b84670615005e00580290aa2088439183c5003e006417f8207002d007e00583c50052088400f82ff004f081c144401f86c6002c17483c5006e0c2c2338029044206f42a887231452320c03c8365009a1f4c02b8b51045609543878f7e801700dc2478ffd0016085c2338035006e002c10b846705aa027c098821f0906022c1ae8a29055e10142478ffd0456009c180801e804f022c10b846706ba00a4057842f080a17641e483c70e12050402281f3059e1fcc3f3806d020a00c2005c037013e04c42478ffd145200a43d580a100162bb45d482890055002e2478ffd1452009c89e800a804f2bc45e98b3507ca053c1d6870f00f5002e2478ffd1452002c23387d301460a24013805f1805028e56f8ae5065a2bda005c2af043e002c04440a1954a2aa454b81ff00162a2204fc037013e081c0988111043d027e01b8029022202ba01bc79d0f4200da04ec57d013900de01b807714a900de3d0879d051609b42ec80371762027c5fd863915fa15ec04880ac813f00dc14d809f15fa0eb43fa87af029e1764387913f051204b404d40458152262201bc0290bb217d405087a30f22084c106804515aa006413a9061224a431431c87090d5a03440a08ac103fe00dc43140a18f3a00a45598061013f04c4046400b87ae120c005409d829206a201bc84b109a1ec444f88c8805300dc5098029003900de0248029808200a401b405b943e016c582402980520c2a03fc6f30d2e0a72014c02905361194093821714520b5409882cf01120abc03f821e8123170405b4029812200a4028804881371e74610402980520362048c051053501860e582070089013e51490290872050a001c75d09320184321804f01be1a3c34f80a100063f8a01fc091007d026622b8b62812f1d6c139409582f6092a047c28303050236145886e80c30324030408b88c6085a02ec36300b900961b18024805b0d8c016407782f60b1a032c065203d01be21a827c80bf123c23385d31d9a085c4628073203e01dc870903f0ef5016622a822b07ae28c2022ca8904262bf2012c059004a0114124805f227a0baa02fcc2b091611a4161875b03bd01160228363230e0162012c025006f073c178402586c6016401286050091009600e8037111e128c02f836300b200940458b7506350096163806f0706177c2fb88b10fce1e7401240898f3a0f42037c5c50b822802036c45b0b8a076202fc36300b2461c02f40698f3a29c2030c2c308d204a202fc36300b2019c145405d8032016402f806105d6017c030806900ba081c14a80f280d3017410680b280c30b34124805f818e0b3410a820b00b62be202cc02d0032012402c82cd05d6223c02e87a50f1629b404f8a4e80bb1e2c51140598092118412e81cf003200b42a8817300b2051c2be819e80b3016c06a40538f3a2bda025c79d15bd0126124804580b602b2021c79d071100b6021802d0056006410e80450416081c024912f14e228147e6804a80930874105805300920874105820700a6102c09282ef0441014e51a8a7114b2047c5304045805600640168043225e0112025c79914e5011610e849d00960114538816b14c1012e1638a5880933ff42478170808700b48978036807f287c1088a88805b00ac00c81b10f3a0e243d082a3111e30842df8581005a2acc10385df016e09b2016c125006d00ae01f802b225e00b201fc79d174100b63d082708057054402d81b480470cdc0ed4019803204c401540198056008c0168037007e02c400c403f8f32291402d8be08077183c4c340358f2a2fc2016c0230f4200b2015c0230056110c181402b80461e84015402f8f2a1e745f8402d8f3a2f62015c78b17b9008e011813100461e8409e82c701d900960b48a5c80471e8401188c70531008e3d08023004a031c059402588da4262011c16101810076063830880332f8c02d8a46802b0d4c23e8ae122b5) (ReplayFast.packedGroup 6 0xf4c247902900ea01740bd810d082a003482f807b16be0192002c02100221e4c0168007008217a404b848f205201d402e8a2900a60434101800508060022002c02100221e4c0168097091e001c81480750406017408680410bd212a42318095000a0034004c07302c61cd46544007859a025a002c04106fe01ea001c04f08c60044766913d000602140134003a27a0044231821700060024039400388c612b4257840b07a644f47668c831452085c0028439086e0044022802b00b6000c007802908be17441a986ef1086035c88b806d00c6162c04983f3000e3b4c76a803b0dbe1cd476b40078872001c005909f0039002e05a803300d604143ee81dc80131e0c03840058f12000604c8005009600f4017800900ae002c030814508fe06fc000801706a61d4c01f85e9013600d4028803915c21fcc00940058002026489e8004801700040058c830095002e023800115b600d40de803d005e002402b801707b209d438480990016019c3a980150071005e00f800101320b34002400b8012015c01e802f028205140a48061004a01a2004c01101320024002800b232a0a8a005c00b0072002404c8043000a4184030803d005e007c1a9804d07a601a48c0803e8017002404c80050046126400c80910651002604c804d07a600f401780090086007c1a9801700be103c02a8035024e023c01b80310096020c0054055809a005c02f840f0132010c00f86ef08b200f40178353001200441e98ff700a9010e008804300990156041807f0119002636180390d5a004402680590e12002400f804388160a8a004c011009a01541b1804d007a00bc0218411001244f402540598072026402683d3007a00bc13a806100b217b401f806901ae1e5c8e9805f0816007a02cc77d091e0062011c04d0046004402ac40f0545008e04c80230f2e017a011c03d004644140269139034a011a011c04704a60264008804d07a600f401780670932018423f80230bda0a8c205840f1fee1df400f804300961c241a986ef00b247141d3402380d201bc1298099002201341e9803d005e0a8c387840b081e01447fb8055003e0aa404188470dde008a037c03d005e05040a781f900c100f601e804d895e000200cc01900bd00f601e8047800a026201ec0810032017c2028057092a0184008803d040640a401a403d807a1e9400f403d80f21bbc1f88363091240a425684af006a118c201810d0139006e02680790d4e01fc130400d8c0a12bc2018011011601740248079001a01d4232808f0e0e1a9c03f826100990036008808b00f2006c01684af080a014c20180490c0a122c101800d009a118c161808900fa06440378087201600f4023818c801b01e4024805d07a60d04115800d00ed021e037900b2292401479a8423046101be161806f010d02462188ecc8117022c25784051fee02443c980568123100c1e986050122027c08686ef0139027e3c9801e813b117c40b87e9107e1e4c00f808306ed02462488203095a10c4048879300c1024624880e5219e0ed425c408b80a20242044c49121f9008e41e91728043000400dc097004644940688adb0022320c04487930082013403b80210036479c2f0806481131e4c03a402380ce022a010c067002202243c9801115b601d4020912501a201cc23e80231052207c0108076813704341018c8e8133004403c40818022020415140978f1200443c98028812b0044026409382b6047408140918f2600d2046c5d10539022e00880898f2601ea042c78300f5002e2e4800a8007000c07c408380062cb203fc0030ab901ee0018bc680f3000c63b40778006311203ac003159d01ce0018c0a80e3000c606406d8006318a034c00318d501960018c6c80c7000c637406180062c5202fc003185101760018bec80b7000c5f74057800629d2029c00314ed01360018b968097000c5ca404980062d2a022c00315a1010e0018b488083000c62b403f8006315201cc003178900de0018c42806b000c566403180063182017c003181100b60018b168057000c58c4029800631ea013c0031791007e0018bea803b10b48b640018006000415140198f3e005e00180110f2e31da008c0030001003e0018c58801308ec1eb818a8007000c00c80110012005c07d400980320024514801d0032044400c8009091e40a4514801f001e0bc405785ed01120dac3be835307b21f9438488450502087c08a90c505aa05041264025891a3b6200bc111005d00468c3802c80130024257801880130d8c0048415003a006482f8095000601a2007c30b20be007a004c019080a002400b818f0082003c112804b040e07a400c80730ba61e74158400f8012010400c8405002e063c473846706c600942568111087211d417f8221004e020c12a802900561f2c008800f0126032435c402b804e0d4c22b85c50bbe06fc04182f305ea02d434f819b0fca3f640fa905b00564414083832106c900ae79e8d7904f100a61b187d306460132013c36d0f1e0f12012c0090082006400b818f02220bfc1038220802f006400181110431002600c840507a60d8c18582af0112123c1a9913d205212b41ae80af089a08ac2e2801f031e17b410f877d040e005c04c8105059e148c2c5800900e2439479a84ef069e152a00fc795000605f200cc08d0f42009c00181bb054602b4024815f0082)) (q (ReplayFast.packedGroup 1 0x1e4c0028007012e0044024848f205201d402e8003227a025476483050035000e00880490cea0174010802d0012014c001809505920d0405240098022) (ReplayFast.packedGroup 0 0x400882a3095e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29746 : (runProg 6 (evenMask 217) (s29746,get4 s29746 0) p29746).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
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
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [12, 60] 1 0 (by decide))
  have Z5927 := (m.poolC false [43] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5947 := (m.poolC false [58] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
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
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [60] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6247 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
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
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 58] [12] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6527 := (m.poolC false [27, 58] [60] 0 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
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
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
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
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h60 h64 h72 h80 h88 h100 h103 h104 h124
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u102 := (R u104 (R u100 (R u72 Z2069 72) 100) 104)
  have u112 := (R u104 (R u100 (R u72 Z2074 72) 100) 104)
  have u120 := (R u104 (R u100 (R u72 Z2075 72) 100) 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s29746 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3472,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z776,(R Z4912 u102 102),Z776,Z776⟩,⟨Z1442,(R (R Z5682 u103 103) u112 112),Z1442,Z1442⟩,⟨(R u49 Z2505 49),Z6496,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z141,Z3675,Z141,Z141⟩,⟨Z995,Z5058,Z995,Z995⟩,⟨(R u29 Z1566 29),Z5879,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2682 49),Z6692,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z447 65),Z4054,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1149,Z5267,Z1149,Z1149⟩,⟨(R u45 Z1873 45),Z6106,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R Z2994 u124 124),(R Z7235 u88 88),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z568,Z4328,Z568,Z568⟩,⟨Z1347,(R (R Z5476 u102 102) u112 112),Z1347,Z1347⟩,⟨(R u60 Z2254 60),(R Z6306 u80 80),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3263,(R Z7505 u88 88),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3531,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4935,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1473 29),(R Z5734 u120 120),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2522,Z6546,Z2522,Z2522⟩⟩,⟨⟨(R u100 Z187 100),Z3733,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z1011,Z5100,Z1011,Z1011⟩,⟨(R u64 Z1624 64),Z5978,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R (R Z2781 u102 102) u120 120),Z6803,(R (R Z2781 u102 102) u120 120),(R (R Z2781 u102 102) u120 120)⟩⟩,⟨⟨Z492,Z4116,Z492,Z492⟩,⟨Z1190,Z5316,Z1190,Z1190⟩,⟨(R u45 Z2090 45),Z6156,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R Z3047 u124 124),(R Z7332 u88 88),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z593,Z4396,Z593,Z593⟩,⟨Z1374,(R Z5517 u120 120),Z1374,Z1374⟩,⟨(R u45 Z2307 45),Z6358,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u64 (R u60 Z3283 60) 64),Z7586,(R u64 (R u60 Z3283 60) 64),(R u64 (R u60 Z3283 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3568,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z925,Z4979,Z925,Z925⟩,⟨(R u93 Z1494 93),(R (R Z5802 u102 102) u112 112),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2555 113),Z6586,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z270 u8 8),Z3800,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u29 Z1056 29),(R (R Z5168 u103 103) u120 120),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1712,Z6014,Z1712,Z1712⟩,⟨(R (R Z2836 u103 103) u120 120),Z6881,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z512,Z4182,Z512,Z512⟩,⟨Z1214,(R (R Z5385 u102 102) u112 112),Z1214,Z1214⟩,⟨Z2178,Z6212,Z2178,Z2178⟩,⟨(R u64 (R u60 Z3064 60) 64),(R Z7417 u80 80),(R u64 (R u60 Z3064 60) 64),(R u64 (R u60 Z3064 60) 64)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4496 u112 112),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1403,(R Z5568 u120 120),Z1403,Z1403⟩,⟨(R u45 Z2331 45),Z6414,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3359,Z7719,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3615,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z968,(R Z5030 u103 103),Z968,Z968⟩,⟨(R u93 Z1527 93),(R (R Z5843 u112 112) u120 120),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2604 113),Z6654,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u72 Z331 72),Z3868,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1118,(R Z5213 u102 102),Z1118,Z1118⟩,⟨(R u100 Z1846 100),Z6060,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u113 Z2928 113),Z7182,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z545,Z4256,Z545,Z545⟩,⟨Z1304,(R Z5434 u102 102),Z1304,Z1304⟩,⟨Z2224,Z6258,Z2224,Z2224⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7451 u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z715,(R Z4676 u112 112),Z715,Z715⟩,⟨(R u60 Z1420 60),(R (R Z5621 u102 102) u120 120),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2393 45),(R Z6458 u88 88),(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3433⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3495,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z783,(R Z4917 u120 120),Z783,Z783⟩,⟨Z1450,(R (R Z5698 u112 112) u120 120),Z1450,Z1450⟩,⟨(R u113 Z2509 113),Z6510,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z165 u36 36),Z3682,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z999,(R Z5069 u120 120),Z999,Z999⟩,⟨(R u93 Z1580 93),Z5935,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2719 113),Z6748,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z466,Z4059,Z466,Z466⟩,⟨Z1155,(R Z5284 u102 102),Z1155,Z1155⟩,⟨Z1943,(R Z6122 u88 88),Z1943,Z1943⟩,⟨Z2999,Z7280,Z2999,Z2999⟩⟩,⟨⟨Z573,(R Z4340 u103 103),Z573,Z573⟩,⟨Z1353,(R (R Z5483 u103 103) u112 112),Z1353,Z1353⟩,⟨(R u100 Z2270 100),(R Z6316 u80 80),(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R u64 (R u60 Z3269 60) 64),Z7554,(R u64 (R u60 Z3269 60) 64),(R u64 (R u60 Z3269 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3538,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z883,Z4939,Z883,Z883⟩,⟨(R u29 Z1481 29),(R (R Z5743 u112 112) u120 120),(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u49 Z2526 49),Z6554,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z218,Z3739,Z218,Z218⟩,⟨Z1023,(R Z5123 u120 120),Z1023,Z1023⟩,⟨(R (R Z1654 u88 88) u128 128),Z5986,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R Z2785 u102 102),Z6815,(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨Z500,Z4124,Z500,Z500⟩,⟨(R Z1196 u88 88),(R Z5323 u120 120),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2136,Z6182,Z2136,Z2136⟩,⟨Z3051,Z7378,Z3051,Z3051⟩⟩,⟨⟨Z600,Z4416,Z600,Z600⟩,⟨Z1383,(R Z5528 u120 120),Z1383,Z1383⟩,⟨(R u109 Z2316 109),Z6374,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3319,(R Z7636 u88 88),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3575,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z930,Z4991,Z930,Z930⟩,⟨(R u93 Z1498 93),(R (R Z5812 u102 102) u120 120),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2575,Z6594,Z2575,Z2575⟩⟩,⟨⟨(R u72 Z285 72),Z3816,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u93 Z1082 93),(R Z5178 u112 112),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1736 u36 36),Z6022,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2841,(R Z6976 u88 88),Z2841,Z2841⟩⟩,⟨⟨Z522,Z4194,Z522,Z522⟩,⟨(R Z1224 u8 8),(R (R Z5408 u112 112) u120 120),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2185,Z6222,Z2185,Z2185⟩,⟨(R u64 (R u60 Z3069 60) 64),(R (R Z7423 u80 80) u88 88),(R u64 (R u60 Z3069 60) 64),(R u64 (R u60 Z3069 60) 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4536 u112 112),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1408,(R Z5580 u112 112),Z1408,Z1408⟩,⟨(R u45 Z2335 45),Z6426,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3375,Z7789,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3635,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z979,Z5036,Z979,Z979⟩,⟨(R u93 Z1531 93),Z5852,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2614 113),Z6662,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u72 Z380 72),Z3877,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1127,Z5229,Z1127,Z1127⟩,⟨(R u104 (R u100 Z1851 100) 104),Z6074,(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨Z2946,(R Z7191 u80 80),Z2946,Z2946⟩⟩,⟨⟨Z551,Z4262,Z551,Z551⟩,⟨Z1321,Z5441,Z1321,Z1321⟩,⟨Z2237,Z6272,Z2237,Z2237⟩,⟨(R Z3205 u128 128),(R Z7472 u80 80),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z722,(R Z4704 u112 112),Z722,Z722⟩,⟨Z1425,(R Z5633 u112 112),Z1425,Z1425⟩,⟨(R u45 Z2397 45),(R Z6470 u88 88),(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3454⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3501,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z790,Z4922,Z790,Z790⟩,⟨(R Z1461 u124 124),(R Z5704 u120 120),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u113 Z2513 113),Z6520,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u100 (R u72 Z174 72) 100),Z3688,(R u100 (R u72 Z174 72) 100),(R u100 (R u72 Z174 72) 100)⟩,⟨Z1003,Z5074,Z1003,Z1003⟩,⟨(R u93 Z1590 93),Z5954,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2748,(R Z6780 u80 80),Z2748,Z2748⟩⟩,⟨⟨Z475,Z4066,Z475,Z475⟩,⟨Z1167,(R Z5299 u120 120),Z1167,Z1167⟩,⟨Z1990,Z6134,Z1990,Z1990⟩,⟨Z3018,(R Z7298 u80 80),Z3018,Z3018⟩⟩,⟨⟨Z579,(R Z4356 u120 120),Z579,Z579⟩,⟨Z1357,(R Z5494 u112 112),Z1357,Z1357⟩,⟨(R (R Z2291 u112 112) u124 124),(R Z6330 u80 80),(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩,⟨(R u64 Z3274 64),(R Z7572 u88 88),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3545,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z906,(R Z4948 u120 120),Z906,Z906⟩,⟨(R u93 Z1486 93),(R Z5749 u120 120),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2531 49),Z6562,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3759,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1030,(R Z5143 u112 112),Z1030,Z1030⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),Z5994,(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨Z2796,(R Z6826 u88 88),Z2796,Z2796⟩⟩,⟨⟨Z504,Z4132,Z504,Z504⟩,⟨Z1200,(R Z5336 u120 120),Z1200,Z1200⟩,⟨Z2150,Z6192,Z2150,Z2150⟩,⟨(R u60 Z3056 60),(R (R Z7399 u80 80) u88 88),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z611,(R Z4438 u103 103),Z611,Z611⟩,⟨Z1389,(R Z5538 u120 120),Z1389,Z1389⟩,⟨(R u109 Z2321 109),Z6390,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3335,(R Z7671 u88 88),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3589,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z934,Z5005,Z934,Z934⟩,⟨(R u29 Z1502 29),(R (R Z5823 u103 103) u112 112),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2579 49),Z6634,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z300,Z3826,Z300,Z300⟩,⟨Z1096,(R Z5186 u112 112),Z1096,Z1096⟩,⟨(R Z1763 u102 102),Z6036,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u64 Z2849 64),(R Z7080 u80 80),(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨Z533,Z4206,Z533,Z533⟩,⟨Z1254,(R Z5414 u120 120),Z1254,Z1254⟩,⟨Z2189,Z6238,Z2189,Z2189⟩,⟨Z3105,(R (R Z7430 u80 80) u88 88),Z3105,Z3105⟩⟩,⟨⟨Z685,(R (R Z4604 u102 102) u112 112),Z685,Z685⟩,⟨Z1412,(R Z5593 u112 112),Z1412,Z1412⟩,⟨(R u45 Z2339 45),Z6438,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3385,Z7846,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3642,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z985,(R Z5043 u120 120),Z985,Z985⟩,⟨(R u93 Z1535 93),(R Z5858 u120 120),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2626,Z6674,Z2626,Z2626⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z3881,(R (R (R u72 Z400 72) u80 80) u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨Z1140,(R Z5243 u120 120),Z1140,Z1140⟩,⟨(R u104 (R u100 Z1857 100) 104),Z6082,(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R u60 Z2962 60),(R Z7203 u88 88),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z560,(R Z4296 u112 112),Z560,Z560⟩,⟨Z1328,(R Z5450 u120 120),Z1328,Z1328⟩,⟨Z2241,Z6288,Z2241,Z2241⟩,⟨Z3209,(R Z7480 u80 80),Z3209,Z3209⟩⟩,⟨⟨Z746,(R Z4716 u120 120),Z746,Z746⟩,⟨(R u60 Z1429 60),(R Z5648 u120 120),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2424 109),(R Z6478 u88 88),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3460⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3508,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z799 u8 8),(R Z4928 u102 102),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u29 Z1468 29),(R (R Z5727 u103 103) u112 112),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u113 Z2517 113),Z6534,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z181,Z3715,Z181,Z181⟩,⟨Z1007,(R Z5093 u102 102),Z1007,Z1007⟩,⟨(R u93 Z1594 93),Z5964,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2757,(R Z6790 u80 80),Z2757,Z2757⟩⟩,⟨⟨Z483,(R Z4102 u112 112),Z483,Z483⟩,⟨Z1172,(R Z5306 u112 112),Z1172,Z1172⟩,⟨(R Z1998 u40 40),Z6148,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z3042,(R Z7305 u80 80),Z3042,Z3042⟩⟩,⟨⟨Z584,Z4368,Z584,Z584⟩,⟨Z1362,(R Z5502 u112 112),Z1362,Z1362⟩,⟨(R u45 Z2300 45),(R Z6342 u80 80),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u64 Z3278 64),Z7578,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3551,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z921,(R Z4962 u120 120),Z921,Z921⟩,⟨(R u93 Z1490 93),(R (R Z5794 u102 102) u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2551 113),Z6578,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z257,Z3793,Z257,Z257⟩,⟨(R Z1040 u88 88),(R (R Z5161 u102 102) u120 120),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6006,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2810,Z6869,Z2810,Z2810⟩⟩,⟨⟨Z508,(R Z4170 u112 112),Z508,Z508⟩,⟨Z1206,(R Z5359 u120 120),Z1206,Z1206⟩,⟨Z2158,Z6200,Z2158,Z2158⟩,⟨(R u60 Z3060 60),(R Z7408 u80 80),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R Z617 u80 80),Z4462,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1396,(R Z5560 u103 103),Z1396,Z1396⟩,⟨(R u109 Z2326 109),Z6406,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3352,(R Z7685 u88 88),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3595,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z959,(R Z5023 u102 102),Z959,Z959⟩,⟨(R u29 Z1507 29),(R (R Z5831 u103 103) u112 112),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2590 49),Z6642,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z321 u8 8),Z3854,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1111,Z5194,Z1111,Z1111⟩,⟨(R Z1789 u36 36),Z6050,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2863 u40 40),Z7165,(R Z2863 u40 40),(R Z2863 u40 40)⟩⟩,⟨⟨Z541,(R Z4236 u112 112),Z541,Z541⟩,⟨(R u93 Z1287 93),(R Z5423 u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2199,(R Z6247 u88 88),Z2199,Z2199⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z7435 u80 80),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z694,(R Z4656 u112 112),Z694,Z694⟩,⟨Z1416,(R Z5604 u120 120),Z1416,Z1416⟩,⟨(R u45 Z2383 45),(R Z6450 u88 88),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3651,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z990,(R Z5050 u112 112),Z990,Z990⟩,⟨(R u29 Z1555 29),(R (R Z5865 u112 112) u120 120),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u100 Z2664 100),Z6681,(R u100 Z2664 100),(R u100 Z2664 100)⟩⟩,⟨⟨(R u65 Z434 65),Z3885,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1145 u88 88),(R Z5259 u102 102),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u104 (R u100 Z1862 100) 104),Z6092,(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨Z2989,Z7220,Z2989,Z2989⟩⟩,⟨⟨Z564,Z4314,Z564,Z564⟩,⟨Z1335,(R Z5460 u120 120),Z1335,Z1335⟩,⟨Z2246,(R Z6299 u80 80),Z2246,Z2246⟩,⟨(R Z3258 u128 128),(R Z7489 u88 88),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R Z771 u80 80),Z4904,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u60 Z1433 60),(R Z5658 u112 112),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u49 Z2490 49),(R Z6485 u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3488,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z778,Z4914,Z778,Z778⟩,⟨Z1444,(R Z5689 u120 120),Z1444,Z1444⟩,⟨(R u113 Z2506 113),Z6498,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z162 u8 8),Z3677,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z996,Z5062,Z996,Z996⟩,⟨(R u29 Z1567 29),Z5899,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2708 113),Z6694,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z455,Z4056,Z455,Z455⟩,⟨Z1151,(R (R Z5280 u102 102) u112 112),Z1151,Z1151⟩,⟨(R u45 Z1886 45),Z6114,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R Z2995 u124 124),Z7238,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z569,(R Z4333 u102 102),Z569,Z569⟩,⟨Z1348,(R (R Z5477 u102 102) u120 120),Z1348,Z1348⟩,⟨Z2255,(R Z6307 u80 80),Z2255,Z2255⟩,⟨(R u64 (R u60 Z3265 60) 64),(R Z7506 u88 88),(R u64 (R u60 Z3265 60) 64),(R u64 (R u60 Z3265 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3533,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4936,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1474 29),Z5736,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u49 Z2523 49),Z6548,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z194,Z3735,Z194,Z194⟩,⟨Z1017,(R Z5110 u112 112),Z1017,Z1017⟩,⟨(R u64 Z1626 64),Z5980,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R Z2782 u120 120),(R Z6806 u88 88),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z496,Z4118,Z496,Z496⟩,⟨Z1192,(R Z5318 u102 102),Z1192,Z1192⟩,⟨(R u109 Z2110 109),Z6170,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z3048 u124 124),(R Z7341 u88 88),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z594,(R Z4402 u112 112),Z594,Z594⟩,⟨Z1380,Z5521,Z1380,Z1380⟩,⟨(R u45 Z2312 45),Z6362,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u64 Z3284 64),Z7621,(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3569,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z926,Z4980,Z926,Z926⟩,⟨(R u93 Z1495 93),(R (R (R Z5807 u102 102) u112 112) u120 120),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2556 113),Z6588,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u72 Z275 72),Z3810,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨(R u93 Z1070 93),(R Z5170 u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1729,Z6016,Z1729,Z1729⟩,⟨(R (R Z2837 u103 103) u120 120),Z6906,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨Z513,Z4186,Z513,Z513⟩,⟨Z1216,(R (R Z5392 u103 103) u112 112),Z1216,Z1216⟩,⟨Z2182,Z6214,Z2182,Z2182⟩,⟨(R u60 Z3066 60),(R Z7419 u80 80),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4510,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1404,(R Z5572 u112 112),Z1404,Z1404⟩,⟨(R u45 Z2332 45),Z6416,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3370,Z7721,Z3370,Z3370⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3620,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z969,(R (R Z5031 u103 103) u112 112),Z969,Z969⟩,⟨(R u93 Z1528 93),(R Z5846 u112 112),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2605 113),Z6656,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u72 Z332 72),Z3873,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1119,(R Z5217 u112 112),Z1119,Z1119⟩,⟨(R u100 Z1847 100),Z6062,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u113 Z2933 113),(R Z7188 u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z546,Z4258,Z546,Z546⟩,⟨Z1307,Z5437,Z1307,Z1307⟩,⟨Z2225,Z6260,Z2225,Z2225⟩,⟨Z3158,(R Z7458 u80 80),Z3158,Z3158⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z4694 u112 112) u120 120),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1421,(R Z5623 u102 102),Z1421,Z1421⟩,⟨(R u45 Z2394 45),(R Z6460 u88 88),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3496,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z784,Z4919,Z784,Z784⟩,⟨Z1451,(R Z5700 u112 112),Z1451,Z1451⟩,⟨(R u113 Z2510 113),Z6512,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R (R Z166 u8 8) u36 36),Z3683,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨Z1000,Z5071,Z1000,Z1000⟩,⟨(R u93 Z1581 93),Z5939,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2720 113),Z6750,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z469,Z4060,Z469,Z469⟩,⟨Z1158,(R (R Z5287 u103 103) u112 112),Z1158,Z1158⟩,⟨(R Z1948 u40 40),Z6126,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u60 Z3005 60),Z7285,(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨Z574,(R Z4350 u112 112),Z574,Z574⟩,⟨Z1354,Z5488,Z1354,Z1354⟩,⟨Z2272,(R Z6322 u80 80),Z2272,Z2272⟩,⟨(R u64 (R u60 Z3270 60) 64),Z7559,(R u64 (R u60 Z3270 60) 64),(R u64 (R u60 Z3270 60) 64)⟩⟩⟩,⟨⟨⟨Z35,Z3540,Z35,Z35⟩,⟨Z894,Z4941,Z894,Z894⟩,⟨(R u29 Z1483 29),(R Z5745 u112 112),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u49 Z2528 49),Z6556,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3741,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1024,(R Z5133 u112 112),Z1024,Z1024⟩,⟨(R (R Z1655 u80 80) u128 128),Z5988,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R (R Z2786 u102 102) u120 120),Z6816,(R (R Z2786 u102 102) u120 120),(R (R Z2786 u102 102) u120 120)⟩⟩,⟨⟨Z501,Z4126,Z501,Z501⟩,⟨(R Z1197 u88 88),Z5325,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2138,Z6184,Z2138,Z2138⟩,⟨(R u64 (R u60 Z3053 60) 64),Z7381,(R u64 (R u60 Z3053 60) 64),(R u64 (R u60 Z3053 60) 64)⟩⟩,⟨⟨Z601,Z4418,Z601,Z601⟩,⟨Z1384,Z5531,Z1384,Z1384⟩,⟨(R u109 Z2317 109),Z6378,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3320,(R Z7637 u88 88),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3577,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z931,(R Z4997 u112 112),Z931,Z931⟩,⟨(R u93 Z1499 93),(R (R Z5813 u102 102) u120 120),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2576 49),Z6596,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u72 Z287 72),Z3817,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u93 Z1083 93),(R Z5179 u120 120),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1737,Z6024,Z1737,Z1737⟩,⟨Z2844,(R Z6979 u88 88),Z2844,Z2844⟩⟩,⟨⟨Z525,Z4196,Z525,Z525⟩,⟨(R Z1225 u8 8),(R Z5410 u112 112),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2186,Z6224,Z2186,Z2186⟩,⟨(R u64 (R u60 Z3070 60) 64),(R (R Z7427 u80 80) u88 88),(R u64 (R u60 Z3070 60) 64),(R u64 (R u60 Z3070 60) 64)⟩⟩,⟨⟨Z671,(R Z4538 u120 120),Z671,Z671⟩,⟨Z1409,(R Z5582 u120 120),Z1409,Z1409⟩,⟨(R u45 Z2336 45),Z6428,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3376,Z7825,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3637,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z980,(R Z5037 u112 112),Z980,Z980⟩,⟨(R u93 Z1532 93),(R (R Z5853 u112 112) u120 120),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2615 113),Z6664,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u104 (R u72 Z383 72) 104),Z3878,(R u104 (R u72 Z383 72) 104),(R u104 (R u72 Z383 72) 104)⟩,⟨Z1128,(R Z5230 u112 112),Z1128,Z1128⟩,⟨(R u100 Z1852 100),Z6076,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u60 Z2947 60),(R Z7197 u80 80),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z556,Z4266,Z556,Z556⟩,⟨Z1322,Z5443,Z1322,Z1322⟩,⟨Z2238,Z6274,Z2238,Z2238⟩,⟨(R Z3206 u128 128),(R Z7474 u80 80),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z724,(R Z4706 u112 112),Z724,Z724⟩,⟨(R u60 Z1426 60),(R (R Z5643 u112 112) u120 120),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2398 45),(R Z6472 u88 88),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3455⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3503,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z793,Z4923,Z793,Z793⟩,⟨(R Z1462 u124 124),(R (R Z5720 u102 102) u112 112),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u113 Z2514 113),Z6524,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u72 Z178 72),Z3707,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1004,Z5081,Z1004,Z1004⟩,⟨(R u93 Z1591 93),Z5956,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2749,(R (R Z6781 u80 80) u88 88),Z2749,Z2749⟩⟩,⟨⟨Z478,Z4070,Z478,Z478⟩,⟨Z1169,Z5302,Z1169,Z1169⟩,⟨Z1994,Z6136,Z1994,Z1994⟩,⟨Z3025,(R Z7300 u80 80),Z3025,Z3025⟩⟩,⟨⟨Z580,Z4362,Z580,Z580⟩,⟨Z1358,(R Z5495 u120 120),Z1358,Z1358⟩,⟨(R u45 Z2297 45),(R Z6334 u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u64 (R u60 Z3275 60) 64),(R Z7574 u88 88),(R u64 (R u60 Z3275 60) 64),(R u64 (R u60 Z3275 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3546,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z907,(R Z4957 u102 102),Z907,Z907⟩,⟨(R u93 Z1487 93),Z5752,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2532 49),Z6564,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3760,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1031,(R Z5144 u120 120),Z1031,Z1031⟩,⟨Z1659,Z5996,Z1659,Z1659⟩,⟨Z2797,Z6829,Z2797,Z2797⟩⟩,⟨⟨Z505,Z4136,Z505,Z505⟩,⟨Z1202,Z5345,Z1202,Z1202⟩,⟨Z2151,Z6194,Z2151,Z2151⟩,⟨(R u64 (R u60 Z3057 60) 64),(R Z7400 u80 80),(R u64 (R u60 Z3057 60) 64),(R u64 (R u60 Z3057 60) 64)⟩⟩,⟨⟨(R Z612 u80 80),(R Z4450 u112 112),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1391,Z5541,Z1391,Z1391⟩,⟨(R u109 Z2323 109),Z6394,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3337,(R Z7676 u88 88),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z87,Z3591,Z87,Z87⟩,⟨Z936,(R Z5007 u112 112),Z936,Z936⟩,⟨(R u29 Z1503 29),(R (R Z5824 u103 103) u120 120),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2587 49),Z6636,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z315,Z3827,Z315,Z315⟩,⟨Z1101,(R Z5188 u120 120),Z1101,Z1101⟩,⟨Z1765,Z6038,Z1765,Z1765⟩,⟨Z2853,Z7100,Z2853,Z2853⟩⟩,⟨⟨Z534,Z4212,Z534,Z534⟩,⟨(R u29 Z1255 29),Z5417,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2191,Z6242,Z2191,Z2191⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7431 u80 80) u88 88),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z686,(R Z4618 u102 102),Z686,Z686⟩,⟨Z1413,(R Z5594 u120 120),Z1413,Z1413⟩,⟨(R u109 Z2361 109),Z6440,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3408⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3644,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z986,Z5045,Z986,Z986⟩,⟨(R u93 Z1536 93),(R Z5859 u120 120),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨Z2628,Z6676,Z2628,Z2628⟩⟩,⟨⟨Z406,Z3882,Z406,Z406⟩,⟨(R Z1142 u88 88),Z5247,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u100 Z1858 100),Z6086,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2965,Z7209,Z2965,Z2965⟩⟩,⟨⟨Z561,(R Z4300 u120 120),Z561,Z561⟩,⟨Z1329,Z5453,Z1329,Z1329⟩,⟨Z2242,(R Z6293 u80 80),Z2242,Z2242⟩,⟨Z3211,(R Z7481 u80 80),Z3211,Z3211⟩⟩,⟨⟨Z747,(R Z4718 u120 120),Z747,Z747⟩,⟨Z1430,(R Z5649 u120 120),Z1430,Z1430⟩,⟨(R u64 Z2447 64),(R Z6480 u88 88),(R u64 Z2447 64),(R u64 Z2447 64)⟩,Z3462⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3512,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z802 u8 8),(R Z4929 u103 103),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u29 Z1469 29),(R (R Z5728 u103 103) u120 120),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u113 Z2518 113),Z6536,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u72 Z184 72),Z3716,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z1008,Z5096,Z1008,Z1008⟩,⟨(R u93 Z1595 93),Z5966,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2759,(R Z6791 u80 80),Z2759,Z2759⟩⟩,⟨⟨Z486,(R Z4104 u112 112),Z486,Z486⟩,⟨Z1173,(R Z5308 u120 120),Z1173,Z1173⟩,⟨(R Z2001 u40 40),Z6150,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z3043,Z7318,Z3043,Z3043⟩⟩,⟨⟨Z585,Z4374,Z585,Z585⟩,⟨Z1368,(R Z5504 u120 120),Z1368,Z1368⟩,⟨(R u45 Z2304 45),(R Z6343 u80 80),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u64 Z3279 64),Z7582,(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3563,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z922,Z4968,Z922,Z922⟩,⟨(R u93 Z1491 93),(R (R Z5797 u102 102) u112 112),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2552 113),Z6580,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z267,Z3794,Z267,Z267⟩,⟨(R Z1041 u88 88),(R Z5163 u102 102),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6008,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2828,Z6872,Z2828,Z2828⟩⟩,⟨⟨Z509,(R Z4172 u112 112),Z509,Z509⟩,⟨Z1208,(R Z5368 u112 112),Z1208,Z1208⟩,⟨Z2159,Z6206,Z2159,Z2159⟩,⟨(R u60 Z3061 60),(R Z7409 u80 80),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z618,Z4466,Z618,Z618⟩,⟨Z1400,(R (R Z5561 u103 103) u112 112),Z1400,Z1400⟩,⟨(R u109 Z2328 109),Z6408,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3353,Z7695,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3596,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z960,(R (R Z5024 u102 102) u112 112),Z960,Z960⟩,⟨(R u29 Z1508 29),(R (R Z5834 u103 103) u120 120),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2591 49),Z6644,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z323 u8 8),Z3856,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1114,Z5202,Z1114,Z1114⟩,⟨Z1791,Z6052,Z1791,Z1791⟩,⟨Z2893,Z7175,Z2893,Z2893⟩⟩,⟨⟨Z542,Z4246,Z542,Z542⟩,⟨(R u93 Z1292 93),Z5424,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2204,Z6252,Z2204,Z2204⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7438 u80 80),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z695,Z4666,Z695,Z695⟩,⟨(R u60 Z1417 60),Z5606,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2384 45),(R Z6452 u88 88),(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3671,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z992,(R Z5052 u120 120),Z992,Z992⟩,⟨(R u29 Z1556 29),(R Z5868 u112 112),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u100 Z2670 100),Z6682,(R u100 Z2670 100),(R u100 Z2670 100)⟩⟩,⟨⟨(R u65 Z440 65),Z3886,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1146,(R Z5263 u112 112),Z1146,Z1146⟩,⟨(R u104 (R u100 Z1863 100) 104),Z6094,(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨Z2990,Z7224,Z2990,Z2990⟩⟩,⟨⟨Z565,Z4316,Z565,Z565⟩,⟨Z1342,(R (R Z5473 u102 102) u103 103),Z1342,Z1342⟩,⟨(R u60 Z2248 60),(R (R Z6302 u80 80) u88 88),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R Z3259 u128 128),Z7494,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R Z772 u80 80),Z4905,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1434,(R Z5659 u120 120),Z1434,Z1434⟩,⟨(R u49 Z2493 49),(R Z6486 u88 88),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3489,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z780,Z4915,Z780,Z780⟩,⟨Z1445,Z5692,Z1445,Z1445⟩,⟨(R u113 Z2507 113),Z6500,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R (R Z163 u8 8) u36 36),Z3679,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z997,(R Z5064 u102 102),Z997,Z997⟩,⟨(R u29 Z1568 29),Z5915,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2713 113),Z6696,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z459,Z4057,Z459,Z459⟩,⟨Z1153,(R (R Z5281 u102 102) u120 120),Z1153,Z1153⟩,⟨(R (R Z1920 u102 102) u103 103),Z6118,(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨(R Z2996 u124 124),Z7241,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z570,(R Z4334 u102 102),Z570,Z570⟩,⟨Z1349,(R Z5479 u102 102),Z1349,Z1349⟩,⟨(R u60 Z2258 60),(R Z6310 u80 80),(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R u64 Z3266 64),(R Z7507 u88 88),(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3534,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4937,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1476 29),(R Z5738 u112 112),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u49 Z2524 49),Z6550,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3737,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1018,(R Z5111 u120 120),Z1018,Z1018⟩,⟨Z1627,(R Z5982 u88 88),Z1627,Z1627⟩,⟨(R (R Z2783 u102 102) u120 120),Z6808,(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨Z497,Z4120,Z497,Z497⟩,⟨Z1193,Z5321,Z1193,Z1193⟩,⟨(R u109 Z2121 109),Z6172,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z3049 u124 124),Z7346,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z595,(R Z4404 u112 112),Z595,Z595⟩,⟨Z1381,Z5526,Z1381,Z1381⟩,⟨(R u109 Z2313 109),Z6366,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3317,Z7625,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3572,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z927,(R Z4987 u120 120),Z927,Z927⟩,⟨(R u93 Z1496 93),(R (R Z5809 u102 102) u112 112),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2557 113),Z6590,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u72 Z276 72),Z3811,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u93 Z1076 93),(R Z5173 u112 112),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1734 u36 36),Z6018,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R (R Z2838 u103 103) u120 120),(R Z6944 u80 80),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z518,Z4190,Z518,Z518⟩,⟨Z1219,Z5397,Z1219,Z1219⟩,⟨Z2183,Z6216,Z2183,Z2183⟩,⟨(R u60 Z3067 60),(R Z7420 u80 80),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4512,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1406,(R (R Z5577 u112 112) u120 120),Z1406,Z1406⟩,⟨(R u45 Z2333 45),Z6422,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3372,Z7725,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3632,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z970,(R (R Z5032 u103 103) u120 120),Z970,Z970⟩,⟨(R u93 Z1529 93),(R Z5848 u120 120),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2612 113),Z6658,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u72 Z334 72),Z3875,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1120,(R Z5218 u120 120),Z1120,Z1120⟩,⟨(R u104 (R u100 Z1849 100) 104),Z6066,(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨(R u113 Z2934 113),(R Z7189 u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z547,Z4260,Z547,Z547⟩,⟨Z1315,(R Z5438 u112 112),Z1315,Z1315⟩,⟨Z2231,Z6268,Z2231,Z2231⟩,⟨(R u64 Z3169 64),(R Z7459 u80 80),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z4696 u112 112) u120 120),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u60 Z1422 60),(R Z5624 u102 102),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u45 Z2395 45),(R Z6466 u88 88),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3451⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3498,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z787,Z4920,Z787,Z787⟩,⟨Z1453,(R Z5701 u112 112),Z1453,Z1453⟩,⟨(R u113 Z2511 113),Z6514,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R (R Z167 u8 8) u36 36),Z3684,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1001,Z5072,Z1001,Z1001⟩,⟨(R u93 Z1582 93),Z5942,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2731,Z6761,Z2731,Z2731⟩⟩,⟨⟨Z471,Z4062,Z471,Z471⟩,⟨Z1160,(R Z5294 u120 120),Z1160,Z1160⟩,⟨Z1949,Z6130,Z1949,Z1949⟩,⟨(R u60 Z3006 60),(R (R Z7295 u80 80) u88 88),(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨Z576,(R Z4352 u112 112),Z576,Z576⟩,⟨Z1355,(R Z5489 u112 112),Z1355,Z1355⟩,⟨(R u100 Z2277 100),(R Z6326 u80 80),(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨(R u64 (R u60 Z3271 60) 64),(R Z7567 u88 88),(R u64 (R u60 Z3271 60) 64),(R u64 (R u60 Z3271 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3542,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z901,(R Z4944 u103 103),Z901,Z901⟩,⟨(R u93 Z1484 93),(R Z5746 u112 112),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2529 49),Z6558,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3756,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1025,(R Z5134 u120 120),Z1025,Z1025⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),Z5990,(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨Z2787,(R Z6819 u88 88),Z2787,Z2787⟩⟩,⟨⟨Z502,Z4128,Z502,Z502⟩,⟨(R Z1198 u88 88),Z5333,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2144,(R Z6186 u88 88),Z2144,Z2144⟩,⟨(R u60 Z3054 60),Z7390,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z605,Z4420,Z605,Z605⟩,⟨Z1385,(R Z5533 u102 102),Z1385,Z1385⟩,⟨(R u109 Z2318 109),Z6382,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3328,(R Z7641 u88 88),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3578,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z932,(R Z4998 u120 120),Z932,Z932⟩,⟨Z1500,(R Z5816 u102 102),Z1500,Z1500⟩,⟨(R u49 Z2577 49),Z6630,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z290,Z3821,Z290,Z290⟩,⟨Z1091,(R (R Z5183 u112 112) u120 120),Z1091,Z1091⟩,⟨(R u100 Z1753 100),Z6030,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u64 Z2845 64),Z7029,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨Z528,Z4198,Z528,Z528⟩,⟨(R Z1226 u8 8),(R Z5411 u112 112),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z2187,Z6228,Z2187,Z2187⟩,⟨(R u64 (R u60 Z3071 60) 64),(R (R Z7428 u80 80) u88 88),(R u64 (R u60 Z3071 60) 64),(R u64 (R u60 Z3071 60) 64)⟩⟩,⟨⟨Z682,(R Z4540 u120 120),Z682,Z682⟩,⟨Z1410,(R Z5583 u120 120),Z1410,Z1410⟩,⟨(R u45 Z2337 45),Z6430,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3378,Z7835,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3639,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z983,Z5041,Z983,Z983⟩,⟨(R u93 Z1533 93),(R Z5855 u112 112),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2616 113),Z6666,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u104 (R u72 Z386 72) 104),Z3879,(R u104 (R u72 Z386 72) 104),(R u104 (R u72 Z386 72) 104)⟩,⟨Z1131,(R Z5231 u120 120),Z1131,Z1131⟩,⟨(R u104 (R u100 Z1855 100) 104),Z6078,(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨(R u60 Z2958 60),(R Z7200 u80 80),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z557,(R Z4278 u102 102),Z557,Z557⟩,⟨Z1323,(R Z5445 u102 102),Z1323,Z1323⟩,⟨Z2239,Z6278,Z2239,Z2239⟩,⟨(R Z3207 u128 128),(R Z7475 u80 80),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z729,(R Z4708 u112 112),Z729,Z729⟩,⟨Z1427,(R Z5645 u112 112),Z1427,Z1427⟩,⟨(R u109 Z2420 109),(R Z6474 u88 88),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3456⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3505,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z796,Z4924,Z796,Z796⟩,⟨(R Z1463 u124 124),(R (R Z5721 u102 102) u120 120),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u113 Z2515 113),Z6527,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u72 Z179 72),Z3708,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1005,(R Z5083 u112 112),Z1005,Z1005⟩,⟨(R u93 Z1592 93),Z5958,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2750,(R Z6782 u80 80),Z2750,Z2750⟩⟩,⟨⟨Z479,Z4074,Z479,Z479⟩,⟨Z1170,(R (R Z5303 u112 112) u120 120),Z1170,Z1170⟩,⟨Z1995,Z6142,Z1995,Z1995⟩,⟨Z3037,(R Z7301 u80 80),Z3037,Z3037⟩⟩,⟨⟨Z582,Z4364,Z582,Z582⟩,⟨Z1359,(R (R Z5499 u112 112) u120 120),Z1359,Z1359⟩,⟨(R u45 Z2298 45),(R Z6338 u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u64 (R u60 Z3276 60) 64),(R Z7575 u88 88),(R u64 (R u60 Z3276 60) 64),(R u64 (R u60 Z3276 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3547,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z908,Z4960,Z908,Z908⟩,⟨(R u93 Z1488 93),(R (R (R Z5791 u102 102) u103 103) u112 112),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2549 113),Z6574,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z247,Z3763,Z247,Z247⟩,⟨(R Z1036 u88 88),Z5146,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6002,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2803,Z6837,Z2803,Z2803⟩⟩,⟨⟨Z506,Z4138,Z506,Z506⟩,⟨Z1203,(R Z5348 u120 120),Z1203,Z1203⟩,⟨Z2154,Z6196,Z2154,Z2154⟩,⟨(R u64 (R u60 Z3058 60) 64),(R Z7405 u80 80),(R u64 (R u60 Z3058 60) 64),(R u64 (R u60 Z3058 60) 64)⟩⟩,⟨⟨(R Z613 u80 80),(R Z4452 u112 112),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1394,(R (R Z5554 u102 102) u112 112),Z1394,Z1394⟩,⟨(R u109 Z2324 109),(R Z6402 u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3339,(R Z7680 u88 88),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z88,Z3593,Z88,Z88⟩,⟨Z941,(R Z5008 u120 120),Z941,Z941⟩,⟨(R u29 Z1505 29),(R (R (R Z5828 u103 103) u112 112) u120 120),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2588 49),Z6638,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z316,Z3829,Z316,Z316⟩,⟨Z1107,(R Z5189 u120 120),Z1107,Z1107⟩,⟨(R Z1787 u36 36),Z6040,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u64 Z2855 64),Z7104,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨Z536,(R Z4218 u102 102),Z536,Z536⟩,⟨(R u93 Z1281 93),Z5419,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2197,Z6244,Z2197,Z2197⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7432 u80 80) u88 88),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z692,(R (R Z4632 u103 103) u112 112),Z692,Z692⟩,⟨Z1414,Z5601,Z1414,Z1414⟩,⟨(R u109 Z2362 109),Z6442,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3410⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3645,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z988,(R (R Z5047 u112 112) u120 120),Z988,Z988⟩,⟨Z1553,Z5862,Z1553,Z1553⟩,⟨(R u60 Z2646 60),Z6678,(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨(R u1 Z408 1),Z3883,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1143 u88 88),(R Z5253 u112 112),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u100 Z1860 100),Z6088,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2978,Z7212,Z2978,Z2978⟩⟩,⟨⟨Z562,Z4306,Z562,Z562⟩,⟨Z1330,(R Z5455 u102 102),Z1330,Z1330⟩,⟨Z2243,(R Z6294 u80 80),Z2243,Z2243⟩,⟨(R u64 Z3216 64),(R Z7484 u80 80),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨Z748,(R Z4720 u120 120),Z748,Z748⟩,⟨(R u60 Z1431 60),Z5652,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u64 Z2454 64),(R Z6482 u88 88),(R u64 Z2454 64),(R u64 Z2454 64)⟩,Z3463⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3527,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4932 u112 112),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1470 29),(R Z5731 u103 103),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u113 Z2519 113),Z6542,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u100 (R u72 Z185 72) 100),Z3719,(R u100 (R u72 Z185 72) 100),(R u100 (R u72 Z185 72) 100)⟩,⟨Z1009,(R Z5097 u112 112),Z1009,Z1009⟩,⟨Z1606,(R Z5970 u80 80),Z1606,Z1606⟩,⟨Z2769,(R Z6794 u88 88),Z2769,Z2769⟩⟩,⟨⟨Z489,(R Z4106 u120 120),Z489,Z489⟩,⟨Z1174,(R Z5309 u120 120),Z1174,Z1174⟩,⟨Z2083,Z6154,Z2083,Z2083⟩,⟨Z3044,(R Z7320 u88 88),Z3044,Z3044⟩⟩,⟨⟨Z588,(R Z4388 u102 102),Z588,Z588⟩,⟨Z1369,(R Z5505 u120 120),Z1369,Z1369⟩,⟨(R u45 Z2305 45),Z6350,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u64 (R u60 Z3281 60) 64),Z7584,(R u64 (R u60 Z3281 60) 64),(R u64 (R u60 Z3281 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3564,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z923,(R Z4974 u112 112),Z923,Z923⟩,⟨(R u93 Z1492 93),(R Z5800 u102 102),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2553 113),Z6582,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z268 u8 8),Z3795,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1042,(R Z5164 u102 102),Z1042,Z1042⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6010,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2831,Z6875,Z2831,Z2831⟩⟩,⟨⟨Z510,(R Z4174 u120 120),Z510,Z510⟩,⟨Z1210,Z5371,Z1210,Z1210⟩,⟨Z2176,Z6208,Z2176,Z2176⟩,⟨(R u60 Z3062 60),(R (R Z7411 u80 80) u88 88),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4492,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1401,(R (R Z5562 u103 103) u120 120),Z1401,Z1401⟩,⟨Z2329,Z6410,Z2329,Z2329⟩,⟨Z3355,Z7703,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3613,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z962,(R (R Z5025 u102 102) u120 120),Z962,Z962⟩,⟨(R u29 Z1509 29),(R Z5838 u112 112),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2602 113),Z6646,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u72 Z328 72),Z3861,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1116,(R Z5203 u112 112),Z1116,Z1116⟩,⟨(R Z1817 u103 103),(R Z6054 u88 88),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2895 49),(R Z7176 u88 88),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z543,Z4250,Z543,Z543⟩,⟨(R u93 Z1293 93),(R Z5426 u112 112),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2209,Z6254,Z2209,Z2209⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7441 u80 80),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z696,Z4668,Z696,Z696⟩,⟨Z1418,Z5607,Z1418,Z1418⟩,⟨(R u45 Z2385 45),(R Z6454 u88 88),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3672,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z993,(R Z5053 u120 120),Z993,Z993⟩,⟨(R u29 Z1564 29),(R Z5871 u120 120),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2676 u120 120) u124 124),Z6683,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z441 65),(R Z3954 u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1147 u88 88),(R Z5264 u120 120),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u100 Z1864 100),Z6096,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2991,Z7225,Z2991,Z2991⟩⟩,⟨⟨Z566,Z4318,Z566,Z566⟩,⟨Z1343,(R Z5474 u102 102),Z1343,Z1343⟩,⟨Z2249,(R (R Z6304 u80 80) u88 88),Z2249,Z2249⟩,⟨(R Z3260 u128 128),Z7498,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R Z773 u80 80),Z4906,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1440,(R (R Z5675 u102 102) u112 112),Z1440,Z1440⟩,⟨(R u49 Z2498 49),(R Z6488 u88 88),(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3491,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z781,(R Z4916 u112 112),Z781,Z781⟩,⟨Z1447,(R Z5693 u112 112),Z1447,Z1447⟩,⟨(R u113 Z2508 113),Z6508,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R (R Z164 u8 8) u36 36),Z3680,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z998,(R Z5068 u112 112),Z998,Z998⟩,⟨(R u29 Z1569 29),Z5927,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2714 113),Z6704,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z460,Z4058,Z460,Z460⟩,⟨Z1154,(R Z5283 u102 102),Z1154,Z1154⟩,⟨Z1931,Z6120,Z1931,Z1931⟩,⟨(R Z2998 u124 124),Z7243,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z572,(R Z4336 u102 102),Z572,Z572⟩,⟨Z1350,(R Z5480 u102 102),Z1350,Z1350⟩,⟨(R u60 Z2261 60),(R Z6314 u80 80),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R u64 Z3267 64),(R Z7509 u88 88),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3536,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4938,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1477 29),(R Z5739 u120 120),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2525 49),Z6552,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3738,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1019,(R Z5122 u112 112),Z1019,Z1019⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5984 u88 88),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R (R Z2784 u102 102) u120 120),Z6811,(R (R Z2784 u102 102) u120 120),(R (R Z2784 u102 102) u120 120)⟩⟩,⟨⟨Z498,Z4122,Z498,Z498⟩,⟨(R Z1195 u88 88),(R Z5322 u112 112),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 Z2122 109),Z6178,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z3050 u124 124),Z7351,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z599,(R Z4408 u120 120),Z599,Z599⟩,⟨Z1382,(R Z5527 u112 112),Z1382,Z1382⟩,⟨(R u109 Z2314 109),Z6368,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3318,(R Z7633 u88 88),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3574,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z928,Z4989,Z928,Z928⟩,⟨(R u93 Z1497 93),(R (R Z5810 u102 102) u112 112),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2558 113),Z6592,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u72 Z284 72),Z3813,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R u93 Z1077 93),(R Z5174 u120 120),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1735 u36 36),Z6020,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R Z2839 u103 103),Z6956,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z519,Z4192,Z519,Z519⟩,⟨(R Z1222 u8 8),(R Z5399 u120 120),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2184,Z6218,Z2184,Z2184⟩,⟨(R u60 Z3068 60),(R Z7421 u80 80),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4534 u112 112),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1407,(R Z5579 u112 112),Z1407,Z1407⟩,⟨(R u45 Z2334 45),Z6424,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3373,Z7761,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3633,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z971,(R Z5035 u103 103),Z971,Z971⟩,⟨(R u93 Z1530 93),(R Z5849 u120 120),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2613 113),Z6660,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z352 u103 103),Z3876,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1121,Z5224,Z1121,Z1121⟩,⟨(R u104 (R u100 Z1850 100) 104),Z6068,(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨Z2942,(R (R Z7190 u80 80) u88 88),Z2942,Z2942⟩⟩,⟨⟨Z548,Z4261,Z548,Z548⟩,⟨Z1316,(R Z5439 u120 120),Z1316,Z1316⟩,⟨Z2236,Z6270,Z2236,Z2236⟩,⟨Z3183,(R Z7470 u80 80),Z3183,Z3183⟩⟩,⟨⟨(R Z721 u80 80),(R Z4702 u112 112),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u60 Z1423 60),(R (R Z5627 u103 103) u112 112),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u45 Z2396 45),(R Z6468 u88 88),(R u45 Z2396 45),(R u45 Z2396 45)⟩,Z3452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3500,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z789,Z4921,Z789,Z789⟩,⟨Z1456,(R Z5703 u120 120),Z1456,Z1456⟩,⟨(R u113 Z2512 113),Z6518,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u72 Z172 72),Z3686,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1002,Z5073,Z1002,Z1002⟩,⟨(R u93 Z1583 93),Z5947,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2734,Z6777,Z2734,Z2734⟩⟩,⟨⟨Z472,Z4065,Z472,Z472⟩,⟨Z1165,(R Z5298 u112 112),Z1165,Z1165⟩,⟨Z1989,Z6132,Z1989,Z1989⟩,⟨(R u60 Z3009 60),(R Z7296 u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z578,(R Z4354 u120 120),Z578,Z578⟩,⟨Z1356,(R Z5490 u120 120),Z1356,Z1356⟩,⟨(R u100 Z2283 100),(R Z6328 u80 80),(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨(R u64 Z3272 64),(R Z7568 u88 88),(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3543,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z904,(R Z4947 u112 112),Z904,Z904⟩,⟨(R u93 Z1485 93),(R Z5748 u120 120),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2530 49),Z6560,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3758,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1029,Z5136,Z1029,Z1029⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),Z5992,(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨Z2795,(R Z6823 u88 88),Z2795,Z2795⟩⟩,⟨⟨Z503,Z4130,Z503,Z503⟩,⟨(R Z1199 u88 88),(R Z5335 u112 112),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2145,Z6190,Z2145,Z2145⟩,⟨(R u60 Z3055 60),(R Z7398 u80 80),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z607,Z4422,Z607,Z607⟩,⟨Z1388,(R Z5537 u112 112),Z1388,Z1388⟩,⟨(R u109 Z2320 109),Z6386,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3333,(R Z7667 u88 88),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3585,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z933,Z5001,Z933,Z933⟩,⟨(R u29 Z1501 29),(R (R Z5818 u103 103) u112 112),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2578 49),Z6632,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z298 u102 102),Z3823,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1095,(R Z5185 u112 112),Z1095,Z1095⟩,⟨(R u100 Z1754 100),Z6034,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2847,(R (R Z7070 u80 80) u88 88),Z2847,Z2847⟩⟩,⟨⟨Z531,Z4202,Z531,Z531⟩,⟨(R Z1227 u8 8),(R Z5413 u120 120),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2188,(R Z6234 u80 80),Z2188,Z2188⟩,⟨(R u60 Z3072 60),(R (R Z7429 u80 80) u88 88),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z684,Z4546,Z684,Z684⟩,⟨Z1411,Z5587,Z1411,Z1411⟩,⟨(R u45 Z2338 45),Z6434,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3382,Z7844,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3641,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z984,(R Z5042 u112 112),Z984,Z984⟩,⟨(R u93 Z1534 93),(R Z5856 u112 112),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2617 113),Z6668,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u104 (R u72 Z392 72) 104),Z3880,(R u104 (R u72 Z392 72) 104),(R u104 (R u72 Z392 72) 104)⟩,⟨Z1138,(R Z5242 u112 112),Z1138,Z1138⟩,⟨(R u104 (R u100 Z1856 100) 104),Z6080,(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨(R u60 Z2959 60),Z7202,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z559,(R Z4294 u112 112),Z559,Z559⟩,⟨Z1327,(R Z5449 u112 112),Z1327,Z1327⟩,⟨Z2240,Z6284,Z2240,Z2240⟩,⟨(R Z3208 u128 128),(R Z7477 u80 80),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z745,(R Z4714 u120 120),Z745,Z745⟩,⟨(R u60 Z1428 60),(R Z5646 u112 112),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u109 Z2421 109),(R Z6476 u88 88),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3458⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3506,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z798 u8 8),Z4926,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R Z1464 u124 124),(R Z5724 u102 102),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u113 Z2516 113),Z6528,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u100 (R u72 Z180 72) 100),Z3710,(R u100 (R u72 Z180 72) 100),(R u100 (R u72 Z180 72) 100)⟩,⟨Z1006,(R Z5084 u120 120),Z1006,Z1006⟩,⟨(R u93 Z1593 93),Z5962,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2754,(R Z6787 u80 80),Z2754,Z2754⟩⟩,⟨⟨Z481,Z4080,Z481,Z481⟩,⟨Z1171,(R Z5305 u112 112),Z1171,Z1171⟩,⟨Z1996,Z6146,Z1996,Z1996⟩,⟨Z3038,(R Z7304 u80 80),Z3038,Z3038⟩⟩,⟨⟨Z583,Z4366,Z583,Z583⟩,⟨Z1360,(R Z5501 u112 112),Z1360,Z1360⟩,⟨(R u45 Z2299 45),(R Z6341 u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u64 (R u60 Z3277 60) 64),(R Z7576 u88 88),(R u64 (R u60 Z3277 60) 64),(R u64 (R u60 Z3277 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3550,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z920,(R Z4961 u112 112),Z920,Z920⟩,⟨(R u93 Z1489 93),(R (R (R Z5792 u102 102) u103 103) u120 120),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2550 113),Z6576,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z256,Z3765,Z256,Z256⟩,⟨(R Z1038 u88 88),(R (R Z5160 u102 102) u112 112),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6004,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2807,Z6843,Z2807,Z2807⟩⟩,⟨⟨Z507,Z4148,Z507,Z507⟩,⟨Z1205,(R Z5358 u112 112),Z1205,Z1205⟩,⟨Z2156,Z6198,Z2156,Z2156⟩,⟨(R u64 (R u60 Z3059 60) 64),(R Z7406 u80 80),(R u64 (R u60 Z3059 60) 64),(R u64 (R u60 Z3059 60) 64)⟩⟩,⟨⟨(R Z616 u80 80),(R Z4454 u120 120),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1395,(R (R Z5555 u102 102) u120 120),Z1395,Z1395⟩,⟨(R u109 Z2325 109),(R Z6404 u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3351,(R Z7683 u88 88),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3594,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z957,Z5011,Z957,Z957⟩,⟨(R u29 Z1506 29),(R (R Z5830 u103 103) u112 112),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2589 49),Z6640,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z320,Z3830,Z320,Z320⟩,⟨Z1108,Z5193,Z1108,Z1108⟩,⟨(R Z1788 u36 36),Z6046,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u64 Z2858 64),Z7105,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨Z539,Z4228,Z539,Z539⟩,⟨(R u93 Z1286 93),(R Z5422 u102 102),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2198,(R Z6246 u88 88),Z2198,Z2198⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z7434 u80 80),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z693,(R Z4654 u112 112),Z693,Z693⟩,⟨Z1415,(R Z5603 u112 112),Z1415,Z1415⟩,⟨(R u109 Z2365 109),Z6444,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3649,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z989,(R Z5049 u112 112),Z989,Z989⟩,⟨(R u29 Z1554 29),(R (R Z5864 u112 112) u120 120),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R Z2651 u36 36),Z6680,(R Z2651 u36 36),(R Z2651 u36 36)⟩⟩,⟨⟨Z429,Z3884,Z429,Z429⟩,⟨(R Z1144 u88 88),(R Z5254 u120 120),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u104 (R u100 Z1861 100) 104),Z6090,(R u104 (R u100 Z1861 100) 104),(R u104 (R u100 Z1861 100) 104)⟩,⟨Z2979,Z7216,Z2979,Z2979⟩⟩,⟨⟨Z563,Z4310,Z563,Z563⟩,⟨Z1333,(R Z5459 u112 112),Z1333,Z1333⟩,⟨(R u60 Z2245 60),(R Z6296 u80 80),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3237,(R Z7486 u80 80),Z3237,Z3237⟩⟩,⟨⟨Z750,Z4730,Z750,Z750⟩,⟨(R u60 Z1432 60),(R Z5655 u103 103),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R Z2457 u40 40),(R Z6484 u88 88),(R Z2457 u40 40),(R Z2457 u40 40)⟩,Z3464⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3528,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4933 u120 120),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1472 29),(R Z5733 u112 112),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u113 Z2521 113),Z6544,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u100 (R u72 Z186 72) 100),Z3722,(R u100 (R u72 Z186 72) 100),(R u100 (R u72 Z186 72) 100)⟩,⟨Z1010,(R Z5098 u120 120),Z1010,Z1010⟩,⟨Z1623,Z5974,Z1623,Z1623⟩,⟨Z2778,Z6799,Z2778,Z2778⟩⟩,⟨⟨Z491,Z4114,Z491,Z491⟩,⟨Z1187,Z5313,Z1187,Z1187⟩,⟨(R u45 Z2084 45),Z6155,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z3046 u124 124),Z7330,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z590,(R Z4392 u103 103),Z590,Z590⟩,⟨Z1370,(R Z5516 u112 112),Z1370,Z1370⟩,⟨(R u45 Z2306 45),(R Z6354 u88 88),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u64 (R u60 Z3282 60) 64),Z7585,(R u64 (R u60 Z3282 60) 64),(R u64 (R u60 Z3282 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3566,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z924,(R Z4975 u120 120),Z924,Z924⟩,⟨(R u93 Z1493 93),(R Z5801 u102 102),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2554 113),Z6584,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z269 u8 8),Z3799,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u29 Z1044 29),(R (R Z5167 u103 103) u112 112),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6012,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2834 u103 103) u120 120),Z6876,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z511,(R Z4176 u120 120),Z511,Z511⟩,⟨Z1212,Z5372,Z1212,Z1212⟩,⟨Z2177,Z6210,Z2177,Z2177⟩,⟨(R u64 (R u60 Z3063 60) 64),(R Z7416 u80 80),(R u64 (R u60 Z3063 60) 64),(R u64 (R u60 Z3063 60) 64)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4494 u112 112),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1402,(R Z5567 u112 112),Z1402,Z1402⟩,⟨(R u45 Z2330 45),Z6412,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3357,Z7715,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3614,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z967,(R Z5029 u103 103),Z967,Z967⟩,⟨(R u29 Z1510 29),Z5841,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2603 113),Z6648,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u72 Z329 72),Z3866,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1117,(R Z5204 u120 120),Z1117,Z1117⟩,⟨(R u104 (R u100 Z1845 100) 104),Z6058,(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R u113 Z2921 113),Z7181,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z544,Z4254,Z544,Z544⟩,⟨(R u93 Z1299 93),(R Z5427 u120 120),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2212,Z6256,Z2212,Z2212⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7442 u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z714,Z4670,Z714,Z714⟩,⟨Z1419,(R (R Z5620 u102 102) u112 112),Z1419,Z1419⟩,⟨(R u45 Z2386 45),(R Z6456 u88 88),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3432⟩⟩,⟨⟨⟨Z139,Z3674,Z139,Z139⟩,⟨Z994,Z5056,Z994,Z994⟩,⟨(R u29 Z1565 29),Z5875,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2681,Z6684,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z446 65),Z4052,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1148,Z5266,Z1148,Z1148⟩,⟨(R u100 Z1868 100),Z6102,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R Z2993 u124 124),(R Z7232 u88 88),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z567,Z4322,Z567,Z567⟩,⟨Z1344,(R Z5475 u102 102),Z1344,Z1344⟩,⟨(R u60 Z2252 60),(R Z6305 u80 80),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R Z3261 u128 128),Z7499,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R Z774 u80 80),Z4910,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1441,(R (R Z5676 u102 102) u120 120),Z1441,Z1441⟩,⟨(R u49 Z2503 49),Z6494,(R u49 Z2503 49),(R u49 Z2503 49)⟩,Z3471⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29746 ok29746)
