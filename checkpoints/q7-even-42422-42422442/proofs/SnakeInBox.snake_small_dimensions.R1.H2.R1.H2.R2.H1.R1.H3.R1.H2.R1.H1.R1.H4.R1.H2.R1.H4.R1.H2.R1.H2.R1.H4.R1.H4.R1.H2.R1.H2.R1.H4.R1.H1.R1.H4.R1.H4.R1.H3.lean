import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1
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
private def s39070 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1134996726765027356) (lf 140747554865160) (lf 57349)) (node (lf 61026049777679) (lf 711654510547943452) (lf 61026049777679) (lf 61026049777679)) (node (lf 9076798002144061472918) (lf 783720900679024684) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9372063017957968363734) (lf 9372081014206750490710) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 9961448981879698046982) (lf 1135014319756378152) (lf 747680004737122326) (lf 9961448981879698046982)) (node (lf 1107986125593821334) (lf 85767007830044) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 193520556802136) (lf 810743597954924590) (lf 193520556802136) (lf 193520556802136)) (node (lf 141304358969537) (lf 17181138956) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 1269899) (lf 963869282075697204) (lf 1108019656671526960) (lf 1269899)) (node (lf 12685058221) (lf 7896017198347805163550) (lf 12685058221) (lf 12685058221)) (node (lf 16577781927) (lf 98961147363380) (lf 16577781927) (lf 16577781927)) (node (lf 3326259) (lf 972867689868099620) (lf 3326259) (lf 3326259))) (node (node (lf 1384489) (lf 138546787188803) (lf 1384489) (lf 1384489)) (node (lf 57730333745161) (lf 7895990182247599030312) (lf 57730333745161) (lf 57730333745161)) (node (lf 1657386792527921200) (lf 1116998268757803072) (lf 1657386792527921200) (lf 1657386792527921200)) (node (lf 3457393) (lf 972886381565771846) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1335443) (lf 819741998096760862) (lf 1107993268392067080) (lf 1335443)) (node (lf 35737416605737) (lf 9371702679952213475356) (lf 35737416605737) (lf 35737416605737)) (node (lf 761883) (lf 7896026213243641315372) (lf 761883) (lf 761883)) (node (lf 136905775554777) (lf 16844439560) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 3557007381) (lf 963864884029186092) (lf 1153012775078117412) (lf 3557007381)) (node (lf 8120606761) (lf 9371909845535072895004) (lf 8120606761) (lf 8120606761)) (node (lf 1990887) (lf 864786792409727022) (lf 1990887) (lf 1990887)) (node (lf 3514795) (lf 134150821412878) (lf 3514795) (lf 3514795))) (node (node (lf 12886196380) (lf 864791194952532022) (lf 1153051260133146692) (lf 12886196380)) (node (lf 8523341855) (lf 864777994974527518) (lf 8523341855) (lf 8523341855)) (node (lf 128108541542568) (lf 9298122882434240004148) (lf 128108541542568) (lf 128108541542568)) (node (lf 3227973) (lf 891803996086911014) (lf 3227973) (lf 3227973))) (node (node (lf 57727112224777) (lf 138551552344140) (lf 57727112224777) (lf 57727112224777)) (node (lf 1958111) (lf 7084369471799921393704) (lf 1958111) (lf 1958111)) (node (lf 13724936103172250566708) (lf 1135012667535917120) (lf 13724936103172250566708) (lf 13724936103172250566708)) (node (lf 3375485) (lf 1130531064315183192) (lf 3375485) (lf 3375485)))) (node (node (node (lf 13221798021) (lf 107212987826206) (lf 140753863868424) (lf 13221798021)) (node (lf 3557187621) (lf 783712102170083356) (lf 3557187621) (lf 3557187621)) (node (lf 1728667) (lf 94564443029548) (lf 1728667) (lf 1728667)) (node (lf 2089211) (lf 138003205521416) (lf 2089211) (lf 2089211))) (node (node (lf 30238650327059) (lf 819750800632234030) (lf 1153051257985663012) (lf 30238650327059)) (node (lf 94905178124558540946620442) (lf 756691603917439006) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 7852564549) (lf 1144009971320061998) (lf 7852564549) (lf 7852564549)) (node (lf 3424537) (lf 1071941933398343700) (lf 3424537) (lf 3424537))) (node (node (lf 95119098552453) (lf 1135007172595253302) (lf 9076870070726705397868) (lf 95119098552453)) (node (lf 565315) (lf 1116979577060163614) (lf 565315) (lf 565315)) (node (lf 68726792429645) (lf 864791191529979958) (lf 68726792429645) (lf 68726792429645)) (node (lf 3408215) (lf 118757658394672) (lf 3408215) (lf 3408215))) (node (node (lf 11611234443) (lf 136347495694403) (lf 11611234443) (lf 11611234443)) (node (lf 14564237461) (lf 92364077596712) (lf 14564237461) (lf 14564237461)) (node (lf 16443547829) (lf 7516979272) (lf 16443547829) (lf 16443547829)) (node (lf 878288799225069596) (lf 1130537662458789992) (lf 878288799225069596) (lf 878288799225069596)))) (node (node (node (lf 108862792450183) (lf 819747502097350696) (lf 1108015258624950286) (lf 108862792450183)) (node (lf 1499191) (lf 7084369465202851627036) (lf 1499191) (lf 1499191)) (node (lf 8523620447) (lf 94565516967980) (lf 8523620447) (lf 8523620447)) (node (lf 2089087) (lf 90170355646476) (lf 2089087) (lf 2089087))) (node (node (lf 188437) (lf 1116988376039227438) (lf 1153051258119880742) (lf 188437)) (node (lf 9224227824150015983770) (lf 9371720695450234617886) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 7047274567) (lf 819754093060210740) (lf 7047274567) (lf 7047274567)) (node (lf 3326245) (lf 1130531059885998102) (lf 3326245) (lf 3326245))) (node (node (lf 88859811120685952352403462) (lf 107215269527616) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12027664485213765386246) (lf 9372062969021915398174) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 17114718443) (lf 9150548930943806783542) (lf 17114718443) (lf 17114718443)) (node (lf 3162467) (lf 972885277557686299) (lf 3162467) (lf 3162467))) (node (node (lf 90673421238057828838834188) (lf 1135043453861691459) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 103366625961301253300994070) (lf 9371909852132142661672) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 140204444672243) (lf 139646433230924) (lf 140204444672243) (lf 140204444672243)) (node (lf 107212853280796) (lf 140754334679156) (lf 107212853280796) (lf 107212853280796))))) (node (node (node (node (lf 548875) (lf 1144000075715338268) (lf 1044925280483049480) (lf 548875)) (node (lf 104465350082726) (lf 6346436651858344083484) (lf 104465350082726) (lf 104465350082726)) (node (lf 66526963769431) (lf 6715425585324827770924) (lf 66526963769431) (lf 66526963769431)) (node (lf 2039929) (lf 1135043453861691488) (lf 2039929) (lf 2039929))) (node (node (lf 1215997190170861574) (lf 783720897659125804) (lf 1062931982679670806) (lf 1215997190170861574)) (node (lf 3691421737) (lf 1134992876326420508) (lf 3691421737) (lf 3691421737)) (node (lf 843843) (lf 7084369475098456277038) (lf 843843) (lf 843843)) (node (lf 141304291852480) (lf 137999715434510) (lf 141304291852480) (lf 141304291852480))) (node (node (lf 10478164998020038606868) (lf 107214464090164) (lf 8560181070686570725444) (lf 10478164998020038606868)) (node (lf 16980091053) (lf 9297969747952281223198) (lf 16980091053) (lf 16980091053)) (node (lf 66528037642281) (lf 1116991671688036404) (lf 66528037642281) (lf 66528037642281)) (node (lf 3391803) (lf 1062939682415673380) (lf 3391803) (lf 3391803))) (node (node (lf 57727112241189) (lf 117653516156995) (lf 57727112241189) (lf 57727112241189)) (node (lf 1663051) (lf 9297942731852075089960) (lf 1663051) (lf 1663051)) (node (lf 16577896691) (lf 105559559340096) (lf 16577896691) (lf 16577896691)) (node (lf 3228021) (lf 1062958374113345606) (lf 3228021) (lf 3228021)))) (node (node (node (lf 872488965) (lf 86866250719262) (lf 1062958370958917640) (lf 872488965)) (node (lf 11215908654132681343016) (lf 7084324429206577840156) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 104576584825608356753915930) (lf 9297978762848117375020) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 141303956283625) (lf 137998775795720) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 99516339626117) (lf 107213927219244) (lf 1044925280483147812) (lf 99516339626117)) (node (lf 991297) (lf 1144000075715575836) (lf 991297) (lf 991297)) (node (lf 1925315) (lf 9371810776238875213870) (lf 1925315) (lf 1925315)) (node (lf 3211529) (lf 738675560972320788) (lf 3211529) (lf 3211529))) (node (node (lf 352291) (lf 100060658843683) (lf 1153040265150922822) (lf 352291)) (node (lf 17114341567) (lf 9150449838557864919070) (lf 17114341567) (lf 17114341567)) (node (lf 7449976939) (lf 1135006070466150452) (lf 7449976939) (lf 7449976939)) (node (lf 3211591) (lf 1130531060959739942) (lf 3211591) (lf 3211591))) (node (node (lf 7046766601) (lf 117660831187030) (lf 7046766601) (lf 7046766601)) (node (lf 1761491) (lf 819747498674798632) (lf 1761491) (lf 1761491)) (node (lf 16980549875) (lf 1144019866925006912) (lf 16980549875) (lf 16980549875)) (node (lf 3506557) (lf 1130534362850115672) (lf 3506557) (lf 3506557)))) (node (node (node (lf 1543577607) (lf 1134996726899245086) (lf 140751984590860) (lf 1543577607)) (node (lf 7852171301) (lf 9150368772665060474908) (lf 7852171301) (lf 7852171301)) (node (lf 1810525) (lf 1144008871808401452) (lf 1810525) (lf 1810525)) (node (lf 68727329366077) (lf 138004547862536) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 118208171532435) (lf 95662343831587) (lf 1062940778772693030) (lf 118208171532435)) (node (lf 1548443) (lf 9297915704756752678942) (lf 1548443) (lf 1548443)) (node (lf 16443580645) (lf 9298122879135705120814) (lf 16443580645) (lf 16443580645)) (node (lf 3490077) (lf 140754333892628) (lf 3490077) (lf 3490077))) (node (node (lf 99517413499013) (lf 1144014369366499382) (lf 99517413499013) (lf 99517413499013)) (node (lf 1614019) (lf 963857189192777758) (lf 1614019) (lf 1614019)) (node (lf 139104127590573) (lf 100062001168438) (lf 139104127590573) (lf 139104127590573)) (node (lf 3359067) (lf 129752774836272) (lf 3359067) (lf 3359067))) (node (node (lf 8633859947400709554314) (lf 139648916504672) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1098999269854691524) (lf 1116985074618269736) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 69827109511255) (lf 136347495825480) (lf 69827109511255) (lf 69827109511255)) (node (lf 783715955829489692) (lf 140754334580840) (lf 783715955829489692) (lf 783715955829489692)))) (node (node (node (lf 1006739467) (lf 107213658587176) (lf 1153003977911222292) (lf 1006739467)) (node (lf 7986405399) (lf 819740901605031964) (lf 7986405399) (lf 7986405399)) (node (lf 8523603999) (lf 1116987273641852972) (lf 8523603999) (lf 8523603999)) (node (lf 14093884496544365527102) (lf 107762541953036) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 729111) (lf 1135014320159031342) (lf 140750776483888) (lf 729111)) (node (lf 4362575901) (lf 783713201413275678) (lf 4362575901) (lf 4362575901)) (node (lf 7449927719) (lf 819754095744565300) (lf 7449927719) (lf 7449927719)) (node (lf 3260711) (lf 1130534358420930582) (lf 3260711) (lf 3260711))) (node (node (lf 100616656707719) (lf 1135014321366990912) (lf 100616656707719) (lf 100616656707719)) (node (lf 15503909063) (lf 6715389554328785485864) (lf 15503909063) (lf 15503909063)) (node (lf 140203773452463) (lf 1116992771199860790) (lf 140203773452463) (lf 140203773452463)) (node (lf 3342691) (lf 1130531062973005892) (lf 3342691) (lf 3342691))) (node (node (lf 103365704237220) (lf 1144052854756982908) (lf 103365704237220) (lf 103365704237220)) (node (lf 119311441748119) (lf 1144006672785342504) (lf 119311441748119) (lf 119311441748119)) (node (lf 140204444672215) (lf 1135043453861691468) (lf 140204444672215) (lf 140204444672215)) (node (lf 963859940924637212) (lf 135247849177096) (lf 963859940924637212) (lf 963859940924637212))))) (node (node (node (node (lf 1204357) (lf 774706001822973982) (lf 1044926379994693640) (lf 1204357)) (node (lf 130854635823270) (lf 7084306414808068325404) (lf 130854635823270) (lf 130854635823270)) (node (lf 66526963769417) (lf 7896017206044386557996) (lf 66526963769417) (lf 66526963769417)) (node (lf 8121147497) (lf 1144050653250650224) (lf 8121147497) (lf 8121147497))) (node (node (lf 5570224147) (lf 810742495423397932) (lf 1153029266813255702) (lf 5570224147)) (node (lf 532535) (lf 85769423781916) (lf 532535) (lf 532535)) (node (lf 548899) (lf 819750796135940142) (lf 548899) (lf 548899)) (node (lf 3195139) (lf 138001863180302) (lf 3195139) (lf 3195139))) (node (node (lf 1302559) (lf 1116991674574110772) (lf 1153030369411907652) (lf 1302559)) (node (lf 4362592303) (lf 819741998700740638) (lf 4362592303) (lf 4362592303)) (node (lf 108807456308923179341512744) (lf 98962489573428) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3375425) (lf 1107975678689460260) (lf 3375425) (lf 3375425))) (node (node (lf 2751782921) (lf 13087014988) (lf 2751782921) (lf 2751782921)) (node (lf 59928551710733) (lf 810740296735686696) (lf 59928551710733) (lf 59928551710733)) (node (lf 2007157) (lf 1144019866924712000) (lf 2007157) (lf 2007157)) (node (lf 3277175) (lf 1098987171132375110) (lf 3277175) (lf 3277175)))) (node (node (node (lf 1409392645) (lf 107212987531294) (lf 1071975465952673800) (lf 1409392645)) (node (lf 3691421747) (lf 774704904257503260) (lf 3691421747) (lf 3691421747)) (node (lf 2056413) (lf 7896071249239915102252) (lf 2056413) (lf 2056413)) (node (lf 1153058410315284712) (lf 137999849668616) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 810733704834072708) (lf 1135001675037114412) (lf 7305793448880598712356) (lf 810733704834072708)) (node (lf 499755) (lf 9298275991627431346204) (lf 499755) (lf 499755)) (node (lf 8929278100447367282850) (lf 95665028399150) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178765) (lf 1130511268542185492) (lf 3178765) (lf 3178765))) (node (node (lf 1400995) (lf 100062001127478) (lf 1153051260267364422) (lf 1400995)) (node (lf 12819226783) (lf 86867861635102) (lf 12819226783) (lf 12819226783)) (node (lf 16040943819) (lf 1144013269855240244) (lf 16040943819) (lf 16040943819)) (node (lf 3424585) (lf 1130534359494672422) (lf 3424585) (lf 3424585))) (node (node (lf 127554691580068) (lf 1117010368419266646) (lf 127554691580068) (lf 127554691580068)) (node (lf 14564352197) (lf 864783492264230952) (lf 14564352197) (lf 14564352197)) (node (lf 16980582645) (lf 6443073608) (lf 16980582645) (lf 16980582645)) (node (lf 3408255) (lf 140751985139800) (lf 3408255) (lf 3408255)))) (node (node (node (lf 2617368583) (lf 1144001175226966046) (lf 140748628738062) (lf 2617368583)) (node (lf 103915996881045) (lf 7084360458003596869660) (lf 103915996881045) (lf 103915996881045)) (node (lf 8389369933) (lf 1116987273641558060) (lf 8389369933) (lf 8389369933)) (node (lf 14020088513050138345532) (lf 138005084798984) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 118209782210711) (lf 107214061273134) (lf 7305793449980110340134) (lf 118209782210711)) (node (lf 1564827) (lf 6715389548831227346974) (lf 1564827) (lf 1564827)) (node (lf 15906676933) (lf 1135002771931267118) (lf 15906676933) (lf 15906676933)) (node (lf 3440927) (lf 1130494776001740822) (lf 3440927) (lf 3440927))) (node (node (lf 8412490009117514285188) (lf 105558217089088) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1613893) (lf 86868935573534) (lf 1613893) (lf 1613893)) (node (lf 138554371817644) (lf 963870381587398710) (lf 138554371817644) (lf 138554371817644)) (node (lf 3318163) (lf 134150821412912) (lf 3318163) (lf 3318163))) (node (node (lf 59926403964941) (lf 136347495825475) (lf 59926403964941) (lf 59926403964941)) (node (lf 1098999269451923604) (lf 92365419806760) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 69826975260727) (lf 117654187327564) (lf 69826975260727) (lf 69826975260727)) (node (lf 878300893853155356) (lf 1130537662727225452) (lf 878300893853155356) (lf 878300893853155356)))) (node (node (node (lf 24740957888517) (lf 92365419511843) (lf 7969876226739257507860) (lf 24740957888517)) (node (lf 93696104730988573316399126) (lf 864776895194464284) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 2089183) (lf 9372062976718496792620) (lf 2089183) (lf 2089183)) (node (lf 141304358887615) (lf 138003205521420) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 729097) (lf 819754099167117364) (lf 140751984590896) (lf 729097)) (node (lf 8389107765) (lf 783713204097630238) (lf 8389107765) (lf 8389107765)) (node (lf 16040927463) (lf 864790089333997620) (lf 16040927463) (lf 16040927463)) (node (lf 3375405) (lf 747687708499165220) (lf 3375405) (lf 3375405))) (node (node (lf 127005875364007) (lf 117653516124227) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729259987013) (lf 774711501327269928) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129856946281) (lf 1135007169977909302) (lf 62129856946281) (lf 62129856946281)) (node (lf 3309929) (lf 1130534361507938372) (lf 3309929) (lf 3309929))) (node (node (lf 1062952877763674276) (lf 6346391615862070296604) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 135804250415303) (lf 9372062974519473537064) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905775308983) (lf 1117010363385905238) (lf 136905775308983) (lf 136905775308983)) (node (lf 85768349966364) (lf 1062930883167813640) (lf 85768349966364) (lf 85768349966364))))) (node (node (node (node (lf 1335431) (lf 810737553727979550) (lf 17180262408) (lf 1335431)) (node (lf 62125695688749) (lf 756690505747988508) (lf 62125695688749) (lf 62125695688749)) (node (lf 16711885015) (lf 9297969755648862617644) (lf 16711885015) (lf 16711885015)) (node (lf 8121032793) (lf 138003205521435) (lf 8121032793) (lf 8121032793))) (node (node (lf 7748434236364146507923) (lf 878307491996762156) (lf 9076861016248450646038) (lf 7748434236364146507923)) (node (lf 4362510377) (lf 963856088607408156) (lf 4362510377) (lf 4362510377)) (node (lf 1990885) (lf 9371765740242601426990) (lf 1990885) (lf 1990885)) (node (lf 3350935) (lf 138004279394318) (lf 3350935) (lf 3350935))) (node (node (lf 1302685) (lf 1135014320561684532) (lf 1153040265016705092) (lf 1302685)) (node (lf 4228309023) (lf 9150404802561591132190) (lf 4228309023) (lf 4228309023)) (node (lf 136904835915945) (lf 1144013269854945332) (lf 136904835915945) (lf 136904835915945)) (node (lf 3522881) (lf 91269867372582) (lf 3522881) (lf 3522881))) (node (node (lf 26940786647049) (lf 136347495530531) (lf 26940786647049) (lf 26940786647049)) (node (lf 1663175) (lf 810740299420041256) (lf 1663175) (lf 1663175)) (node (lf 68727329300533) (lf 9298122889031309770816) (lf 68727329300533) (lf 68727329300533)) (node (lf 3424633) (lf 140750777180230) (lf 3424633) (lf 3424633)))) (node (node (node (lf 4630683653) (lf 86867861594142) (lf 140753058463752) (lf 4630683653)) (node (lf 16308936883) (lf 9371720694350722990108) (lf 16308936883) (lf 16308936883)) (node (lf 2056415) (lf 9298023798844391161900) (lf 2056415) (lf 2056415)) (node (lf 2056315) (lf 138001863180296) (lf 2056315) (lf 2056315))) (node (node (lf 2080563207) (lf 1144021519279570988) (lf 8707836070477622345764) (lf 2080563207)) (node (lf 516139) (lf 6420223629252828135454) (lf 516139) (lf 516139)) (node (lf 7047258181) (lf 95663954690094) (lf 7047258181) (lf 7047258181)) (node (lf 3211535) (lf 1130522263658627092) (lf 3211535) (lf 3211535))) (node (node (lf 88253503491431971867082756) (lf 107214598438966) (lf 1153055659521900632) (lf 88253503491431971867082756)) (node (lf 1441187619047702576) (lf 1144001175227007006) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 68726792478797) (lf 864791188845625398) (lf 68726792478797) (lf 68726792478797)) (node (lf 3490125) (lf 107762541953072) (lf 3490125) (lf 3490125))) (node (node (lf 1400875) (lf 1144031966183538774) (lf 1400875) (lf 1400875)) (node (lf 14832836805) (lf 864783494948585512) (lf 14832836805) (lf 14832836805)) (node (lf 16712114357) (lf 139646433067080) (lf 16712114357) (lf 16712114357)) (node (lf 3539327) (lf 1130533264412213352) (lf 3539327) (lf 3539327)))) (node (node (node (lf 4765048839) (lf 783718697226534947) (lf 1071975465952673806) (lf 4765048839)) (node (lf 1098981675319574676) (lf 810733702350274588) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1810589) (lf 963864885774172204) (lf 1810589) (lf 1810589)) (node (lf 9445872513900345131196) (lf 17181925384) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 963870386419851410) (lf 95663954616366) (lf 8781623047872106397734) (lf 963870386419851410)) (node (lf 2056371) (lf 774706003769131038) (lf 2056371) (lf 2056371)) (node (lf 15369543845) (lf 9298276001523035996206) (lf 15369543845) (lf 15369543845)) (node (lf 3195173) (lf 891797948437413910) (lf 3195173) (lf 3195173))) (node (node (lf 30239724216359) (lf 963877535526600768) (lf 30239724216359) (lf 30239724216359)) (node (lf 15369543813) (lf 1116979577060458526) (lf 15369543813) (lf 15369543813)) (node (lf 69826572574767) (lf 1135007169977614390) (lf 69826572574767) (lf 69826572574767)) (node (lf 3473761) (lf 17181138992) (lf 3473761) (lf 3473761))) (node (node (lf 59926403915789) (lf 139648916504688) (lf 59926403915789) (lf 59926403915789)) (node (lf 48934106488855) (lf 963862685677174824) (lf 48934106488855) (lf 48934106488855)) (node (lf 113039213253971786519593046) (lf 1144031961552699468) (lf 113039213253971786519593046) (lf 113039213253971786519593046)) (node (lf 864780749122306076) (lf 1099009161364930670) (lf 864780749122306076) (lf 864780749122306076)))) (node (node (node (lf 9887652997285959254020) (lf 92369916395560) (lf 9003074038853966594068) (lf 9887652997285959254020)) (node (lf 135801968320663) (lf 864776897878818844) (lf 135801968320663) (lf 135801968320663)) (node (lf 1585320401457348696) (lf 810743595270570030) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 9445881521099197104318) (lf 130852286480396) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 253979) (lf 98961147322420) (lf 140753326932016) (lf 253979)) (node (lf 12953559221) (lf 6715425577628246376478) (lf 12953559221) (lf 12953559221)) (node (lf 16577847527) (lf 864790092018352180) (lf 16577847527) (lf 16577847527)) (node (lf 3408175) (lf 882795697320525860) (lf 3408175) (lf 3408175))) (node (node (lf 8486322024707362447522) (lf 7516782627) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 57729259986953) (lf 6641611585233067819048) (lf 57729259986953) (lf 57729259986953)) (node (lf 1657386792662171752) (lf 9372080996614564446262) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3285391) (lf 1130538759554515012) (lf 3285391) (lf 3285391))) (node (node (lf 26941189316623) (lf 7084261378811794538524) (lf 26941189316623) (lf 26941189316623)) (node (lf 9076798002144061571270) (lf 7084333445201925619756) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140204310323415) (lf 1135024762163953750) (lf 140204310323415) (lf 140204310323415)) (node (lf 107212853608476) (lf 82466593488904) (lf 107212853608476) (lf 107212853608476)))))) (node (node (node (node (node (lf 548869) (lf 1134992876326379548) (lf 747687700647411720) (lf 548869)) (node (lf 91277957943850287122169894) (lf 9150296715071022415900) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 9076798001593970114710) (lf 9150368781461153497132) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9372063017957968363702) (lf 136347495825504) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1215988393071165446) (lf 1144006675268616232) (lf 7305658333195195957270) (lf 1215988393071165446)) (node (lf 1107989974220062870) (lf 85768350007324) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 843877) (lf 9150395804158429397038) (lf 843877) (lf 843877)) (node (lf 141304224751809) (lf 85222083428366) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 1286173) (lf 98962489376803) (lf 140753863868464) (lf 1286173)) (node (lf 12685058205) (lf 810734800788160542) (lf 12685058205) (lf 12685058205)) (node (lf 15503777959) (lf 963869282075738164) (lf 15503777959) (lf 15503777959)) (node (lf 3424567) (lf 1130522264732368932) (lf 3424567) (lf 3424567))) (node (node (lf 26940786663461) (lf 138551552344136) (lf 26940786663461) (lf 26940786663461)) (node (lf 12101532535098123534404) (lf 783718700582027304) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 1990771) (lf 1135012667535720512) (lf 1990771) (lf 1990771)) (node (lf 3482023) (lf 1130522267014070342) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1597587) (lf 878301993499017246) (lf 140750642249736) (lf 1597587)) (node (lf 62125695672361) (lf 6420241642551826022428) (lf 62125695672361) (lf 62125695672361)) (node (lf 778315) (lf 819749696624312364) (lf 778315) (lf 778315)) (node (lf 141303956300009) (lf 85222083428360) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 99516339626131) (lf 94564442800163) (lf 882795691481890852) (lf 99516339626131)) (node (lf 991285) (lf 85769423945756) (lf 991285) (lf 991285)) (node (lf 1892547) (lf 864786793483468846) (lf 1892547) (lf 1892547)) (node (lf 3547567) (lf 138005219033102) (lf 3547567) (lf 3547567))) (node (node (lf 1335331) (lf 864791188510081078) (lf 8560262136579375169606) (lf 1335331)) (node (lf 12953575607) (lf 7896071241543333707806) (lf 12953575607) (lf 12953575607)) (node (lf 1117020816129425576) (lf 9371909858729212428340) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3293509) (lf 1130512369261789222) (lf 3293509) (lf 3293509))) (node (node (lf 3288670217) (lf 139646433067075) (lf 3288670217) (lf 3288670217)) (node (lf 16040681671) (lf 819747495990444072) (lf 16040681671) (lf 16040681671)) (node (lf 139104933028083) (lf 1144019866924875840) (lf 139104933028083) (lf 139104933028083)) (node (lf 3391869) (lf 1062968269717995608) (lf 3391869) (lf 3391869)))) (node (node (node (lf 107763146588293) (lf 1116982328389730334) (lf 972867685371379724) (lf 107763146588293)) (node (lf 7852171315) (lf 7895990175650529263644) (lf 7852171315) (lf 7852171315)) (node (lf 2056395) (lf 94565516771372) (lf 2056395) (lf 2056395)) (node (lf 2056435) (lf 127553751547912) (lf 2056435) (lf 2056435))) (node (node (lf 47830836371475) (lf 878301994572759086) (lf 9076897052742051069988) (lf 47830836371475)) (node (lf 1564861) (lf 756691605259616286) (lf 1564861) (lf 1564861)) (node (lf 7852564517) (lf 963865984212058158) (lf 7852564517) (lf 7852564517)) (node (lf 3375389) (lf 1098963531162615828) (lf 3375389) (lf 3375389))) (node (node (lf 125905692598437) (lf 1135007169977540662) (lf 9076897092324469669996) (lf 125905692598437)) (node (lf 581699) (lf 1134993975838081054) (lf 581699) (lf 581699)) (node (lf 68726792233005) (lf 9150449851752004452406) (lf 68726792233005) (lf 68726792233005)) (node (lf 3424599) (lf 138003205521456) (lf 3424599) (lf 3424599))) (node (node (lf 15772000427) (lf 136352529055840) (lf 15772000427) (lf 15772000427)) (node (lf 16443449493) (lf 963862685005971496) (lf 16443449493) (lf 16443449493)) (node (lf 9298276040563618513076) (lf 136347495694408) (lf 9298276040563618513076) (lf 9298276040563618513076)) (node (lf 756694358065217564) (lf 1108013062084804712) (lf 756694358065217564) (lf 756694358065217564)))) (node (node (node (lf 4899020807) (lf 864783498371137576) (lf 140753461166094) (lf 4899020807)) (node (lf 3691405335) (lf 819740899189112860) (lf 3691405335) (lf 3691405335)) (node (lf 6510338079) (lf 1116987273641721900) (lf 6510338079) (lf 6510338079)) (node (lf 14093884496544902529118) (lf 91269867290636) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 5972877333) (lf 1116988373153112110) (lf 1153052357631524902) (lf 5972877333)) (node (lf 1548349) (lf 6641611579735509680158) (lf 1548349) (lf 1548349)) (node (lf 7047274535) (lf 819754093328646196) (lf 7047274535) (lf 7047274535)) (node (lf 3162407) (lf 1062934734277804054) (lf 3162407) (lf 3162407))) (node (node (lf 100617059377319) (lf 1116998268757762112) (lf 100617059377319) (lf 100617059377319)) (node (lf 12027736542807803314182) (lf 9372080983420424912926) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 140203773485231) (lf 9298122883533751631926) (lf 140203773485231) (lf 140203773485231)) (node (lf 3195235) (lf 972885282054144068) (lf 3195235) (lf 3195235))) (node (node (lf 90673421238059478307602444) (lf 1135043458626453624) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 103367511432038939215151126) (lf 92366493712424) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905775538391) (lf 136347495825484) (lf 136905775538391) (lf 136905775538391)) (node (lf 89620667269148) (lf 140754334695542) (lf 89620667269148) (lf 89620667269148))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1144021518205829148) (lf 140748494503944) (lf 77978150488493595035746308)) (node (lf 1071961176664260774) (lf 6420223628153316507676) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 6510288983) (lf 7084360466799689891884) (lf 6510288983) (lf 6510288983)) (node (lf 66528440393833) (lf 1144050653250650208) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1204243) (lf 878297596391964716) (lf 1098960780235505686) (lf 1204243)) (node (lf 450613) (lf 1144000075715379228) (lf 450613) (lf 450613)) (node (lf 843811) (lf 819750794525327406) (lf 843811) (lf 843811)) (node (lf 141304157634752) (lf 91269867290638) (lf 141304157634752) (lf 141304157634752))) (node (node (lf 10478164998020038606860) (lf 98963563118627) (lf 8707755023276515573828) (lf 10478164998020038606860)) (node (lf 16980091037) (lf 9371756724247253647390) (lf 16980091037) (lf 16980091037)) (node (lf 62129453998121) (lf 1135006070465953844) (lf 62129453998121) (lf 62129453998121)) (node (lf 3506491) (lf 1071946881670430756) (lf 3506491) (lf 3506491))) (node (node (lf 3288670247) (lf 117660831105100) (lf 3288670247) (lf 3288670247)) (node (lf 1925323) (lf 9371729708147047514152) (lf 1925323) (lf 1925323)) (node (lf 16577880275) (lf 105560633081920) (lf 16577880275) (lf 16577880275)) (node (lf 3277173) (lf 1130533262130511942) (lf 3277173) (lf 3277173)))) (node (node (node (lf 1409359877) (lf 86866250981406) (lf 140750776483848) (lf 1409359877)) (node (lf 11216124826914795126824) (lf 774704902646890524) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 1827037) (lf 9371765739143089799212) (lf 1827037) (lf 1827037)) (node (lf 141303956283609) (lf 90170355646472) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 10537312389) (lf 94568939651116) (lf 1062939679261065252) (lf 10537312389)) (node (lf 991273) (lf 1116978477548830748) (lf 991273) (lf 991273)) (node (lf 1925283) (lf 95662612480046) (lf 1925283) (lf 1925283)) (node (lf 3227913) (lf 1130493676355878932) (lf 3227913) (lf 3227913))) (node (node (lf 417827) (lf 100060658950198) (lf 8707908146763358076998) (lf 417827)) (node (lf 12819292335) (lf 9298023791147809767454) (lf 12819292335) (lf 12819292335)) (node (lf 16040960235) (lf 1144013269855109172) (lf 16040960235) (lf 16040960235)) (node (lf 3227975) (lf 1062940781927301158) (lf 3227975) (lf 3227975))) (node (node (lf 128104447402149) (lf 117655261069379) (lf 128104447402149) (lf 128104447402149)) (node (lf 1990867) (lf 9150404808059149271080) (lf 1990867) (lf 1990867)) (node (lf 139104664576181) (lf 9298276011418640646208) (lf 139104664576181) (lf 139104664576181)) (node (lf 3539325) (lf 1130537661385048152) (lf 3539325) (lf 3539325)))) (node (node (node (lf 2617319431) (lf 1134993975838007326) (lf 1062977062656868364) (lf 2617319431)) (node (lf 7852171285) (lf 9297942725255005323292) (lf 7852171285) (lf 7852171285)) (node (lf 6510321741) (lf 963864884029259820) (lf 6510321741) (lf 6510321741)) (node (lf 14020088513050675347548) (lf 130852286480392) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 118209782145171) (lf 95668450951214) (lf 1098969576328527910) (lf 118209782145171)) (node (lf 2056381) (lf 9371702681051725103134) (lf 2056381) (lf 2056381)) (node (lf 15638241477) (lf 9371909855430677545006) (lf 15638241477) (lf 15638241477)) (node (lf 3522845) (lf 738675561106538518) (lf 3522845) (lf 3522845))) (node (node (lf 125906229502117) (lf 1144021519950659638) (lf 125906229502117) (lf 125906229502117)) (node (lf 1630403) (lf 9150548917749667250206) (lf 1630403) (lf 1630403)) (node (lf 138554371817700) (lf 100063074910262) (lf 138554371817700) (lf 138554371817700)) (node (lf 3391835) (lf 138004547862576) (lf 3391835) (lf 3391835))) (node (node (lf 1417261) (lf 139646433230915) (lf 1417261) (lf 1417261)) (node (lf 990910679371776148) (lf 1134999473396187176) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 69827109511223) (lf 139646433361992) (lf 69827109511223) (lf 69827109511223)) (node (lf 783712101566103580) (lf 1071986461069115419) (lf 783712101566103580) (lf 783712101566103580)))) (node (node (node (lf 13624500363) (lf 92369916100648) (lf 738671705970737172) (lf 13624500363)) (node (lf 65424633258023) (lf 9150404801462079504412) (lf 65424633258023) (lf 65424633258023)) (node (lf 1827031) (lf 1135001672419770412) (lf 1827031) (lf 1827031)) (node (lf 115457101795695841518534718) (lf 108862053597196) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 172041) (lf 1144009973803499566) (lf 1044953867785797680) (lf 172041)) (node (lf 8389140541) (lf 783713201681711134) (lf 8389140541) (lf 8389140541)) (node (lf 7986798663) (lf 9150404814656219037748) (lf 7986798663) (lf 7986798663)) (node (lf 3309863) (lf 1130537656955863062) (lf 3309863) (lf 3309863))) (node (node (lf 127005875314855) (lf 1144019866924638272) (lf 127005875314855) (lf 127005875314855)) (node (lf 14430036103) (lf 774711499716657192) (lf 14430036103) (lf 14430036103)) (node (lf 16040911023) (lf 1135007169977778230) (lf 16040911023) (lf 16040911023)) (node (lf 3178857) (lf 1062957274601717828) (lf 3178857) (lf 3178857))) (node (node (lf 1062952877763674276) (lf 1144052852273938499) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 122610110881991) (lf 1116985074618597416) (lf 122610110881991) (lf 122610110881991)) (node (lf 140204444672183) (lf 1144050653250650188) (lf 140204444672183) (lf 140204444672183)) (node (lf 963856087936163868) (lf 675621309442588680) (lf 963856087936163868) (lf 963856087936163868))))) (node (node (node (node (lf 1335429) (lf 878296495940796446) (lf 140748628738056) (lf 1335429)) (node (lf 1071961176664260774) (lf 756690504137375772) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 6510288969) (lf 810742497369554988) (lf 6510288969) (lf 6510288969)) (node (lf 8121147481) (lf 1144052852273938544) (lf 8121147481) (lf 8121147481))) (node (node (lf 10134659219) (lf 878300894926897196) (lf 8707836062781040951318) (lf 10134659219)) (node (lf 450601) (lf 1116978477548535836) (lf 450601) (lf 450601)) (node (lf 106994141370981130044981282) (lf 819750797209681966) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3219847) (lf 108862053597198) (lf 3219847) (lf 3219847))) (node (node (lf 10551960982613777399830) (lf 1116991671687995444) (lf 8560262135479863541828) (lf 10551960982613777399830)) (node (lf 4362592287) (lf 7896026205547059920926) (lf 4362592287) (lf 4362592287)) (node (lf 108807751456828358694338600) (lf 98963563315252) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3408193) (lf 1130538757407031332) (lf 3408193) (lf 3408193))) (node (node (lf 7046766631) (lf 7516815395) (lf 7046766631) (lf 7046766631)) (node (lf 59928551661581) (lf 810740297004122152) (lf 59928551661581) (lf 59928551661581)) (node (lf 68727597867123) (lf 963875879816708160) (lf 68727597867123) (lf 68727597867123)) (node (lf 3309943) (lf 1130537660177088582) (lf 3309943) (lf 3309943)))) (node (node (node (lf 2483134469) (lf 963857187447791646) (lf 1098997064119549960) (lf 2483134469)) (node (lf 92487031301390908245950482) (lf 774704905331245084) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1810587) (lf 864785692898099244) (lf 1810587) (lf 1810587)) (node (lf 1153058410315284696) (lf 10402267144) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 1237015) (lf 1135014320024813612) (lf 7969876235535350530084) (lf 1237015)) (node (lf 499739) (lf 9372062967922403770396) (lf 499739) (lf 499739)) (node (lf 1876069) (lf 1116988373153153070) (lf 1876069) (lf 1876069)) (node (lf 3195149) (lf 891797948303196180) (lf 3195149) (lf 3195149))) (node (node (lf 1466531) (lf 107214598307894) (lf 8707908156658962727000) (lf 1466531)) (node (lf 17114325167) (lf 86868935376926) (lf 17114325167) (lf 17114325167)) (node (lf 16040943787) (lf 9298276004821570879540) (lf 16040943787) (lf 16040943787)) (node (lf 3457353) (lf 1130537658029604902) (lf 3457353) (lf 3457353))) (node (node (lf 127554691580068) (lf 1135024762163740739) (lf 127554691580068) (lf 127554691580068)) (node (lf 16443449555) (lf 864783492532666408) (lf 16443449555) (lf 16443449555)) (node (lf 139104933028021) (lf 7516815432) (lf 139104933028021) (lf 139104933028021)) (node (lf 3441023) (lf 140751984877656) (lf 3441023) (lf 3441023)))) (node (node (node (lf 4764852231) (lf 1144021518340046878) (lf 118753161773070) (lf 4764852231)) (node (lf 134702322458773) (lf 810733699934355484) (lf 134702322458773) (lf 134702322458773)) (node (lf 6241755165) (lf 1135001672419475500) (lf 6241755165) (lf 6241755165)) (node (lf 141304224719085) (lf 135250333057032) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 118209782145159) (lf 963865983540813870) (lf 7969876236634862157862) (lf 118209782145159)) (node (lf 2056383) (lf 7084324430306089467934) (lf 2056383) (lf 2056383)) (node (lf 15906676901) (lf 1144009971320225838) (lf 15906676901) (lf 15906676901)) (node (lf 3490079) (lf 85222217875478) (lf 3490079) (lf 3490079))) (node (node (lf 8412526037914533249156) (lf 107215269232704) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 97926681079912863791333380) (lf 1116979577060327454) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1135037413930598572) (lf 100062001201206) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3375457) (lf 138005084799024) (lf 3375457) (lf 3375457))) (node (node (lf 26941055082509) (lf 138549404860528) (lf 26941055082509) (lf 26941055082509)) (node (lf 1098999269854576788) (lf 92366493548584) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 69826975162455) (lf 117655261069388) (lf 69826975162455) (lf 69826975162455)) (node (lf 819744752848519196) (lf 1108015261108060268) (lf 819744752848519196) (lf 819744752848519196)))) (node (node (node (lf 42333143932933) (lf 92369916264488) (lf 1153029266679037972) (lf 42333143932933)) (node (lf 100617327796375) (lf 864776895462899740) (lf 100617327796375) (lf 100617327796375)) (node (lf 1826975) (lf 9372080991117006307372) (lf 1826975) (lf 1826975)) (node (lf 9445881521099734106334) (lf 127553751547916) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1261056275651919880) (lf 864790095440904244) (lf 1062977062656868400) (lf 1261056275651919880)) (node (lf 4094009373) (lf 9150368773764572102686) (lf 4094009373) (lf 4094009373)) (node (lf 16577798375) (lf 864790089602433076) (lf 16577798375) (lf 16577798375)) (node (lf 3391789) (lf 1130494776941264932) (lf 3391789) (lf 3391789))) (node (node (lf 127005338427527) (lf 117660831105096) (lf 127005338427527) (lf 127005338427527)) (node (lf 40136939708425) (lf 774711502401011752) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129856946225) (lf 1144014369366868022) (lf 62129856946225) (lf 62129856946225)) (node (lf 3342697) (lf 1098986071620747332) (lf 3342697) (lf 3342697))) (node (node (lf 129754989961380) (lf 6420178592157042720796) (lf 129754989961380) (lf 129754989961380)) (node (lf 119311441649815) (lf 9372080988917983051816) (lf 119311441649815) (lf 119311441649815)) (node (lf 140204310421719) (lf 1135024762163822678) (lf 140204310421719) (lf 140204310421719)) (node (lf 107212853477404) (lf 140747420631048) (lf 107212853477404) (lf 107212853477404))))) (node (node (node (node (lf 1597575) (lf 810734798842003486) (lf 891820483057057800) (lf 1597575)) (node (lf 35737416622121) (lf 756690506821730332) (lf 35737416622121) (lf 35737416622121)) (node (lf 16644776150) (lf 9371756731943835041836) (lf 16644776150) (lf 16644776150)) (node (lf 13872496543863466164312) (lf 10401972232) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1220629) (lf 107213927022636) (lf 1153051257046138902) (lf 1220629)) (node (lf 532533) (lf 963856089681149980) (lf 532533) (lf 532533)) (node (lf 1876163) (lf 864786790799114286) (lf 1876163) (lf 1876163)) (node (lf 3416479) (lf 129752774836238) (lf 3416479) (lf 3416479))) (node (node (lf 12953313437) (lf 1144013272338382900) (lf 8707908145663846449220) (lf 12953313437)) (node (lf 8523341879) (lf 9297978755151535980574) (lf 8523341879) (lf 8523341879)) (node (lf 136904835899561) (lf 963869282746941492) (lf 136904835899561) (lf 136904835899561)) (node (lf 3547567) (lf 137999849750566) (lf 3547567) (lf 3547567))) (node (node (lf 57727649128485) (lf 136350381572172) (lf 57727649128485) (lf 57727649128485)) (node (lf 1958091) (lf 9150395800859894513704) (lf 1958091) (lf 1958091)) (node (lf 112434676557187077582389300) (lf 9371909865326282195008) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (node (lf 3449251) (lf 140750776918086) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4630814725) (lf 107212987695134) (lf 1108015258624950280) (lf 4630814725)) (node (lf 16308953267) (lf 6641611578635998052380) (lf 16308953267) (lf 16308953267)) (node (lf 1826971) (lf 9371810775139363586092) (lf 1826971) (lf 1826971)) (node (lf 1024123) (lf 108862053597192) (lf 1024123) (lf 1024123))) (node (node (lf 3691241495) (lf 810743593928343587) (lf 1153040262869221412) (lf 3691241495)) (node (lf 516123) (lf 6641584558137745408030) (lf 516123) (lf 516123)) (node (lf 7047258149) (lf 95665028431918) (lf 7047258149) (lf 7047258149)) (node (lf 3244303) (lf 1044920335634071572) (lf 3244303) (lf 3244303))) (node (node (lf 88255274378863047984037892) (lf 1116992774085738550) (lf 8781713156148537688168) (lf 88255274378863047984037892)) (node (lf 17248559295) (lf 963857187447865374) (lf 17248559295) (lf 17248559295)) (node (lf 68727060930637) (lf 864791189114060854) (lf 68727060930637) (lf 68727060930637)) (node (lf 3227987) (lf 138001863180336) (lf 3227987) (lf 3227987))) (node (node (lf 3154485291) (lf 10939662432) (lf 3154485291) (lf 3154485291)) (node (lf 16443482329) (lf 9150449844055423057960) (lf 16443482329) (lf 16443482329)) (node (lf 16980549861) (lf 117654187327560) (lf 16980549861) (lf 16980549861)) (node (lf 100066497421366) (lf 1071984265065775208) (lf 100066497421366) (lf 100066497421366)))) (node (node (node (lf 11208417415) (lf 783718705078321192) (lf 1108004263508508686) (lf 11208417415)) (node (lf 1098977826827436180) (lf 9150395794262824747036) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 16980353181) (lf 9150548925446248644652) (lf 16980353181) (lf 16980353181)) (node (lf 9445872513900345000124) (lf 10401988620) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 963870385950048390) (lf 107214061436974) (lf 1153040263003439142) (lf 963870385950048390)) (node (lf 1400987) (lf 774706004842872862) (lf 1400987) (lf 1400987)) (node (lf 1892455) (lf 9372062977818008420398) (lf 1892455) (lf 1892455)) (node (lf 3227941) (lf 972862741730230294) (lf 3227941) (lf 3227941))) (node (node (lf 88858040197222780681601030) (lf 105559559266368) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 125357547602052) (lf 1134993975838375966) (lf 125357547602052) (lf 125357547602052)) (node (lf 69826438324271) (lf 1144014369366573110) (lf 69826438324271) (lf 69826438324271)) (node (lf 3490145) (lf 17181925424) (lf 3490145) (lf 3490145))) (node (node (lf 90673421238059478307651620) (lf 139646433361987) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 65426781003847) (lf 963862686750916648) (lf 65426781003847) (lf 65426781003847)) (node (lf 113039213253971786519593014) (lf 7516979276) (lf 113039213253971786519593014) (lf 113039213253971786519593014)) (node (lf 864776894858919964) (lf 1130538762373087342) (lf 864776894858919964) (lf 864776894858919964)))) (node (node (node (lf 9887797121270128132100) (lf 1116985077504344104) (lf 9076861015148939018260) (lf 9887797121270128132100)) (node (lf 855784546461073558) (lf 9150449837458353291292) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1585320401457348696) (lf 810743595539005486) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 9408965512754617893054) (lf 134150821412876) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1286299) (lf 107214463926324) (lf 1099009158747635760) (lf 1286299)) (node (lf 12953559213) (lf 7084360459103108497438) (lf 12953559213) (lf 12953559213)) (node (lf 16040911047) (lf 9150449850652492824628) (lf 16040911047) (lf 16040911047)) (node (lf 3457327) (lf 1130511269615927332) (lf 3457327) (lf 3457327))) (node (node (lf 8486285992611741450374) (lf 13087146056) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 57730333745221) (lf 6715398561528040243240) (lf 57730333745221) (lf 57730333745221)) (node (lf 13577312605488510992432) (lf 963875879145504832) (lf 13577312605488510992432) (lf 13577312605488510992432)) (node (lf 3342703) (lf 140750642962500) (lf 3342703) (lf 3342703))) (node (node (lf 61026184060967) (lf 711654508132024348) (lf 61026184060967) (lf 61026184060967)) (node (lf 8191327264458147414166) (lf 783720898263105580) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 140204310323383) (lf 1144031961552912470) (lf 140204310323383) (lf 140204310323383)) (node (lf 1116982328255512604) (lf 891795194289242120) (lf 1116982328255512604) (lf 1116982328255512604)))))) (node (node (node (node (node (lf 90119) (lf 1135014318951071772) (lf 90163174998024) (lf 90119)) (node (lf 91277957943850287122169870) (lf 9297870667660967264284) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1777753) (lf 9297942734051098345516) (lf 1777753) (lf 1777753)) (node (lf 9150697582724241866934) (lf 138546787516512) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1215997189164187654) (lf 783720896249823267) (lf 1153012774138593302) (lf 1215997189164187654)) (node (lf 9076653868811560468630) (lf 85769423749148) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 942181) (lf 9297969756748374245422) (lf 942181) (lf 942181)) (node (lf 141304291885304) (lf 85222217662478) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 10478020865789331144716) (lf 98966986031156) (lf 140753998102576) (lf 10478020865789331144716)) (node (lf 16980091061) (lf 810734801861902366) (lf 16980091061) (lf 16980091061)) (node (lf 1908841) (lf 98962489540660) (lf 1908841) (lf 1908841)) (node (lf 3277113) (lf 1044925283906158628) (lf 3277113) (lf 3277113))) (node (node (lf 2751782949) (lf 139646433034307) (lf 2751782949) (lf 2751782949)) (node (lf 12101532535098123534344) (lf 783718701655769128) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 7986913395) (lf 1144019866924679232) (lf 7986913395) (lf 7986913395)) (node (lf 3178869) (lf 1044943975603830854) (lf 3178869) (lf 3178869)))) (node (node (node (lf 7158066364012550996100) (lf 864777994370547742) (lf 972886377069330440) (lf 7158066364012550996100)) (node (lf 62126769446957) (lf 6641602571436743295004) (lf 62126769446957) (lf 62126769446957)) (node (lf 1007711) (lf 819749697698054188) (lf 1007711) (lf 1007711)) (node (lf 141303956299993) (lf 137998641561608) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 10537312403) (lf 94568939520044) (lf 891802890870849572) (lf 10537312403)) (node (lf 532521) (lf 1116978477548699676) (lf 532521) (lf 532521)) (node (lf 1892515) (lf 9150449847353957941294) (lf 1892515) (lf 1892515)) (node (lf 3383707) (lf 17181925390) (lf 3383707) (lf 3383707))) (node (node (lf 303139) (lf 878307492667850806) (lf 9002983994349209714758) (lf 303139)) (node (lf 12953575599) (lf 864777996316704798) (lf 12953575599) (lf 12953575599)) (node (lf 136355080093864) (lf 98963563479092) (lf 136355080093864) (lf 136355080093864)) (node (lf 3342661) (lf 1130522264866586662) (lf 3342661) (lf 3342661))) (node (node (lf 7046832169) (lf 139651063988300) (lf 7046832169) (lf 7046832169)) (node (lf 130856783528134) (lf 819747496258879528) (lf 130856783528134) (lf 130856783528134)) (node (lf 16712114419) (lf 1116998268758130752) (lf 16712114419) (lf 16712114419)) (node (lf 3416479) (lf 1130533263338471512) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1105927) (lf 1116979577060089886) (lf 118753161773068) (lf 1105927)) (node (lf 64324987412517) (lf 783712103512260636) (lf 64324987412517) (lf 64324987412517)) (node (lf 1663131) (lf 1116987273641525292) (lf 1663131) (lf 1663131)) (node (lf 2056427) (lf 138004279394312) (lf 2056427) (lf 2056427))) (node (node (lf 47832447049751) (lf 864786790262095907) (lf 972868784883105830) (lf 47832447049751)) (node (lf 1548467) (lf 756691606333358110) (lf 1548467) (lf 1548467)) (node (lf 6778560549) (lf 963865985285799982) (lf 6778560549) (lf 6778560549)) (node (lf 3391773) (lf 1130537656821645332) (lf 3391773) (lf 3391773))) (node (node (lf 99517145063557) (lf 1135014320695902262) (lf 1153055660864077932) (lf 99517145063557)) (node (lf 614467) (lf 1144001175227039774) (lf 614467) (lf 614467)) (node (lf 110016382146554406048989228) (lf 9298023804341949300790) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3490135) (lf 127553751547952) (lf 3490135) (lf 3490135))) (node (node (lf 11745452171) (lf 138546787385411) (lf 11745452171) (lf 11745452171)) (node (lf 16443482309) (lf 92365419773992) (lf 16443482309) (lf 16443482309)) (node (lf 2023543) (lf 138546787385416) (lf 2023543) (lf 2023543)) (node (lf 774704902311346204) (lf 1130538761970434152) (lf 774704902311346204) (lf 774704902311346204)))) (node (node (node (lf 4899282953) (lf 92363808899107) (lf 7969669061156398088212) (lf 4899282953)) (node (lf 3691307031) (lf 7896026204447548293148) (lf 3691307031) (lf 3691307031)) (node (lf 8523604055) (lf 1135001672419639340) (lf 8523604055) (lf 8523604055)) (node (lf 14093884496544902529086) (lf 137999849668620) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 188425) (lf 1135002774548742190) (lf 9076897053841562697766) (lf 188425)) (node (lf 4362575925) (lf 6715398556030482104350) (lf 4362575925) (lf 4362575925)) (node (lf 7986864231) (lf 7896026217641687826484) (lf 7986864231) (lf 7986864231)) (node (lf 3211559) (lf 1130533258909286422) (lf 3211559) (lf 3211559))) (node (node (lf 96218610196615) (lf 1135012670153392192) (lf 96218610196615) (lf 96218610196615)) (node (lf 98531217821732469624815622) (lf 6420241649148895789096) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040943791) (lf 9371909859828724056118) (lf 16040943791) (lf 16040943791)) (node (lf 3260771) (lf 1130522266879852612) (lf 3260771) (lf 3260771))) (node (node (lf 130303739125925) (lf 1144050655733727352) (lf 130303739125925) (lf 130303739125925)) (node (lf 103367511432038939215052822) (lf 1116985074618466344) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 136905775538359) (lf 138546787516492) (lf 136905775538359) (lf 136905775538359)) (node (lf 85767007789084) (lf 108856348868616) (lf 85767007789084) (lf 85767007789084))))) (node (node (node (node (lf 1106053) (lf 756694358199435294) (lf 91262686642184) (lf 1106053)) (node (lf 130853629149350) (lf 6641584557038233780252) (lf 130853629149350) (lf 130853629149350)) (node (lf 5973401673) (lf 810742495758942252) (lf 5973401673) (lf 5973401673)) (node (lf 8121147509) (lf 1144052852273938528) (lf 8121147509) (lf 8121147509))) (node (node (lf 1543675923) (lf 810742494416699427) (lf 140747555078166) (lf 1543675923)) (node (lf 8120623157) (lf 963856087936237596) (lf 8120623157) (lf 8120623157)) (node (lf 876611) (lf 819750794793762862) (lf 876611) (lf 876611)) (node (lf 3162371) (lf 10402267150) (lf 3162371) (lf 3162371))) (node (node (lf 85837127663780156267462668) (lf 98966986162228) (lf 9002902928456405270596) (lf 85837127663780156267462668)) (node (lf 1564735) (lf 7084369466302363254814) (lf 1564735) (lf 1564735)) (node (lf 108807751488355205487820872) (lf 1144013269854912564) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3522875) (lf 1130534359360454692) (lf 3522875) (lf 3522875))) (node (node (lf 26940786663433) (lf 10939531340) (lf 26940786663433) (lf 26940786663433)) (node (lf 1663115) (lf 6715425583125804515368) (lf 1663115) (lf 1663115)) (node (lf 16577880243) (lf 1116998268757835840) (lf 16577880243) (lf 16577880243)) (node (lf 3162487) (lf 1071965573368102982) (lf 3162487) (lf 3162487)))) (node (node (node (lf 2483101701) (lf 107212987498526) (lf 1044953867785797640) (lf 2483101701)) (node (lf 11216124835161333661736) (lf 774704902915325980) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1810643) (lf 864785691287486508) (lf 1810643) (lf 1810643)) (node (lf 136905641238745) (lf 137999715434504) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 12147990677) (lf 107213927350316) (lf 1098968476816900132) (lf 12147990677)) (node (lf 11511308769138041061416) (lf 1134992876326748188) (lf 11511308769138041061416) (lf 11511308769138041061416)) (node (lf 1990851) (lf 963865983540854830) (lf 1990851) (lf 1990851)) (node (lf 3293449) (lf 85222083657748) (lf 3293449) (lf 3293449))) (node (node (lf 1351843) (lf 963877534855512118) (lf 1153049061244076102) (lf 1351843)) (node (lf 12819292319) (lf 9371810767442782191646) (lf 12819292319) (lf 12819292319)) (node (lf 15906726091) (lf 1116991671688364084) (lf 15906726091) (lf 15906726091)) (node (lf 3293511) (lf 1130533259983028262) (lf 3293511) (lf 3293511))) (node (node (lf 11342758052) (lf 117660831318102) (lf 11342758052) (lf 11342758052)) (node (lf 1728659) (lf 9297978760649094119464) (lf 1728659) (lf 1728659)) (node (lf 16443662517) (lf 9372062987713613070400) (lf 16443662517) (lf 16443662517)) (node (lf 3359103) (lf 1108004265991782488) (lf 3359103) (lf 3359103)))) (node (node (node (lf 4764803079) (lf 1135014319085289502) (lf 1108015258624950284) (lf 4764803079)) (node (lf 64324987297813) (lf 9371729701549977747484) (lf 64324987297813) (lf 64324987297813)) (node (lf 8389402717) (lf 94564443062316) (lf 8389402717) (lf 8389402717)) (node (lf 14020088513050675347516) (lf 138004682096648) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 100615985488007) (lf 95662344003630) (lf 1107976775717486630) (lf 100615985488007)) (node (lf 1564851) (lf 6420241643651337650206) (lf 1564851) (lf 1564851)) (node (lf 15638241445) (lf 95665028595758) (lf 15638241445) (lf 15638241445)) (node (lf 3359007) (lf 1130493676490096662) (lf 3359007) (lf 3359007))) (node (node (lf 125906229436549) (lf 105557948653632) (lf 125906229436549) (lf 125906229436549)) (node (lf 1663171) (lf 9298122870339612098590) (lf 1663171) (lf 1663171)) (node (lf 1135037413930598572) (lf 1116992771199664182) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3490139) (lf 130852286480432) (lf 3490139) (lf 3490139))) (node (node (lf 24741897609229) (lf 139651063988320) (lf 24741897609229) (lf 24741897609229)) (node (lf 1098999269854691476) (lf 1144006672785145896) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 66528440148023) (lf 1135043453861691464) (lf 66528440148023) (lf 66528440148023)) (node (lf 878297595318222876) (lf 1071986464089030764) (lf 878297595318222876) (lf 878297595318222876)))) (node (node (node (lf 111062084173963) (lf 963862690173468712) (lf 8707601874500905631764) (lf 111062084173963)) (node (lf 65424633258007) (lf 9297978754052024352796) (lf 65424633258007) (lf 65424633258007)) (node (lf 17114587351) (lf 1144008871808729132) (lf 17114587351) (lf 17114587351)) (node (lf 141304358953199) (lf 138001997414412) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 5972860937) (lf 1144009971319988270) (lf 1062968266563715120) (lf 5972860937)) (node (lf 4094074925) (lf 7895990176750040891422) (lf 4094074925) (lf 4094074925)) (node (lf 7986798631) (lf 9297978767246163886132) (lf 7986798631) (lf 7986798631)) (node (lf 3326247) (lf 1130538756467507222) (lf 3326247) (lf 3326247))) (node (node (lf 127004935774343) (lf 1144021520621748288) (lf 127004935774343) (lf 127004935774343)) (node (lf 1035945575395639430) (lf 774711499985092648) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 17114718383) (lf 1144014369366736950) (lf 17114718383) (lf 17114718383)) (node (lf 3211625) (lf 1130533261996294212) (lf 3211625) (lf 3211625))) (node (node (lf 129753983303844) (lf 1144052856904466556) (lf 129753983303844) (lf 129753983303844)) (node (lf 135804653084887) (lf 1134999473396514856) (lf 135804653084887) (lf 135804653084887)) (node (lf 136905775440087) (lf 1144052852273938508) (lf 136905775440087) (lf 136905775440087)) (node (lf 963877533110681628) (lf 81367081844744) (lf 963877533110681628) (lf 963877533110681628))))) (node (node (node (node (lf 1597573) (lf 783715955963707422) (lf 118753161773064) (lf 1597573)) (node (lf 26941189365801) (lf 756690504405811228) (lf 26941189365801) (lf 26941189365801)) (node (lf 8120967257) (lf 810742498443296812) (lf 8120967257) (lf 8120967257)) (node (lf 66528306077785) (lf 9372081032898448162936) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 12013707411) (lf 819749701120606252) (lf 1153040261929697302) (lf 12013707411)) (node (lf 8120623145) (lf 1134992876326453276) (lf 8120623145) (lf 8120623145)) (node (lf 1892581) (lf 9150404811357684154414) (lf 1892581) (lf 1892581)) (node (lf 3227907) (lf 118757658394638) (lf 3227907) (lf 3227907))) (node (node (lf 10551960982613777399822) (lf 1135006073083625524) (lf 9002983993249698086980) (lf 10551960982613777399822)) (node (lf 8523358271) (lf 819742000042917918) (lf 8523358271) (lf 8523358271)) (node (lf 108807751488355205487591464) (lf 1116991671688069172) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3473729) (lf 140748495478820) (lf 3473729) (lf 3473729))) (node (node (lf 57727112241161) (lf 10939662412) (lf 57727112241161) (lf 57727112241161)) (node (lf 12249124504285601153092) (lf 7896017203845363302440) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 68727329415221) (lf 963875880890449984) (lf 68727329415221) (lf 68727329415221)) (node (lf 3342711) (lf 1107994370387132486) (lf 3342711) (lf 3342711)))) (node (node (node (lf 4630618117) (lf 963877533244899358) (lf 140751984590856) (lf 4630618117)) (node (lf 12282405043) (lf 9150359765465805717532) (lf 12282405043) (lf 12282405043)) (node (lf 1827027) (lf 864785693971841068) (lf 1827027) (lf 1827027)) (node (lf 1121531563521933528) (lf 16844718088) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 2080563219) (lf 1144008874291871788) (lf 1153029267752779812) (lf 2080563219)) (node (lf 1007677) (lf 9372080982320913285148) (lf 1007677) (lf 1007677)) (node (lf 7315726437) (lf 1144009971320029230) (lf 7315726437) (lf 7315726437)) (node (lf 3244301) (lf 1130512368053829652) (lf 3244301) (lf 3244301))) (node (node (lf 1351717) (lf 100066497790006) (lf 9076861052532334362712) (lf 1351717)) (node (lf 17114325151) (lf 1116979577060130846) (lf 17114325151) (lf 17114325151)) (node (lf 9224444023324234301610) (lf 9372062981116543303732) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3391821) (lf 1130538757541249062) (lf 3391821) (lf 3391821))) (node (node (lf 15570641062) (lf 1135024766928781398) (lf 15570641062) (lf 15570641062)) (node (lf 14564352149) (lf 7896071247040891846696) (lf 14564352149) (lf 14564352149)) (node (lf 16712114405) (lf 136347495530568) (lf 16712114405) (lf 16712114405)) (node (lf 3473791) (lf 140754334449752) (lf 3473791) (lf 3473791)))) (node (node (node (lf 2617434119) (lf 774711505823563816) (lf 17180262414) (lf 2617434119)) (node (lf 846776247694688404) (lf 7896017197248293535772) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 8389369885) (lf 1144008871808434220) (lf 8389369885) (lf 8389369885)) (node (lf 141304224653533) (lf 138005219033096) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 819742003734659206) (lf 963877534318641198) (lf 1153029267886997542) (lf 819742003734659206)) (node (lf 1466539) (lf 774706002426953758) (lf 1466539) (lf 1466539)) (node (lf 16443547845) (lf 1116988373153480750) (lf 16443547845) (lf 16443547845)) (node (lf 3522847) (lf 137998776008726) (lf 3522847) (lf 3522847))) (node (node (lf 8412526040113556504708) (lf 963875879145439267) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 11953940559313576148996) (lf 1134993975838244894) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 138554371768492) (lf 100063074943030) (lf 138554371768492) (lf 138554371768492)) (node (lf 3408225) (lf 135250333057072) (lf 3408225) (lf 3408225))) (node (node (lf 59926672416805) (lf 138546787516483) (lf 59926672416805) (lf 59926672416805)) (node (lf 1761367) (lf 1134999473396219944) (lf 1761367) (lf 1761367)) (node (lf 69826975162423) (lf 1117010363385823308) (lf 69826975162423) (lf 69826975162423)) (node (lf 819740898585133084) (lf 1130538762238869612) (lf 819740898585133084) (lf 819740898585133084)))) (node (node (node (lf 42334217674757) (lf 92365419733032) (lf 7969885233938512265236) (lf 42334217674757)) (node (lf 135801968418967) (lf 7896071240443822080028) (lf 135801968418967) (lf 135801968418967)) (node (lf 17114587295) (lf 6715425586424339398702) (lf 17114587295) (lf 17114587295)) (node (lf 9445881521099734106302) (lf 138004279394316) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1269787) (lf 107214463893556) (lf 1071986461069115440) (lf 1269787)) (node (lf 8389107757) (lf 9297942726354516951070) (lf 8389107757) (lf 8389107757)) (node (lf 15638257863) (lf 7896071253637961613364) (lf 15638257863) (lf 15638257863)) (node (lf 3457325) (lf 90170355744804) (lf 3457325) (lf 3457325))) (node (node (lf 127005875298439) (lf 6443040803) (lf 127005875298439) (lf 127005875298439)) (node (lf 57730333745223) (lf 9297933724652820332584) (lf 57730333745223) (lf 57730333745223)) (node (lf 62129856913457) (lf 9298276005921082507318) (lf 62129856913457) (lf 62129856913457)) (node (lf 3309933) (lf 1130537660042870852) (lf 3309933) (lf 3309933))) (node (node (lf 1433647) (lf 6641539521041959993372) (lf 1433647) (lf 1433647)) (node (lf 135804250415255) (lf 6641611587432091074604) (lf 135804250415255) (lf 135804250415255)) (node (lf 140204310421687) (lf 1144031961552781398) (lf 140204310421687) (lf 140204310421687)) (node (lf 89620667564060) (lf 738672804676943880) (lf 89620667564060) (lf 89620667564060))))) (node (node (node (node (lf 1204363) (lf 878300893987373086) (lf 972885277557686280) (lf 1204363)) (node (lf 62125695688745) (lf 9150341751067296202780) (lf 62125695688745) (lf 62125695688745)) (node (lf 778333) (lf 7084369473998944649260) (lf 778333) (lf 778333)) (node (lf 141303956300021) (lf 16844423176) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 1946329107) (lf 94568939356204) (lf 747687701318516772) (lf 1946329107)) (node (lf 8120705077) (lf 9150548916650155622428) (lf 8120705077) (lf 8120705077)) (node (lf 1876131) (lf 864786791067549742) (lf 1876131) (lf 1876131)) (node (lf 3449251) (lf 130852286480398) (lf 3449251) (lf 3449251))) (node (node (lf 1581215) (lf 1144013269854871604) (lf 1153049061109858372) (lf 1581215)) (node (lf 4228243487) (lf 9371765731446508404766) (lf 4228243487) (lf 4228243487)) (node (lf 136355080093924) (lf 963869283820683316) (lf 136355080093924) (lf 136355080093924)) (node (lf 3178821) (lf 882796796832153638) (lf 3178821) (lf 3178821))) (node (node (lf 2751766537) (lf 136347495530563) (lf 2751766537) (lf 2751766537)) (node (lf 1827015) (lf 9297969753449839362088) (lf 1827015) (lf 1827015)) (node (lf 13724936103172250681396) (lf 105560633245760) (lf 13724936103172250681396) (lf 13724936103172250681396)) (node (lf 3187075) (lf 140754334302278) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11074183301) (lf 89620801781790) (lf 140753326931976) (lf 11074183301)) (node (lf 8929043885775664726162) (lf 6715398554930970476572) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1728715) (lf 94563100852268) (lf 1728715) (lf 1728715)) (node (lf 1040507) (lf 138001997414408) (lf 1040507) (lf 1040507))) (node (node (lf 5838725143) (lf 810743601377476654) (lf 8707908128071660404772) (lf 5838725143)) (node (lf 1007679) (lf 6715371534432717832222) (lf 1007679) (lf 1007679)) (node (lf 7315693637) (lf 1116988373153185838) (lf 7315693637) (lf 7315693637)) (node (lf 3293455) (lf 1130531059751780372) (lf 3293455) (lf 3293455))) (node (node (lf 88255274414891845003001860) (lf 1116992771199623222) (lf 9076861061328427384936) (lf 88255274414891845003001860)) (node (lf 17248559293) (lf 86867861667870) (lf 17248559293) (lf 17248559293)) (node (lf 68727060930605) (lf 7896071254737473241142) (lf 68727060930605) (lf 68727060930605)) (node (lf 3342675) (lf 108862053597232) (lf 3342675) (lf 3342675))) (node (node (lf 90068884478223274941366282) (lf 7516979267) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14832836757) (lf 9298023796645367906344) (lf 14832836757) (lf 14832836757)) (node (lf 139104664461493) (lf 117655261069384) (lf 139104664461493) (lf 139104664461493)) (node (lf 734173611149213724) (lf 1130534363923857512) (lf 734173611149213724) (lf 734173611149213724)))) (node (node (node (lf 13355901063) (lf 810740302842593320) (lf 140751984590862) (lf 13355901063)) (node (lf 9002857884217955877012) (lf 9297969746852769595420) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1826911) (lf 9298122878036193493036) (lf 1826911) (lf 1826911)) (node (lf 9445872513899808129212) (lf 85222083428364) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 963870386419851398) (lf 95668451278894) (lf 8707908129171172032550) (lf 963870386419851398)) (node (lf 2056363) (lf 9150359766565317345310) (lf 2056363) (lf 2056363)) (node (lf 7449944167) (lf 9372080992216517935150) (lf 7449944167) (lf 7449944167)) (node (lf 3260709) (lf 1130522263792844822) (lf 3260709) (lf 3260709))) (node (node (lf 88859811084653856798556166) (lf 107215269396544) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1630279) (lf 1144001175227334686) (lf 1630279) (lf 1630279)) (node (lf 69826438291503) (lf 963870382258569270) (lf 69826438291503) (lf 69826438291503)) (node (lf 3514795) (lf 891820488761327684) (lf 3514795) (lf 3514795))) (node (node (lf 90673421184014633310388236) (lf 139651063988336) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 65426780905495) (lf 9150548923247225389096) (lf 65426780905495) (lf 65426780905495)) (node (lf 113038991888536552793096246) (lf 136347495694412) (lf 113038991888536552793096246) (lf 113038991888536552793096246)) (node (lf 878307490923020316) (lf 140754334629998) (lf 878307490923020316) (lf 878307490923020316)))) (node (node (node (lf 25840603750411) (lf 1134999476013858856) (lf 1153051256911921172) (lf 25840603750411)) (node (lf 1107989974220161190) (lf 9298023790048298139676) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 193520556818524) (lf 7896017207143898185774) (lf 193520556818524) (lf 193520556818524)) (node (lf 141304359002361) (lf 138005084798988) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 1302683) (lf 963869282075574307) (lf 1108016358136594480) (lf 1302683)) (node (lf 12953559197) (lf 810734799177547806) (lf 12953559197) (lf 12953559197)) (node (lf 16040911015) (lf 9298023803242437673012) (lf 16040911015) (lf 16040911015)) (node (lf 3211569) (lf 891802896575283236) (lf 3211569) (lf 3211569))) (node (node (lf 8486322021408760414342) (lf 136347495497795) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 48933166948361) (lf 783718698971414568) (lf 48933166948361) (lf 48933166948361)) (node (lf 1657386792662171696) (lf 105559559307328) (lf 1657386792662171696) (lf 1657386792662171696)) (node (lf 3375473) (lf 140750642700356) (lf 3375473) (lf 3375473))) (node (node (lf 61026184060943) (lf 7895918118056491204636) (lf 61026184060943) (lf 61026184060943)) (node (lf 9076798002144061571222) (lf 7895990184446622285868) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 140204310192311) (lf 9298276023513268551766) (lf 140204310192311) (lf 140204310192311)) (node (lf 1116978477548462108) (lf 972859988789870600) (lf 1116978477548462108) (lf 1116978477548462108)))))) (node (node (node (node (node (lf 548871) (lf 1144003926019784732) (lf 972867685371379720) (lf 548871)) (node (lf 131403384971431) (lf 9371657643955939688476) (lf 131403384971431) (lf 131403384971431)) (node (lf 53332287348809) (lf 9371729710346070769708) (lf 53332287348809) (lf 53332287348809)) (node (lf 9372058511608756486326) (lf 139646433362016) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1215997190170861578) (lf 783720904101576748) (lf 972859988790083606) (lf 1215997190170861578)) (node (lf 4362526773) (lf 1116978477548503068) (lf 4362526773) (lf 4362526773)) (node (lf 827459) (lf 9371756733043346669614) (lf 827459) (lf 827459)) (node (lf 141304291885248) (lf 90170355646478) (lf 141304291885248) (lf 141304291885248))) (node (node (lf 10478164980977407000588) (lf 98962489499700) (lf 7969885260326791331908) (lf 10478164980977407000588)) (node (lf 12684992669) (lf 9150395795362336374814) (lf 12684992669) (lf 12684992669)) (node (lf 66528037642313) (lf 98963563282484) (lf 66528037642313) (lf 66528037642313)) (node (lf 3359035) (lf 1130531060825522212) (lf 3359035) (lf 3359035))) (node (node (lf 22542605918217) (lf 139651063988296) (lf 22542605918217) (lf 22542605918217)) (node (lf 12101532535098123517960) (lf 9150368779262130241576) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 7986896979) (lf 963875879145537600) (lf 7986896979) (lf 7986896979)) (node (lf 3195253) (lf 1130531063107223622) (lf 3195253) (lf 3195253)))) (node (node (node (lf 1089541) (lf 878307491057238046) (lf 1044943972181000200) (lf 1089541)) (node (lf 62126769446953) (lf 6715389547731715719196) (lf 62126769446953) (lf 62126769446953)) (node (lf 778267) (lf 9150404810258172526636) (lf 778267) (lf 778267)) (node (lf 136905775456473) (lf 85222217662472) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 12147925139) (lf 94564442988588) (lf 972867685371478052) (lf 12147925139)) (node (lf 8120705065) (lf 1134992876326617116) (lf 8120705065) (lf 8120705065)) (node (lf 1990891) (lf 9298023799943902789678) (lf 1990891) (lf 1990891)) (node (lf 3178761) (lf 1130485979774369812) (lf 3178761) (lf 3178761))) (node (node (lf 319523) (lf 107214598111286) (lf 9076770970644182138950) (lf 319523)) (node (lf 12953575583) (lf 864777997390446622) (lf 12953575583) (lf 12953575583)) (node (lf 136355080077480) (lf 1116991671688233012) (lf 136355080077480) (lf 136355080077480)) (node (lf 3162439) (lf 1044926383417786406) (lf 3162439) (lf 3162439))) (node (node (lf 57727649128457) (lf 117654187327555) (lf 57727649128457) (lf 57727649128457)) (node (lf 12470512451469747699730) (lf 819747497601056808) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 136905641320629) (lf 1135012667536048192) (lf 136905641320629) (lf 136905641320629)) (node (lf 3473789) (lf 1071975468972752984) (lf 3473789) (lf 3473789)))) (node (node (node (lf 1006706695) (lf 1116999920575774750) (lf 1062968266563715084) (lf 1006706695)) (node (lf 3557072917) (lf 783712104586002460) (lf 3557072917) (lf 3557072917)) (node (lf 9224371956932425629850) (lf 1135001672419442732) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2072701) (lf 129752774836232) (lf 2072701) (lf 2072701))) (node (node (lf 100615985488019) (lf 878307492130979886) (lf 1044926379994775590) (lf 100615985488019)) (node (lf 1548459) (lf 9150341752166807830558) (lf 1548459) (lf 1548459)) (node (lf 15906709733) (lf 9150548926545760272430) (lf 15906709733) (lf 15906709733)) (node (lf 3473693) (lf 1130538756333289492) (lf 3473693) (lf 3473693))) (node (node (lf 125906229469349) (lf 1144014371850010678) (lf 125906229469349) (lf 125906229469349)) (node (lf 680003) (lf 963857188119035934) (lf 680003) (lf 680003)) (node (lf 139104127639725) (lf 9371810780636921724982) (lf 139104127639725) (lf 139104127639725)) (node (lf 3539287) (lf 138004279394352) (lf 3539287) (lf 3539287))) (node (node (lf 15772016811) (lf 138551552344160) (lf 15772016811) (lf 15772016811)) (node (lf 16443285653) (lf 92366493515816) (lf 16443285653) (lf 16443285653)) (node (lf 69827109511283) (lf 139646433230920) (lf 69827109511283) (lf 69827109511283)) (node (lf 878296495806578716) (lf 140753058881640) (lf 878296495806578716) (lf 878296495806578716)))) (node (node (node (lf 9740205152082650513412) (lf 92369916067880) (lf 8707538824106122330132) (lf 9740205152082650513412)) (node (lf 7986405415) (lf 819740900531290140) (lf 7986405415) (lf 7986405415)) (node (lf 6376054815) (lf 1144008871808598060) (lf 6376054815) (lf 6376054815)) (node (lf 14093884496544902398014) (lf 10402267148) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 5972877321) (lf 1135002771931029550) (lf 140750642249776) (lf 5972877321)) (node (lf 4362575917) (lf 7084333437505344225310) (lf 4362575917) (lf 4362575917)) (node (lf 7449927751) (lf 819754094670823476) (lf 7449927751) (lf 7449927751)) (node (lf 3227943) (lf 1071941933532561430) (lf 3227943) (lf 3227943))) (node (node (lf 127005338443943) (lf 1135012667535679552) (lf 127005338443943) (lf 127005338443943)) (node (lf 12027736550504384708614) (lf 6641602578033813061672) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 17114718439) (lf 100063075106870) (lf 17114718439) (lf 17114718439)) (node (lf 3309923) (lf 1044942876092203076) (lf 3309923) (lf 3309923))) (node (node (lf 130304812884133) (lf 1144050653250650179) (lf 130304812884133) (lf 130304812884133)) (node (lf 119311441748167) (lf 1134999473396383784) (lf 119311441748167) (lf 119311441748167)) (node (lf 140204444672231) (lf 139646433361996) (lf 140204444672231) (lf 140204444672231)) (node (lf 107212853313564) (lf 118753161478152) (lf 107212853313564) (lf 107212853313564))))) (node (node (node (node (lf 1138821) (lf 774708756708950046) (lf 891803990382395400) (lf 1138821)) (node (lf 130854635823274) (lf 6715371533333206204444) (lf 130854635823274) (lf 130854635823274)) (node (lf 8120901719) (lf 810742496027377708) (lf 8120901719) (lf 8120901719)) (node (lf 66528440295513) (lf 1135043453861691504) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 3422740499) (lf 810742501865848876) (lf 7969876227838769135638) (lf 3422740499)) (node (lf 4362526761) (lf 85768350040092) (lf 4362526761) (lf 4362526761)) (node (lf 942147) (lf 7896026214343152943150) (lf 942147) (lf 942147)) (node (lf 3187075) (lf 107762541953038) (lf 3187075) (lf 3187075))) (node (node (lf 990895282651873428) (lf 107214464221236) (lf 9076689904751377694788) (lf 990895282651873428)) (node (lf 4362592311) (lf 819741998432305182) (lf 4362592311) (lf 4362592311)) (node (lf 108807751488355205487820840) (lf 963869282075770932) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3350935) (lf 1130537657895387172) (lf 3350935) (lf 3350935))) (node (node (lf 57727649128487) (lf 6443073603) (lf 57727649128487) (lf 57727649128487)) (node (lf 42336231399437) (lf 7084360464600666636328) (lf 42336231399437) (lf 42336231399437)) (node (lf 9224480056519836713138) (lf 1135012667535753280) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3252619) (lf 1130534361642156102) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4630585349) (lf 86866519416862) (lf 1062968266563715080) (lf 4630585349)) (node (lf 1466419) (lf 7895981168451274506268) (lf 1466419) (lf 1466419)) (node (lf 1810635) (lf 864785691555921964) (lf 1810635) (lf 1810635)) (node (lf 141303956185305) (lf 91269867290632) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 12147925125) (lf 1116987276527599660) (lf 140748494602276) (lf 12147925125)) (node (lf 516157) (lf 1144000075715706908) (lf 516157) (lf 516157)) (node (lf 1990819) (lf 95663954657326) (lf 1990819) (lf 1990819)) (node (lf 3326217) (lf 882790749048438804) (lf 3326217) (lf 3326217))) (node (node (lf 1368227) (lf 100066497658934) (lf 9076861042636729712710) (lf 1368227)) (node (lf 17114325175) (lf 86866519457822) (lf 17114325175) (lf 17114325175)) (node (lf 15906726059) (lf 1135006070466281524) (lf 15906726059) (lf 15906726059)) (node (lf 3342663) (lf 1071947981182058534) (lf 3342663) (lf 3342663))) (node (node (lf 127554691580068) (lf 1117010363385823299) (lf 127554691580068) (lf 127554691580068)) (node (lf 16309215443) (lf 9371765736944066543656) (lf 16309215443) (lf 16309215443)) (node (lf 139104933028069) (lf 9372081002112122585152) (lf 139104933028069) (lf 139104933028069)) (node (lf 3383707) (lf 1130538760896692312) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1543626759) (lf 1144003926154002462) (lf 972868784883023886) (lf 1543626759)) (node (lf 99517816152213) (lf 6715425576528734748700) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510321693) (lf 94565516804140) (lf 6510321693) (lf 6510321693)) (node (lf 14020088513050675216444) (lf 134150821412872) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 118208171532423) (lf 107214061240366) (lf 140748628820006) (lf 118208171532423)) (node (lf 1564843) (lf 6641602572536254922782) (lf 1564843) (lf 1564843)) (node (lf 16443613413) (lf 1116988373153349678) (lf 16443613413) (lf 16443613413)) (node (lf 3408159) (lf 747682760361295894) (lf 3408159) (lf 3408159))) (node (node (lf 8412526040113757855906) (lf 107215269199936) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1728707) (lf 9371909846634584522782) (lf 1728707) (lf 1728707)) (node (lf 130307833233580) (lf 1144014369366540342) (lf 130307833233580) (lf 130307833233580)) (node (lf 3539291) (lf 138004682096688) (lf 3539291) (lf 3539291))) (node (node (lf 59926403964965) (lf 136350381572208) (lf 59926403964965) (lf 59926403964965)) (node (lf 1098997070428668052) (lf 963862685006004264) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 69826975260759) (lf 1144050653250650184) (lf 69826975260759) (lf 69826975260759)) (node (lf 810737553593761820) (lf 1130534364192292972) (lf 810737553593761820) (lf 810737553593761820)))) (node (node (node (lf 42333143932939) (lf 963877533915988008) (lf 972858889278455828) (lf 42333143932939)) (node (lf 65424633159703) (lf 9371765730346996776988) (lf 65424633159703) (lf 65424633159703)) (node (lf 14967038111) (lf 9298276000423524368428) (lf 14967038111) (lf 14967038111)) (node (lf 141304358887647) (lf 118757658394636) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 729109) (lf 1144021519413788718) (lf 1071975465952673840) (lf 729109)) (node (lf 4094074909) (lf 783713203023888414) (lf 4094074909) (lf 4094074909)) (node (lf 6912794663) (lf 9371765743541136310324) (lf 6912794663) (lf 6912794663)) (node (lf 3244331) (lf 140754333909014) (lf 3244331) (lf 3244331))) (node (node (lf 100617059360903) (lf 13086851144) (lf 100617059360903) (lf 100617059360903)) (node (lf 48933166964805) (lf 7895981175048344272936) (lf 48933166964805) (lf 48933166964805)) (node (lf 1144045712696983726) (lf 1116992771199991862) (lf 1144045712696983726) (lf 1144045712696983726)) (node (lf 3260777) (lf 1071964473856475204) (lf 3260777) (lf 3260777))) (node (node (lf 129754989961386) (lf 6198817663272125448220) (lf 129754989961386) (lf 129754989961386)) (node (lf 122610110881943) (lf 1144006672785473576) (lf 122610110881943) (lf 122610110881943)) (node (lf 136905775440055) (lf 117655261151318) (lf 136905775440055) (lf 136905775440055)) (node (lf 89620667432988) (lf 972858889278226440) (lf 89620667432988) (lf 89620667432988))))) (node (node (node (node (lf 1204359) (lf 878297595452440606) (lf 127550328537096) (lf 1204359)) (node (lf 35737416622125) (lf 7895963154052764991516) (lf 35737416622125) (lf 35737416622125)) (node (lf 8120901705) (lf 9150395803058917769260) (lf 8120901705) (lf 8120901705)) (node (lf 8121131113) (lf 10402881544) (lf 8121131113) (lf 8121131113))) (node (node (lf 12013723795) (lf 864785697394393132) (lf 8707908120375079010326) (lf 12013723795)) (node (lf 991287) (lf 1144000075715411996) (lf 991287) (lf 991287)) (node (lf 1925349) (lf 9297978763947629002798) (lf 1925349) (lf 1925349)) (node (lf 3293443) (lf 127553751547918) (lf 3293443) (lf 3293443))) (node (node (lf 999903581552459926) (lf 1135006070465912884) (lf 9076770969544670511172) (lf 999903581552459926)) (node (lf 4228309039) (lf 819742001116659742) (lf 4228309039) (lf 4228309039)) (node (lf 108807751488355205353373736) (lf 1135006070465986612) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3506497) (lf 140754334023716) (lf 3506497) (lf 3506497))) (node (node (lf 3288670245) (lf 13087146060) (lf 3288670245) (lf 3288670245)) (node (lf 12249124504285601153036) (lf 810740298346299432) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 68727597867061) (lf 9150548936441364922432) (lf 68727597867061) (lf 68727597867061)) (node (lf 3375481) (lf 1130538759688732742) (lf 3375481) (lf 3375481)))) (node (node (node (lf 2483200005) (lf 89620801650718) (lf 1062977062656868360) (lf 2483200005)) (node (lf 12148170899) (lf 9297933718055750565916) (lf 12148170899) (lf 12148170899)) (node (lf 1827019) (lf 9150449846254446313516) (lf 1827019) (lf 1827019)) (node (lf 1153058410180968664) (lf 107762541953032) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 3691175955) (lf 1144008871808360492) (lf 7969885242734605287460) (lf 3691175955)) (node (lf 516147) (lf 6346436652957855711262) (lf 516147) (lf 516147)) (node (lf 7852597349) (lf 963865983540887598) (lf 7852597349) (lf 7852597349)) (node (lf 3162383) (lf 972862741596012564) (lf 3162383) (lf 3162383))) (node (node (lf 29140078370853) (lf 100063074869302) (lf 1153051261475323992) (lf 29140078370853)) (node (lf 1581121) (lf 1134993975838048286) (lf 1581121) (lf 1581121)) (node (lf 1941613) (lf 9372080995515052818484) (lf 1941613) (lf 1941613)) (node (lf 3457357) (lf 140754334040102) (lf 3457357) (lf 3457357))) (node (node (lf 15570641060) (lf 1144031961552699459) (lf 15570641060) (lf 15570641060)) (node (lf 16443400389) (lf 864783493874843688) (lf 16443400389) (lf 16443400389)) (node (lf 136905641205941) (lf 138546787221576) (lf 136905641205941) (lf 136905641205941)) (node (lf 3506559) (lf 1062977065811017832) (lf 3506559) (lf 3506559)))) (node (node (node (lf 4764917767) (lf 774711499381112872) (lf 140750642249742) (lf 4764917767)) (node (lf 1098981675319574692) (lf 810733701276532764) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 2072797) (lf 963864884700430380) (lf 2072797) (lf 2072797)) (node (lf 9445872513900345131228) (lf 17181138952) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 963857191810515078) (lf 95668451147822) (lf 7969885243834116915238) (lf 963857191810515078)) (node (lf 1466523) (lf 7895981169550786134046) (lf 1466523) (lf 1466523)) (node (lf 16443547813) (lf 1144009971320356910) (lf 16443547813) (lf 16443547813)) (node (lf 3178789) (lf 1130511268676403222) (lf 3178789) (lf 3178789))) (node (node (lf 1368103) (lf 963875879145463872) (lf 1368103) (lf 1368103)) (node (lf 11953940561512599404548) (lf 1144001175227203614) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1957999) (lf 1116992771199696950) (lf 1957999) (lf 1957999)) (node (lf 3440993) (lf 138005219033136) (lf 3440993) (lf 3440993))) (node (node (lf 59926672416781) (lf 138551552344176) (lf 59926672416781) (lf 59926672416781)) (node (lf 65426915254343) (lf 1144006672785178664) (lf 65426915254343) (lf 65426915254343)) (node (lf 69826975031351) (lf 1135024762163740748) (lf 69826975031351) (lf 69826975031351)) (node (lf 878301993364799516) (lf 140754334613612) (lf 878301993364799516) (lf 878301993364799516)))) (node (node (node (lf 42334217805837) (lf 107213658783784) (lf 1153040261795479572) (lf 42334217805837)) (node (lf 105015642742935) (lf 864776896805077020) (lf 105015642742935) (lf 105015642742935)) (node (lf 1585320401457348696) (lf 7084360467899201519662) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 9445881521099733975230) (lf 129752774836236) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 237595) (lf 98961147199523) (lf 1108015258624950320) (lf 237595)) (node (lf 8389107741) (lf 9371729702649489375262) (lf 8389107741) (lf 8389107741)) (node (lf 15638257831) (lf 864790090944610356) (lf 15638257831) (lf 15638257831)) (node (lf 3359023) (lf 137999715532836) (lf 3359023) (lf 3359023))) (node (node (lf 6715398561535624495238) (lf 13087014984) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 48933166964745) (lf 9371720700947792756776) (lf 48933166964745) (lf 48933166964745)) (node (lf 62129722695729) (lf 9372062982216054931510) (lf 62129722695729) (lf 62129722695729)) (node (lf 3162479) (lf 1107993270875504708) (lf 3162479) (lf 3162479))) (node (node (lf 61026184060971) (lf 6715326497336932417564) (lf 61026184060971) (lf 61026184060971)) (node (lf 135804116066455) (lf 6715398563727063498796) (lf 135804116066455) (lf 135804116066455)) (node (lf 135805995245751) (lf 1117010363386036310) (lf 135805995245751) (lf 135805995245751)) (node (lf 85769423708188) (lf 747680004065902600) (lf 85769423708188) (lf 85769423708188))))) (node (node (node (node (lf 1597579) (lf 819744752982736926) (lf 1044942872669356040) (lf 1597579)) (node (lf 62126769446959) (lf 9297915703657241051164) (lf 62126769446959) (lf 62126769446959)) (node (lf 761939) (lf 819749695282135084) (lf 761939) (lf 761939)) (node (lf 136905775554793) (lf 10401988616) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 29139004465171) (lf 107213927055404) (lf 8560036937906308562980) (lf 29139004465171)) (node (lf 434217) (lf 9298122869240100470812) (lf 434217) (lf 434217)) (node (lf 1925351) (lf 7896071250339426730030) (lf 1925351) (lf 1925351)) (node (lf 3482023) (lf 138004682096654) (lf 3482023) (lf 3482023))) (node (node (lf 1581213) (lf 864791188308672547) (lf 9076861041537218084932) (lf 1581213)) (node (lf 8523341871) (lf 864777994706092062) (lf 8523341871) (lf 8523341871)) (node (lf 1117020816129425576) (lf 9150548929844295155764) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3195205) (lf 1130511269750145062) (lf 3195205) (lf 3195205))) (node (node (lf 7046766629) (lf 138546787221571) (lf 7046766629) (lf 7046766629)) (node (lf 1958087) (lf 9371756729744811786280) (lf 1958087) (lf 1958087)) (node (lf 13724918087124272316468) (lf 1116998268757999680) (lf 13724918087124272316468) (lf 13724918087124272316468)) (node (lf 3219847) (lf 1044953871208480856) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221666949) (lf 86868935335966) (lf 140753461166088) (lf 13221666949)) (node (lf 1482805) (lf 7084333436405832597532) (lf 1482805) (lf 1482805)) (node (lf 2056403) (lf 963864884029227052) (lf 2056403) (lf 2056403)) (node (lf 2072827) (lf 118757658394632) (lf 2072827) (lf 2072827))) (node (node (lf 5838921751) (lf 819750793317302307) (lf 9076861023945032040484) (lf 5838921751)) (node (lf 417835) (lf 7084306415907579953182) (lf 417835) (lf 417835)) (node (lf 7315693605) (lf 1135002771931103278) (lf 7315693605) (lf 7315693605)) (node (lf 3326223) (lf 1062934734143586324) (lf 3326223) (lf 3326223))) (node (node (lf 99517413531813) (lf 1116999922186387510) (lf 1153051262549065832) (lf 99517413531813)) (node (lf 140750441922748) (lf 86868935409694) (lf 140750441922748) (lf 140750441922748)) (node (lf 62129722466349) (lf 864791190456238134) (lf 62129722466349) (lf 62129722466349)) (node (lf 3359063) (lf 138001997414448) (lf 3359063) (lf 3359063))) (node (node (lf 11745468587) (lf 13087146080) (lf 11745468587) (lf 11745468587)) (node (lf 16443449541) (lf 9371810772940340330536) (lf 16443449541) (lf 16443449541)) (node (lf 16980549813) (lf 1117010363385823304) (lf 16980549813) (lf 16980549813)) (node (lf 711654507528044572) (lf 1099005862830047336) (lf 711654507528044572) (lf 711654507528044572)))) (node (node (node (lf 13356032135) (lf 819747494782369827) (lf 1062977062656868366) (lf 13356032135)) (node (lf 1098981675319459988) (lf 9371756723147742019612) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 6510338135) (lf 9371909854331165917228) (lf 6510338135) (lf 6510338135)) (node (lf 9335178535360133824700) (lf 85222217662476) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1543675913) (lf 107214061568046) (lf 9076861025044543668262) (lf 1543675913)) (node (lf 2056347) (lf 9297933719155262193694) (lf 2056347) (lf 2056347)) (node (lf 7986815079) (lf 7084369478396991160372) (lf 7986815079) (lf 7986815079)) (node (lf 3309861) (lf 1044920335768289302) (lf 3309861) (lf 3309861))) (node (node (lf 88859811120682653817520134) (lf 105560633008192) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12027736550504451858498) (lf 9298275992726942973982) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 13503521126143666995246) (lf 963870383332311094) (lf 13503521126143666995246) (lf 13503521126143666995246)) (node (lf 3539297) (lf 1130512371275055172) (lf 3539297) (lf 3539297))) (node (node (lf 90673421238059478307651596) (lf 1135043456478969976) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 103367511432038939215151174) (lf 9298122875837170237480) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 113039213249465437307715638) (lf 138546787385420) (lf 113039213249465437307715638) (lf 113039213249465437307715638)) (node (lf 85766739353628) (lf 1130538762775740532) (lf 85766739353628) (lf 85766739353628)))) (node (node (node (lf 25840603750407) (lf 1134999473396146216) (lf 7969732112650693017622) (lf 25840603750407)) (node (lf 1107989974220161174) (lf 9371810766343270563868) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 193520556818520) (lf 810743596881182766) (lf 193520556818520) (lf 193520556818520)) (node (lf 141304359002305) (lf 135250333057036) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 1269907) (lf 963869287243235380) (lf 140753461166128) (lf 1269907)) (node (lf 16980123837) (lf 810734799445983262) (lf 16980123837) (lf 16980123837)) (node (lf 16577781959) (lf 9371810779537410097204) (lf 16577781959) (lf 16577781959)) (node (lf 3244337) (lf 1130512369127571492) (lf 3244337) (lf 3244337))) (node (node (lf 8486322024707295297670) (lf 136352529055816) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729259970569) (lf 783718699239850024) (lf 57729259970569) (lf 57729259970569)) (node (lf 1657386792662138928) (lf 105560633049152) (lf 1657386792662138928) (lf 1657386792662138928)) (node (lf 3408241) (lf 140754334285892) (lf 3408241) (lf 3408241))) (node (node (lf 61026049810447) (lf 711654509474201628) (lf 61026049810447) (lf 61026049810447)) (node (lf 9076770979996205891734) (lf 783720899605282860) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 135805189939383) (lf 9372062999808240975958) (lf 135805189939383) (lf 135805189939383)) (node (lf 1116999920441557020) (lf 1062931982679457800) (lf 1116999920441557020) (lf 1116999920441557020)))))))
set_option maxRecDepth 524288 in
private def p39070 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x111a94ec34b00ba0fdc1b647958322012c276860d0f29477e23091dea537021435bc79d0d6d15160eb84bd072615123bdc55f0dda1c3c3bd529988e245b2383c7af0e0e0b02932c127031a499294bc5890c0146460979190a52b492c0424795a44616142ee87950dd90f4e2f88280879f0f3c21683d2a5170164945529385f607a2948c363251f021435d872aa51b09940af4793890e121424183dd0d5a09a439687930bb94a2e93087272447049c91145458a521512944c4f50dc14a1e25184a500491c9e393872ca50b13ac1b1528388d6111a940c34106a947461a584f323a149fe2738362a4fb01341b1527b8bc212c293cc04d24c11e5638787948ec71e7c3b184928bbf13ac1a186ad07ba1cb42ef87938ea21e4a0bec12f02f949de2ee87850f1b1e743c65275824e012c911c4ed244549ce295854ea4e30d040178354a4df1b14367526d838e0b82935c02f080149a609384ef02bd499e0159210a4cb07e40ae52638e5a1c9c0ae5261868613ac1eb8364a4bf0ea4201525da3261ca238fc79f0e3d1c9e3a886ea8e3b1c9c38e522989f219b4914925b894e15ba1f7c4b50a250fa61f783e9088d495692a8512a4b3144c92bc36324ab480c3b5525383f60572200c34109820d521b0c34306c10ffe1ff8435080149461d483fca49f162426a84b08e3f1c7c1aa46ad89d60f741b242838ea21ab2140c281059a0a0a926c4c90c5a148a8fec12523f9492e37386bb8f1e1aea924c011001a0352923c00d01ad097e2f485eb01b1096e12f82c504b5491607c863d08c20c8433391550225464602f9190a33f0ccc8cf52438996147206ec43108560cbc33b40d981ba005c06c51d38bd6474a920c2ab054a33ea2aac093016115462aa84970aa148fe3d386f58f061bd291ec4e10a2548ee26c8154a47309e40d752378b12170a91ac32b04f548ce04980d6a463125424b856e8ee71c3c3b947278f3a1c9c1b1413b824a00cc0ec813a8b1b02b412c423da2ee0b842c6823c8f330b043cc87a0a45f04bc0bfc50102fd48b619291aaa4571ee4386c2c10e361c32381c7b30f361c0a914c4f90cda180a913c6030c0209e41fd46718ce20c942b743ab8756163a3c3c79f0f0d489609881c1004948460269210a447099c0af5221803212c290fc4ef06c70d0c1b1521d868601641b246dd8dba1e2e3bc878aa43708d4170521985920b6c0f45217825e13f425852158dc61a9a36cc0670db21e7c35446ff8f1e1bfa909c6e30ed548461a18363241f019c393879d0d4d48360df82089d8b091c762458b8962190c2c58446a41713c428f47a3852e0aa469c47998f5e1c1a34dc7a30d361d5423d469d8d3a1e62904c2eb0c99481e226864a86a70d041a9520586860d7a901c79d0e4d48061338ba2a3ff049409d464d8c761932325c63b0c9547f612384bb006e04f28fdc5bf0cb547e623a83350cf147ae8f5847aa3ef190423685fd0ced45a615e82af22d147d607c83190176044a8e4c311239147ce2dd85a9096147c631e85c90cc547be17a85430ca147b623e91eb867247a63ad875d0e2d479e31f84570b62197a8aec4510a7645728f2c3290cf1478e1f186938e861b4232ec63f0cb619742c484cf09611a4600586930d21478632085e10cee10d42c751df88fa19a48eec7ad0ea51b063cd86c0a3b70ccc33d51d9899a06ac29051d78aea137428a51d5897604ea370c34b0dc1474e1978674a3a30fc41b651cf8772111a8e6c23b05c1472e11a827ca3930bac19c467b8c8219ea382c7790e09471e1a4812d008200928e2c55f0ed61dde3ce8776a3873a7c74e8446a38346f43b651bf89b201041ad47238ea21c8a8dec79f0db146ee2c486048dc30fcc1b64095812a0b8234cc6990dc101b6080806ca30b46141aa51a788aa113c63246cda34e1b328dcc557041d1a9636686a5236f1d4c23e51b589a6153a8d9c39f041d46c6320817f09fa140433d51af8a0205f28d6c12f02fd025e04b80d4a35706fc10751a98ada083a8d3c7af0ea5029605580a5004946960a081e8a347129c2e151a1a31a11f28cfc64108e215b433c519d825e140c0bf519b8d0219f46d051998e421ad63c786b4a32f19fc3408de8a32b18fc32e51938f3e1c7a8c8c50302f91cfe3d7873ea31f1b143aa46f38f4a1bca8c6d15b0ea91d163ae87448e871a743a1518b8e461d4436f518985f645d28c3c1bf22dd19d63208674a30b1c7c3cf876ca307165c178864ea30314ac2a6517f837e082a293c4f30a39149629284950a4d45f635087a88f0314dc8ba469f8d3e1e028b5c2f322d545ee3d687a0a2e70bbc8b95179850a0b541095177826204cc1705175837e07ba2bfc5090afd1c6631d8718a2e718ec22a85970c9d45c638986c58f4a1b128b7c13f060207a28b6c34d069e111a3bfc77f0b0145ae22a91698a7a19428b3c23522cb06fc18082e0a2c703dc22a81088ec3456c389471988aa193a371c79d0dc51a8e35187188d1f1a3c3b084928df71e0c37d46f78f5e1bda8b0c3a90799457e0d48580a2bb15f4328877f8efe456e3d287a2a2b31c448abc7af0d9945563db86d38eba1b4a3d6c7af0f59454e162827ca2a30c0c12b514f860207aa8a6c33922971eb43d787108d431a84364514981ee113c1748108890303e42318313022511fe240841d08fd451e29a82db088d) (ReplayFast.packedGroup 6 0x19a1aac355237e447a1aac6a923260fac81d904d00524a6c1aa913ca52b1dcc03343eba52a0fac84c5295a09a4a6c89e903b06f244bc1c0913522821b8428190df20c2012c1008069252a4d0a1f5d29b227a40ec1c0913506fe447c06f931887cf0e641f583e7088d4d0e10092fca68300bc908530d83564c32929c4e924a54a6e830929b20994cee124933aa67f1324314851ca53740ec87b914103fa011c994802900d24a6c99ed03b00ce03c407280eb226a426483d9289078244bc1b9911ea65b13a4014932ca677130c09e533986e60d8a99bc0f120754cd60149210a66708d413f5331a0f603ac81d532f81d641ea996c20100ce4cae90a815ca65340ec0d190f6a5374a6c353532780b64c32992c0e520754c8e281817a8d631a34358807aa59f014496753218066074c8ff531f87aa0d9a98ec05504ca4ad298dc3c320f54c661e0907aa6034c043b65317846a0cac13f5315860245d2989c4cd02a14c468de876d0a214a0e1d49282a61f13c428e530d89ee1334985c17d02f6054c8b38150a61313640a95307859e07ba982c4d902a14c0e23583f8a60346f409e52ff80764a0297ec4e3032a057297dc32d04fd0ed61de83b4a55b015c95651bb8a0209e48dd52f98222048297bc323067d4bd623d87010ea94a3e029927f03fa4a3a979c23504a91dbe2ee87490edd4bc61e38256a5df08ec1d54089838e12c2043c2f904ad00160448005010d4bb60fe855ea4b3138425c9258a5d711cc08b52e5882a4b92974c5b907914b9e05a8690a33312f4034803503ae01ec8cc8352a5cb102c6fb52e389e2131c28f52e1865e0b8296fc6c522914a3602a928ca5bb162430e92b28ecb14ac3b252db897218640af52d9814e026296bc4b70c2e144a96ad2b50e4e0d92969c473065a045a968c1f902b9457627781f922b9002e0058084a59f01a48b5c1f922d54b363b5850ea52f4a540ad525d89e6187c94b400b8d76002a28bd25d06c9145628b84830a294b2e3b5850ca58311d408b4eff9dfa3bfc2235179865645e201cd265097200e495ec76d255f464c94052aba2ae044a94fc05103f2138c0ae526589721442931c4fb06d9493e90f924b8e4e49a28a9d153067d489e1488ce6a2d345a490f51fb896e185c28b51f189a20d6a8f7c51b23ab189c316858f096146c690f84ef03f245a28c1d15b0e9545ae042924b02b945a639786ed02b9427e8b490a90316427a8b4c193034a42728aed29502c1451e281836c8f5f140491347a58c7645723cfc4b5253d1e7627192bc8f37139c93145df80ae177a3c9c0570f251e5609791b08f2319148a3478f80b64b023c1c375255d1de602392aa8ed3099c3ca45458ae615123b3c04b24c91d961a4924e8d5b0d0c356475d824a47523adc63b23dd1d4622691688e9f18fc8fd474d88ca47c2084c0f70211045607c81148273049409c413d824a04f2085c0f70215043607b810c820b03dc082410781ee041a1abc34106ad044e07c811282c3049c0b0415b824e056a1b2c34306c90576093815c8ccb18f4332466b8c7a19aa333c63d0ccd198e31e86628e9718ec8b5471b8c76460a327c63b0c9d0d9e1a183668ca318ec32846698c7a19a236ac71b0da91b2e38d86ca8e131d7438447398eba1d6a387c75d0e7108ce38782328d7f1c3c35f46af8e1e1aba34bc7510d2d1cb63a8872c8d7b1d4435e47378f061cda399c7830e651cc63cd87308e031e9438046958f4a1a5239ac7a50e691c2e3d7870a8e931de43c841bd8f1e06f2359c79f0d651a363ce868c89271da4249473d8ece124a39dc765092510a63a784288e171d2421447098e9a10a2380c74b08510e9e39e83a68ddf1cec1d342c18e160b0234ac709058108ce3808232837b1bbc0de400b8d2a002a346c68d00151a5e34b800aa543129c2a6527f80a649fa934c05924d149e61bb9278a47704b491d43ab8c860eaa09dc4bf0275487e02c921ea3fb067c8fe51e58c824792370c05d0dc1476627b91d8813303fc04c458f8c86163a0e4c131039119ce32086728cef190433b46798c8219e20bdc12f02f505e60978178821f03ec0874155825a05520a9c12d02a5053e096814e82a304b40a84177825e05da29ac6450a69196e31f865a8cb318fc32c46578c7e195a1b6c34b06d9045e07e81168cbf18fc32f471985ee1c621adc34906b546be02d91aea53b11c4950525589fe4a728fbc32f23ed47e632091f8a33b017c8ce51bf869246fa909c2d5059e09f21afc4e1068649541af41f38d1216c4343415f89c6049c909815e83db07b416381f2a59315c428652c780d20212962c52b0a95459e19591668d931b24160875d0e154b0604992c08ddb1c3c376529f834a4a7a946c19325194b0e1ea80daa58309e406d52b389f24aca95fc46d23b54af60c986112446484e9098512a35f04bc13c91aea577495c28851bb8c4246ea95cc43d08054ade23583fc86ab0d0425c8354a55b0d0c956471f8eda0d0425c871ea56b049c0af528d824e138c9465263824e49fc1009262a56719b4300417f80b604bc13c817ea56313841b152af896e185491e52ad87b20d92929c12724a54aae2719264a55312e426e85750a214a9e2709256a54b14b42235185868200bc8c247738d5e1dcc28852a38ee61aba950c56d23b54a7e2bb8510a513017494443b5876a)) (q (ReplayFast.packedGroup 6 0x399a028c2c905b607bc0288f491cce226c9f5cef503b203fc080889d07263ce41a493ef0049226e7338f4901fe040409691c7004a3ce41a583931e7a25bc0c1c3731c65014616482db03de03fc168810111364fac104818327ea04b48e3802506964fdc7318e5b1cd239ac02891b106e6386a9fbc1d727f2222a9fac2d105920b6c0f7889b04124fac07f810127ee075c9fa888b004a0d249fcc89d07263c740fc8e8ea7ef398c72d8e6103f2075444553f585a20b2416d81ef113608249f593f503ae127444e839306b622ac2bb8f66a7eb075c44584ab094a1274455856f043e225c44e835b0a3a0e4c3408f7a8307226c07f81010306075c445821d115a22ac01253f181fe04049f841838302398c0c1818f1cc24c4c73953f3a42a019a9f8c151025a126c012489d81fe040444e889f00494fb69f68183033238ba9f6cef1031a38aa9f5c2c905b607bc44d80ff02024fac01293ed1ed64fbe24e835aa7db3cac0968f09030639dc88f86d70dc64fb41cf8f88a7db13bc02c93eca7d70b2416d81ef11363cac73b834906963dac7c4803509de01649f58f0903a613140c191ff0dae1b8c9f6d2d11d354fae795834b1f1213bc1a48f6b006a126c0a881811c8e4f9e1b99210a62314140da489b81fe0404097802506920d2c24d93111cee3dac7c4803511363c240a881810356391c7db837f27cb1384908489b893613f40e9889b1f6e4f8c0c08520a7c70d247b584c5006a0d2c7c48e4706e64f9244dc34b1f120d247b5837111354c461a4834b257a075425f889f27c639a4735803b27ce39cc2bb84e106e2066c988875ca7cf10cc0ea889f27c613f416488ad0a764f9c74053e981e239ba9f1c1d5069213f4164843307264f8c7b388ad0a763dec9f3c8b3267e197a9f2c04d0db14f8e0ea857711594af624d834b06924af40eb889f07263be47ae8151035638dc7b3837911354af67348e6b1cc212f40a881810356386c739802f06fe15dc27092bd0a21222e07f81011116221c01253e183aa398201cc10101fe471c734803d1c3639741bf80388e9f115c182874ea7bf01dc08553dd869e0d2c1fd53db89a2133c1e453d98c8a14c62988446a7af04c40978208a7ab113c9ab53d3815e4f462dc83cea79f03240678024a79b118431e80f7089e1c029e5c16b03614f260e2820ea78f16ac2de84b0a78b118499491dd08f54f0e22f84611b354ca618d9328a783463c23e53bf822a078e366847a83bb078c15881dca77b1eb49cc855707494ae623592b907494eee2e280b324894ee6230846316594ede185865aa76b086487ac55921e94e2622d9388a76715b410653b1866608462f4846d0ced083610882cf04194ebe2f4929c8eb7112c34d875aa75b058c14053ab8656058c9d4d21304154e9e2668154a297452c33353a5826a076a0bcc50102f14e8e226871aa7430bfc8ca539f843206ec29f807703bd4e7692a914704f94e6e2ac9399864211a4334535d81364d7292dc4a124b54e5e2288650a17f06ec85f53958c7a172c118922b0ccd4e4e38386f103b54e4602d8176a71f17ac33b538d8ab21992994c46126514e2e0dd821903bd4e261859194a70f11443ad5385899e49ca9c1c38d00d94e060b79234a6ff1a5c39e536988ca4da23a2c3150ccd0f8e3a283e2a6fb06fc2b68333041d4dee09f8254a6f315643345377827e06b29bac23504b14dce0598280a65f11a499753718ec21942387c70f07291c0e3818666a6df13f40bc536d8f5a19a20c3c187218d4dae0b78208a6d31724333536783d24d9626981528eff1dfc325536385ee115429b8650a6c304fc12b535f87520fea9aec59104b14d6e29e874b247e076a9acd15502294d5e0508108a6ab09749a9c2d503d54d4616781eaa69f108c1cb534d84ae46fc1e4534b8a862ab29a3d17b0c9d4cf6192820e87670ecc22353318bae199a997c31b2653172c3335327848a1c1a98dc2310e0d4bfe27b8178a5ab0e5c39b86c68e8b1d143db470f8e1e1ea2933c3510729462e0f491438386152a89ec3c9210700fc8f8500f8166171413f4ffb95b601dc5004ff782c608220a7c4cd029d0156841805500b2015c7fb4055a106403c02a8ffaa1070124025804d2105447e2629320a1ef065c99050df89923f4a830c03b2676462c200504d89de057236cc6d9264140ee01686d925353f4e27886290a3d0fae1ea826125a90d5699483eb2076418402390f7223e00bc03386a724063f4c86f8355073e41321f5d0f7223e0d5481d837307d544d6034815b225f02040608690a1ef499c99850bf8e0e1bc40ef507b80560df49404139848e04e2826d21f225d3f4e81d90f703463f4c85f802d20f644f48308047267a1aa48de933b228603c4075931b22693f5626292fe9fa740ec83d913d1faa3f4c0d5904d264e00f4997533782f6459c0be5325807a135c1298152a0f741ec992912ea4cf0f049a3507ba07643dc0d3837909c24cdc89a926720f6447a933c4e120760de487b81a7268141ee81d83c124ce41ea992c39f06a94a6e25d9320a2834abc354509989c20de401684bb25294136992909887d70e7c8974355a53644f48a0932907d60d5485f904d21ee4d2625d84dd0aea4c4499053198052011c033435586aa40ec98c804720c14d1e99b9134a68b0fcc8a3531987d640ec82680292652) (q (ReplayFast.packedGroup 6 0x399c7a48051004e0b2416d81ef1c663bd41c984bd05b60b4416b819d02762db436f81b7035a1c8c27b835306e60df479e8f410dc247448d9827f2359018e44586de807300e40318e4686af069c9f24063807201441ab8f6b004e39dc0318f09007a08b2031c199223e1b7c14180631f1201341b9806680c7066488f86df05061b5c35b806326323a6a031c063073e3f3474d872180d207f40424357807e391c116c0eb1d7d00e611680511c36075c0138039097a0e4c70f806900f61ad439083568073014401c822d1c36075c01388911c6e049401f8857073e38ec1a188df1c3e01a43b948df80a6387a42bc4bf21ed1dce75b8e2288031324316851c845b00e41168401073e39aa200c22d007201440138e5b11be39cc27881a308020dcc1bb8e691cde490c3178e808803009c46f8e73009a019c35486a7232646f43718773080206ac73184ef25a11dce73084bf0ee5100601380ff0202471c01e8e691cba12f483d84011cde493473d4773a7c247fc730422d8072014401382c905b607bc11688570ee63a5c46fc04d0aee12d40d3837909c24a523b9c04d0686075c01380690ee6237c7b38041007e3c1475d8125033204ec75bc6d70db61a3435a809d00f1237e1b991988ee715dc25a81a706f213843b9931890af0e7c0eb8f850aee237c01f885691bf4af47ae47cda42a4c62116c22d033212fc99086df050600e40288027073e1f3436c9319009a3a4a3e6c2c911be13c40eb82db03de1f341b98eb71ee600fc0758ec29d6f10cc164865f026a0b5c12b824927da303a3e6c199097e4c8436f8723004e3adc3e68f158c5e3e623e6d2430f9a3d7275bc43308823e041be8fd31eb9237e27884c90a3a4cfc31680f11f6108b60eb805105920b6c0f780ff020208b478a81ad238e00f4266814527ea3adc1c988de9d6f0b242198c0f1d6e465431482a318a13ade07d8a2d181e028460782d105ae3abc75b8c510b860a342c4827d183d3ade3168c3d06fa3ada9fac43308820f429f6cc150a7630627e9c03f07993c5611681d700720b2416d81ef27ea4fb49fc84c91fa63c529fcc2c90866197c5ba8b730a762db29fac03900a20b2416d81ef01fe04048e3803d099a053c0eb82c905ae068c9fc422d83ae00e402882c905b607bc07f82d70202068c9fa822d238e00f4266814f27f309645b68fd307263dea9fac1ab00a208b674380690346075c01393f50d521acc03d8393045946661c991988eeb1dd4391835280730b6c168820f00714fde8de86fc912338dc0208e2a90af03ac759422d9df200fc0758ea8807300e411688911c560b2416d81ef00a2215c2b993e116e606dc9fa86ab0dfe499474353bf88c64efa9fac027088a10ec219844127ea019c026804901e23bfc76592891e014fd607580f101ca3aa47808ecb007e4a2477c83731df92246715818127da069c0bd84f71e0908b601c822d03024fb40cc819b02f613dc721422d91220b2416d81ef00a200e442b93e10ae604ec36d86ff045a0cdc9f5c0fb01fa0482448c2c905b607bc028803910ae4f84219843b088a11043c880271cc2386c25f819923fe1b5c37188911cc6012c92948918a5215cc73084bf004e06648ff91bd0eda1b5c0928013002a0b2416b93eb1ce613dc8d688911cd20d049fa868f0b0612c42648e7b04ae092460a53f589ca139c73f8e6b23a24fa2448ce61024a004c00a82c905ae00fc2658e5d04aa12c4123858311222fd434784e50aba39fc2fa8c1aa7d71374288837f06f20e047348e6b1cde00fc9a28e5d01be397a932c1fd0455215e9f08f0b1c9649940928e79004e03ec07e81990276215c5b28a09156e1b7c9f58ec1007e3dbc1c98b6ca7d739e474e806900fe027434b5265897e39e40c0813b0dbe1c8c932803f1c964f8e0758ec0a4cb39e40138f6f0f9b0e4c1ab403980a20b2416d81ef01fe03ec08091c7007a00e47b78e791c963b041c981d7145a1f340a280a1181d1f365b6818d034e3cbc7dd877b89ee05ea01cc10101fe471c02882c905b607bc29485730f9a499470d877b1cc605ec26d84f71ce6069c01c477b831a1dea932c57303ae499495ec393189d49960eb8e3711363c740bd850309ee3d747b38379034e2daa44dc1fb031a2d923e6c03d020203fc8e380270f9a226c71b88df81d63aba44ec3f104fd226e1c984bd0a8a1dd4445c72306ad1f360c085730a52386c3bd8e63035639cc26e80388ef707ec274804b0ef60572028c2c905b607bc07f82d1020201449f1812d026a471c9f8889b004a222c3e681d7257a39e4731820b0ae607ec46f47cd86960b6c07d82d11cee3f347b58f89113a082c79581fb11a201dc3e6489d89ce00d40c081ab1c8e3edc1b9804d00ce15d4951926491170b2416d81ef27c6226c02882d1113a3f349f5820f11154fae0fe8e9a913b0b2416d81ef020203fc9f1812d004a226c09a805105a24af4105889d27e94f8e02882c905b607bc16893eb041e4f8407f810111164fd444e8fcd1e1207ec795812f004a128c0bd818127c5227644e839301fe04049fc8025093a22ac1ad93f6a7f30d2445693f78ae63dba9fac88b01fe040473b8e790ae607ec731812f115a00929f0d3f527c239da9fac1d303ae3c229f7d3ef03fa07e479753ef888a10ec21984411d1607ec8e153eb85920b6c0f78f4927d6) (ReplayFast.packedGroup 6 0x1e62ba81a705920b5c8f8803f077e097403c8ea91d06027e0e9929b27ee499203cc57505b60b4410780fb00f2074c74381fd148e01dc0508c7a80f315d401481a70c161acc8de8f511d0e01a402381fd00f222144448bf5013e1a42305c6fd01be49941158e85268a4fba25ec1a7088a10ec21984411dfe3d747c68f8103a612ec94d91f1007e15d426e86db237a3acc1df86ff0eda3e4411580df0a1e182c0fa81fb1db23e540bf8f2083370d5c0138e1b1c9638ac2ba81d303364a6c36d86ff24ca387a1abc049004e0b6c07f82d10202471c1ab8e1b1c9638dc2ba83711c76387c10781fd097a06040c793231c5d12f608080ff025a0d2c01280fb170a291c0a08c0100ee32ea1abc10101fe471c0968027034e0dfc1bc8f6f1eba15d41a58025007a3abc7b782db01f60b441078e8f03fa2e14523814501423202024c0270c2a1dcc0d3928f06ae00a48a0804927ca1c7a024d1410ee6009c30a928f06ae040407f91c7025a0d2c012803d034e0b6c16891b300921a9c14186e30ee212f46588e9d0ef23cbc28186e11d8132c62ba92a9196207f47474ec19d82037c77344bd9f4e4aa47b1404980524c640338e95009212f4742471f8052040407f91c7034e3e347ae871f255145063b980270c2a4a3c1ab8029020203fc8e381a7242a3ab425c839f1d26450498c52158ee6009c30a928f242a0d5e08080ff238e009c7378e69249a0d5c73c524d820203fc8e38e69005e12e401381a70aea1374954924d0ed639ac901927c86af00bc1ab528f804e1dcc94a8575251e398473c802d06af0e7c1ab8e6aa5471c74734528f804e4a542ba8773034e00a49478027034e111421d843308820e7c785903b008e470a94ac7730c2a4a5416482db03d203ec5428c4300ee36ca94ac027034e39bc73084bb005a493473584e1009a4aea926c027034e0e7c73c84dd0a224a8c926528fa7ca069c222843b0866110477f903b008e3a4a944c025007a0f2a926c06700924932943ce5d01be493625e8e5ea42b00a41ab50999cc239ac02690988ee71dcc72580270aea392c16d82d11c3e083c0fe8cb0a0f701a49474773804e069401c8e570ee638dc70d839f1c7613847b9907b1ca547561ea80d6a0f714ac46f860b1c9e133c329854a9ee714ac27c866d0ade387c0fa806900a64a4246fc8df24b13d460cd929a8ee7386c013803905b603fc1648101238e07a4715819b2692392c38ec52b09a2153a30ac02700720b6c07f82c902021c740788e1b1c6e13448e381e91c56066c94d9349237a392c3b6852b0ee618547278e570ca615323b9c10101fe471c715819b097648f43b94ead873e3d722aac03f0aa91c7601386190e39222e02683648e3b12e40d2871d0a261db48c980f11c3600d4940471d89ba138438e80f10ee70e7c71d471d81e2392a34cc52b242d009e7b980268c1f47c479c418389be183c289402783063d1401381a91c65009e0c18f450e3a1a647a0803905b60b240138e3306fe0de479c8f3d008200fc0f48ead0ee61c9624f854e897b03fc07e83f301ad009e0c18f450e3a222c0138f411c661c9425e8066911712e425d8f3900823bd225ec6a9237a464c01392811e72010425e8ef490cf05240f44725809a012c0248f3d1e323b4c28186e08d331c7401381831e8a00e425984d109a6133c79c8ef51ea2219c719837f25021c9434c933a90cf3bd40d08e328e3b040407f8867004a0d2c79e81831e8a00e48f88f3906e238cc02684e10972399c01a871d2501219e01c91f11e72060c7a2886706fe38ca433cf45025a3bd40978f19031206c443344bd827a0f041df8ead049a3d420c1c10101fe12f483d80251f9a00e4445834b1e7a0d2479c84a9098e0b6c16482d108660b5c44884010c5e189c32d8f550a9a07a48ec81831e3209f48e8c267124d3a062008e80a0f712f47e6907b007143de2d8865aa0f704bc78c812d1dea0b2416d81e90956131c168843305ae153428e85b11ea2196c311827d04ae3d54124826711e13f3607f8101250d3ec61be86a90d4e464c901926b24f23d4430f8f549f3318a41e444bd9c6612f401c8181098e148427b81911e313dce0788e32897b12f4445ce3301e23d0225ec4bd1e72009c44584db09ea3cf49f38e32911700e44458891898e147225ec039098e010401f8ef51c66067425e889111161472761c52b23aa147275bc2c90866490c20085511d0318bc32d48919d5a38cc07e84db09ee13d478c8f3d0096037c76984bf07aa492413092690dd61cb41b3485784ce2e3225fc0ff01fa035a1a9c5b10799014626385208073014401c83531e72010477a8e33033a0b2416d81ef00a200e47a48e6706a63ce425e8041007e3ab401388571e8a3bd409d86df050638cc25f87731e7a01341bc80668ee71b843b944bf9e8a3bd409d91bd0eda1b5c37181d9097e38cc21d82d109b622441bc8f3d073e140c27f8f4d1e3206c47aa867b0ae2012c95a8b770b96143a448cef503b238cc07f80fd16d6037c9e580d51da5215e0208ef51e92399c09d86d70dc600fc7568e3301fa215c4488f3d09ee3c6493480df04c249247694891a486222e3178f5890af4a243b9c0df1da512f601f8ead0ee638ca1a9c0391cce3d24028835303b212f477a477381da3d021a9c03900a20d4c25ec03d1c6603ac75643538072)))) (q (q (ReplayFast.packedGroup 6 0x9c70d80511c7e038c02d8e27068601a4022800d01fe0b2407d82d7010a1ae4394872b0d22023471183c101620f0c0b98e4323b2095a395c033006a38ac8df8e368e530d742458125252238ac8df91d90336390a0b9c35d09c2066c94840e386ba386c0348e33004e011407e8e2f00c207e4277915d010a098435d80d90e564c7a028c027113638bc02d8e2707b2101421d844106ba0fec70d8e3305b60b240b981f503fa392c02881ef1c8e075c61f841318ad0146013805b1c3638cc16d82c900a2038c72181ab03d238ac0e98cac81c70604295805b1c4e0f64022801b06ea13841b087290e5a46f43b88f510f0638ac72784d3242e162430c8e530f26144a028c4fd0a5615bc02d8e2707b2011400d82d708824dbc02883610e5246f40718e23170a390c7a88e2b09a64c9490b85f50b1d2e1629582d105ae131c97192170bca09fa028c37500a105ce013889b1c5e016c71383d9080a10ec220835d07f6386c0348045170a05940b781731962021435d872b06ce1384028c0511c8532c61ec8e1b1c660b6c16480fd03de391c0eb8c2101762b5a656c71d1c6e0dbc71383d9080a10ec220835d07f630fa5c2c02700b6389c1ec8405087611041ae83fb170a390c1ba8cac970b03ec202843b08820d74013805b07f6389c1ec8a431c360b6c16491d9196e07a403b8bfc913738cc0c580271c6613bc70d8069008a45aa444c5e907f121be73981d31e090d4e1a98e688e4317c413f46b3888a10ec21984411cd6074c77f44e78cfa196a1a9c1d31df10936263852b09e21534359851c80f303c47b1404981ca397a013c049004e01e41a98e731f76390c12684e710de3c9c0c6804b24a61b9c35d872090df0d2c7dd80ff020204bc012803f007a3d9c7828199223e1b5c35b87219d2e011c39044e780920d4c72180eb1d750936024835300f20b6c1688f85041e01241a98e4300f23eec739802710de04bc1268f6706e641ec74b424d89ce009c739802905b603fc16481010692471c01281e91e0a00fc0cc824d077e3e7c1bb9210849b3aec78281d303320494026834300520b2407d82d71f7e0974261824d2642303c512809d0dae01bc346486f80f201241a98fbb09ce390c02680271ce600a416d80ff05920404793818d03f60574375828300ce0dcc7b391c703d23c140d881d311350d4e03c844508760d4c27a83a486a70b6c03c82c906a607a401c84c710de1c7a442ce631e5e3c8483d8e8a90df04b407f8101069600940a085208ef339a47358e6f24d6498473d861f1cfd1dce014802f1cd11c7e222843b07491bfe8d1854c8c2b3e447ec927f1d410d4e30a803906a6131c2a785510866127c220851d0d660f2236fce7f1eee0d5c788461580721544263854f093e16c428e4353898e10cc22090830a9e154424f8eb706a6490a114c03d07a101e603c861504511b6e36d837706e63d8a36dcf5d06fa3e02359c2c908663a02355c02d0052398230ac039098e49ca1abc199223d08a601c80790e3a01240138e731c863d9c0d182291e0a447c36f828306ae4c6474b435786e61aaa114c4d324e501e601c8049004e0b6c16481e906ae185473981a30396134c03c8229020203fc8e38f67068200a4359839f1f0a013436d806703ea1a9c35b92c71d2d1ace7cf8fc3097e1aae1cf8f84897f01349079278845300a408080ff238e3d9c269839f1f0a013411484db1f9a13f401e8f271d76063406f80671dbe1a9c25f920307aa222a114c39f1f0a013401482291f8613ac3558181031a3c9c0bd8e9703ea01a494846ab89d6013407f80fd00ce1a9c90186ad1116475476f4229873e3e141a0852b0d66068c11483371f8e19b43444229809a00a403386db0d5607d437f82288db700a402680670d4e1adc90186a91d2e48441b0921f00d2020c2458f270d2205fc0618ede8d670b2421986250c42196c2a5461586ae012401c82c905b607a4269807909e21b6c35986150c4e2242359c39f09e200e4295802708760b4435986770e3e18bc448471f9cde3e047d6802909d6068c90846b389e21aca36dc4f1007214ac16482db03d210ec16884050c2a1b6c38f86770d674764359471f8882101408080ff05920b6c0f491c708663e6236dc4f109a61472359c2db05a208242b7461589e200e416482db03d2134c28e82c905b607a408080ff238e1aca1abc027009200e416482db03d2134c03c810101fe471c09684330882386c721835725120d5c1cf84f1020203fc8e384d30c2a38bc0d5817d0a3e1b6c3118e568db703fc21d82d105ae110407e83f901ae09fa30ac3571c7e38ec27884d30876110430a851f0d66394c1fc83d7031621ba359c4330882187c1e4461589de0d5c71f81812516182e7298f731cad0d5e27884d3025a14ac16882d708822244313852123b2394c13e91ef23a238ba03cc10101fe471c1cf80791c7638dc721836f09e2147471f862f1cad01e603c837306fa3e147c084f11e2a147203ccf5d1ece0ddc278851d1ec618bc7bd404980720b6c07f82c90202012403c8357238e07a438e4357873e066c1bf83791d59066e71d83711c6d01e6024802700720b6c164835703d2066c1c0837f06f201e47378e691cd6420c9434079897a01e47b7908327c5027e1268b6680f3069c2ba860b00f23c0404f8e948c1715d477c809f1d1d) (q (ReplayFast.packedGroup 6 0x3d340ae82010dce1aec9638e6681cf009c746834b01c61ca478c804b0092027c01c80e71e8201447a6932d1ccd039e013805d01ce3b4a071c00d004d037e27791688187495c96b404981be009c022801b013e00e406184d300923e1479e8e931cd601a407193190d4e1b8c35b929f1e4202140fa81fd1f1a14ac27e92170a56496c2a5852b0032006c1648433049a05b432e424d88760b4416b84410b1e194c33b40e386fe46fc7ae4049804e027c071837909c2093402d9335009109361bc8027008a027c12680291cce396c8d88e62849b13841bc809f2421038e0138045001a027c01c8f451ce63a5c014828300ce1a9c37180e31dbe016c79384ef0ecd038e01c8f451d2e39cc013800d050641ec7dd852b008a027c01480670d4e480c06184d301be006400d82c9086602cc35680611f8613f407181f502da1974962416d8a5619b42b740e3807200341418045013e00a403386a70d6e4b1a061c0df004e011404f803905b60b4407e92190d56093403386a90d4e46f4901816d0686038c0fa820902de083c02d816506a63d147828e731d2e3b7c09286d903a601a43488483156e030c1b243538686009c022809f0d56019c35386b724064864270836506a63a1c7308ecb00d2020406180c510be1a321a9c027008a027c03386a7240613841b283430d6e1aa409283531d1a399c76980690d22030c0404353813e138401c903b26824a8a0b6cf851e7a1acc3ae8efc81c7038c04f86ab0072037c12693e5004e06c40b6805b008a027c355803901be093403386a724061aa48de80191e8a3c147398e971dbe447c36c907b0d5a3d9c2618fbb1f861d947df424da432009c006824d05063e14735837f07023d7438e84bc85070de41b991f11ecd038e06f80e30e3d08b6743927f1e15038e06f86ab013e038c1268f3d27ca3d12071c0df0072486438e8557013e038c5b286b306a60dcc5be40e3a43203ec11680e316e6286c03b8bd2845b03f410c8ab7063a2dc407d8a09089e03f455b84630876110423e875322ae1eb48fa811327322da405980bd16ee2dbc2fe840281bf009c02f80df03620b4416d8209008a003404f8039073e47c41168f271de23c6473182831e3908b60138045045a3d347dd8f0b1cf23dbc141c37f207508b63559219004e01140ae86eb0506019c116820116ca122c1a9837f10dd122e7a2837f1e710576274925302ba080474640df804e017c0da80de845b3a5c1bf8e8e81bf037c7a28e67004e3a3402f8f19008a027c116932d073e3d32116c37f237e3ce20add1a10ca1037e013805f013e037c1cf93ee81bf0b4401382db00be082402e80fb05ae03f455c8a0b06d62df45bf8b831702114c231840708f21d4c8ab91f504f62dea060c1a903463d1204fc033013e068c0728ed2813f00cc013805b013d02de4428f18813f06440d18f18807302dc04f8f6b00720304771805d1c8e3e241bb8fa3078208b2060ce47013e3dac06f815a816f027c7b58039008a003416d82c901fa1cac72380c100be016c74d8f891dc60d0c7a481ef1cee00a498c80690d521a9c901878302d2122c4148b0f016e1a423c1cb6b260a4f82245c343008a1e0c348848b24211e0e061836081833a6c7958e470e5600e40608ee300ba3e242778f491cee1f343b340c19e56391c3958039008a3d2473b81f900524c6403480c10d4d1cae72387830e563eda3c1c1a71e911cae01c800d03020b6c1648f4903de06649898f08813f3d2472381a300721cac723802f1e92017c7c4809f008a019c35491bd0f06120c2708fb723b23c249f091fe8f0700e4395805f1f12027c9a08e468e573d2404f8039008a3cac723802f031a1e0c7c484ef0e551e0e7a48f2b1c8e0634017809f0072011402e8e9b1dc607e403386a7018201a473b472b9d364fcc3b3409f8072391c1b98f8900ba027a394c0ff020204bc02f802482b7039c75f83c11f45030609386b70dc605740ad808109120304346460b88d204522efc03d27e1160e22a82f70ca109367a283791e79066e02f932282e71bd438a40f588d24cbc8aa91f481c74264739409f81ca3b8a019c0331c3d0146263801900360b5c22084f11d8500ce7198027006638ec02f805d05a20b6c1048e2f03f201447138e2f05a20b5c13d818b04ca2dea028c0331c760604719802700be38bc02e8e1b00d201140fc8e2704ca4a5a019c09f0302038c719817303fa392c0288e3f0686386c0348027001a0b6c16482d7006606ac72180f5027313648f883bf03de0f0412c815481eb13841ae8e370336466472388df0c22182a019c4fd004e016c7138e1b1c66011416d82c905ae07a471581d30066388c0db83c11c6e10041268e4f04ae391c1248393181d00ce01981d3024a0604046868d0dae04e204fce33004e038c02d8e2700a238fc1a18e1b00d2385c02282db01ea0b2407d80fd0b0607a4715812503a600cc0cb809f16e2282455b8e3708c6113c23c911f0ea61b5c3468b6d01220e3c385458381c638cc0b981fd1c9607d49b787291c86098427e802700b6389c0288e3f06ba386c00d809f1c6e066c8cc8e470a56134c2b792170cc2160c2fa85df1ca51ca6013805b001a006c16d82c926262e140f7409f9c3638cc013800d05b60b2416b91f107820efc0f78e471c46393c0eb93051c5609740cb809e82e7) (ReplayFast.packedGroup 6 0x3eee905851f1f6f13cc33d4fb1855635a27d6c2d503d13e9e7e481a91cb13e8e28f920b09e619d27cfc4f30c0510062388483080219e2062c46706421d940628f009f330c7c9b4424f849e0b827cad013033a42827c8c2351f1b17ac13e4f8989f2496c3014f858f6e1b4c2ea4f81829612fa737c3331cdd3dee2f584e89eef11946564f73866245927b7c2a510ed3dae2f88df29ecf17c4068827e9d6f0c0409f82351d6d175623491f48ba317442ea868f25953d8e02d92b88e3f10641d4871e9e4f08d477191670c863c9a735d1630e32026c7354f5d854a0a445d34f558dba167a74ac475066a3a527a8c237012609527a6c2d504b93d26175864e9e8b17f433d4f3d85520a945f24f398b8a1e0a797c2e905ce28c2795c5cb27193c9e11a9167065619147174f218656083a78ec5b904b539be2b485631cdd037633e85eb01ba196a78cc5b7028e096a78ac4d304b93c460e38e728a6b0e2c2b085349e1745b432e4f09826a095a782c7831e0345540894efd8f06403c0894e71826639c277cd1b927313bc616682549dcf19140e182e09dc70c040a585b704ad09ae13582029dbf17ac7474edb8a7a06ec0ed4ed9829616dc12d4ed388e219e2767c59117093b2e09f81ae9d8711543284e4f9c9e1b9a760c0ff046e459275fc45505ee04248be87189d771bd43634eb7815a0952759c45922d93abe02d817a9d5b028c05480249d530aa41488d689d4345c419c458d8606163274ec31106262bba74dc52b03d53a5e18082d5049e07a274ac79500b6045a749c4fd025e093425881c303e13a3e23886769d1b0b5416382db01113a2e16a82c704ad3a1e6ae80bd16293a1611c858e9d07095c12c803d02a126fe34f87149153229445484b0937726ec4df84b09d0314f46264e7f88a211545474e7b860239e60568459021d39de2f492be9ce70e2c29a4e71846e0092737c30122ca45dc11c84b09cd7164412e4e538bf6394a044d17701120b82734c311061e3242733c23905c1398e24c84950c0939861709177038612c272fc05b0f2939760a481ec9cb711d419a867a9caf15a42584e538bea12c2727c5eb2539392e38c809b0b220f3a723c32d05c138fe0628467022538ee29d93969c6f051c0db479386061e4a717c4b11c4e05c413e4e2b846a2e12713c5e50bde12c2711c23525f5387e09f81b69c370bdc9ad4e178c7a477a0b6c37102d9037e31580de81cf0dec0734cb186e249623c9c5b90f2532b618f93788e3f116438f410189ba0402645c04d267130fe1779356970b0c049b04b7f80964d0a377c3470ddd0e9e1a383a6846704ac11941bd825206f25b4c2f310b11e0e23487828ecb0c6c3b244c5860a1312245c2f70915120e238848296cb01648264b0f86fa49aa46fc3f5237523360c7929e8abf14a42af475d88e61d72394c34b0e51232e02093049193116c9db489b80be451a442c041247521be19091570f5a11a43c181130b8a02cc1fe485f889611f242cc45327bd20a622782ef082a11ec8c793d48f9b46fc0f4479b8156043a3c9c2350b191e0e19086668ef30bdc22a86c522b604249ae87188ee7058c91a476588ca4cc23aec331022d1cae230847a8e3f02b42dc83cc8e3b4ebc373c68b233d1b7e18080fb22ce10c408746d98176120235dc45f089e11ea359ce711cde111a356c0d125a51aae8f1811284d71eb43348665084e09ac38346a5859e0b0c0f5469188ce02f4089468d8c7a477c30ac5572459183e23d85e7a3ba199a28bc32b1fed13a623a83350ced13162d98658897f0c049a98256897b0c0409f935326c1122e22a810a8907159c2f386728883042c36587ab0ca110062b084b086af1a9408a43538bce49ea141c33525810936267869882db138401784b9230a48f420785172501057e02592fc82bb464c7ea4101896a4b22073c19325b5038e20b8415081e36ea06fc6530d0902de01d92ae806709940af4029805200ca040c27f233901e602c80de80a301643cd4049807613148ff40298072012405b871f009200a4071802700ba00e48f884c709ea1474028808106fa01e2040c0e51db5014616482d10c5e0cfc9f5402980a2038c01c809f05b603fc1688101049a00a41a5872904120e7c9f788cb004a011402e82d105b608249f788c9119a0b5c03386a90d4e1b8c35b808102ba398c7458ecf02da09ec6454081888a10ec21984411cf23cbc8e191351dcd00a621d80290866111422080390092038c8f88f5d1cd60144126809f004e011403386a9237a0d5c77f86a70d6e1b8c1a082db05a23a4c05b80691f1a083c0ae81fd1e4202040d5805b10b24b9c76c40b781ce009a014c0b7005200ac3b98e5d07824fa2126d1f10ee508b600d922082db01a489740b78072012401380e7009a027c03386a70dc6014407184c723e202dc27b804d00ce1a9c90191d9045a1aa48de919306ba147499d86150802187c3bc86df223e12fc7b140b786ba02dc9f7904c81cf006400d84c705b60b4429584f10962148428e80e70ade059410440e788760b4416b84410bc219dc99f858e80a300e407180e71e7a05b402491f11e72131c04f80511e8200bc0268067097e3ec42938f5480a3111421d802700a20e920b6c3730c1d039e071803901ce05b47a0837d0c1d05b60138e8d0696038c3948f190096012404f803900a2))) (q (ReplayFast.packedGroup 6 0x3daaa35c9ff15b21be45aa54499c0e2a8c5a88d2528263bf436146f988aa16d43a5466b8df219aca248202a68308c4a1f423d839208f299ad33526814d469a88b9705462f92960c2fd067d3a1e9608e86a8d3135c2e1546782c6484c28b546585162c0aa31c4590795513619a8f7b0422036a9fcd3f9289a33daa30c1330042006406b8284a8bf15242d78658a8bb03dc07c89fea8b7115c1e454598f421d2a3cdc459060e1e6a04bc05b012d515e18490f6a71b11bc928535b86564d6a37fd1030dfe43e20e6c2ed039a0924120938ca8ab17c406b545385fe0c8ca01545185fe43daa1ec53d2879513e10090cea89b0cdc9fc82a91a4d512e235886ea89309bc089544781a21d72913c29b244d51161758650a8871164941458b89fe162aa20c319064235b2a1fc1bb05da1a52a1ec5970c9950ee26981b6a8730e2c2a7520b8642482aa1bc30b21ed3c161958163064211a43b98f0504f909163798695048a076aa1ac53d05ea456ca1984210ca150ce0dd82f50c761bcc34a82411db54b2e7408ddf18ca14fc7024e81a59614ec74052cba5963182a08d41114cd50c618485a30cb550be18482e0a85b07a4295942b89a6152aa14c32f08e250742b0867aa84f151c2a48e52a2ab0cd432080fd22ee45548ca53ff8bd24ffaa12c5eb0cf5508e3a485daa2ab151c8aa54218d8a30faa0fc53703d94c6e18b931aa83b11c42588e530ace19eaa0dc3290d020cfa9acc32505f64d62a0cc23b04f9505e0b1832b22fd4f5e19893d6a82b1eb477c541385de4ff4702541185de4ff46b5540f8aae198aa06c1bf0a2d4f868b1871901364f82a05c2f11c7550262328d1aa80f4ce43d85405825a04bc0d753cb82ae0f4a87bc45721ed0afe15f822f2795500e341833ea8030a8c70453ff883249429fec0a122c54fee18783151ad94fe614d93f78546367a0e7c1cf24554fd62c48602a7e30c9419f4f45865e3d129f7c4f509614fb6162827ea7d716c432b538b8a3606d275dc67d1ef521669c58ebb10b1468e8d18c910636334a9f4c2a3199d4f9e22b865aa2f3058c8bc53df82c6145c106928f85aa4a3a9d4c32b02c64f7c36987b70f064e642e2855727514f7e1908469022602cc9ef8516a7c70cbc2f586810ced4f862c89160a2a70c8c34085eb22a53b7e1978edea7bf0b543b94e8f865e17ac3408e8ea6730bdc99c53cb84fa055c1015353a6a64d229dbc681233d4e5e145938f854635a29c6c70d0f56193237fc4cf0dfd4de6139820882a713340a953618b4a0eaa9aecefd0f4245ca9adc7ad1dfa0b5477c5359837e1e043d88ef8a6af13340f653538d961eac8b95351853e0aac693534988aa30fa3c0c2f708aa456c3c053458d8630fa71fc3191c7d4d0e3d0871a8f031e043285341972e0a2c5d3527f866249fa984c04126114ce6362915b22c6092c38c533585260a7c67353318992170a997c1ff0e0d16d63d486a1187d16862da84b08b3b49bc5b444858b4212142ce51a985ce076a72bc3312351158e2b18e56a65b12ec09e53238a5a0e92990c305241e197a98cc305002a4f1c982c259007a095a97ec67f233d4bee12b81470a9d4b9e234832102254b8e18285bf25a3115c32f460b8642182a754d2d11d5234fa390c0b30e414b6e77e8710a5a33aa414b8d9e9ebb3d7469f8293176d4b2e2a18ddaa59310346c952c1817e02ec5a352bf8aae083295ec4a7093e18120a6c14d04b54a3e336928ea57707149c152b582de08322bdc69f0af54abe1c59282a47f48fc32652a388da19ea94fd399064211a49ac529b81ea24ca94bcc2318ce03d46315295846a16dc2d38e2ea4db191493652918cda0b84947c20704f94a2e2b2856b09614a2624f854ca0f71eb483d863d063203e48ab87ad24d61c1c0dc820ea50f03340638024a4ff1d74932927b80b60822935c31b08d21e0c13681129ccf190c7335265841e082427e817c89cf0c142d984e6a4c316cc33e88c8a4b70b9c19c458d8b7e16327b3c32d1ecd26364c68991004949662c88f08a4af2bbc66985d519213bf6234832122ae1eb477e524d865e4e3a921c25509ae096291dc5c50805488602e80da9c8f08d4723521984ae0b8409a81b903b5485636982c0a41f095c2698e82a4174da48ffc7b70da61a428f1cebb03bd4606269918084d70c7c37b826aa3bf0c5419c51d5814e09628b0c41922c147462378116a38f17ac13f51c38c7a18ec70647618ec20ce2102c559040946ee2838580a37313fc30151b18bfa4cca8d1c317063e35b28ccc5010c0546160cf90c6a2d70c7418f8b56a2d310fc21883caa2cb1b1c37a81dca2bb0aa44e1509988ea45b27dbc4f11f6d1aae23386aa834306fc0f541898ac242620c3c1892152061c80b4189831206540d0909ca2ab18fc27491f908ea13e47854f3d9e7a2edc1558d9ea28f0c04129810ea28316fc5c25135a6a20cfa795c3171e5506268028189201944be33f874e9f630a4c7d8511f89fa15ba850c4710cf219dc2b08e52a133159c9e3508389ee147a782c5c501663c1283dc5572731413617b9162a077164412b4f01875e178c2d38e849c670c842348f01273103060608e43034a38ca807c23504f539ae17b8e6a88830bdc22a84409fb31eb43b24fd59f8e06947224fcd885610bc1d24fc79c6a06a47a34fc38b72095a7dfc4430749) (q (ReplayFast.packedGroup 6 0xbac112853d26e2496aa57c5b3295d53662be869f0eb1535e9a18716a8a31a0ca2854d58cfe47da915c63d037648ac656440988be102423d54a185de0422a2fc31f0c1d05b6026816ca7ab0ba4a50539d8612517a73fc44d1cfd3c4617793d48acb159478842db85b600a429b82c903dd1a36190868ca72b0c6c9ca51ef8a3247ba0adc44d02b54db602e939ca1df102c50b4f8189923e0286cc46126da11ea82cc97f130e20b49058972a09f4314827905903f6414a862d0d921de4312a69c2f50c9d5346179810aa99f0b0c13f54cda70e28a2a50c2f32941532e5b48c1ca993298c06289fa942b113c2258a14a98f1184231845f169d4bc69788254a98b0efc12c54c3a2fa4e1aa60c3130d2152fe02d9232a97b0c04a5dc77905aa07baa5cc3b507660962a5bc46b0749148ea3a8522a96b11ac1fd5465a8ca11f2a59c5030961522e20a84131b9d43aea4590eb03524052a58c1fb209d4096889901d204a40b296cd2d907a110be21e842f079952be182865ea95b4ff43db45e78bce11f29b6d36d0ea552ae16682c304ad52a6230831523d9529e2dc83d0a93f04b4a4f54a588b6197a7eac3151c2d3f1e7ea8fc6a94711342258bd4a9430bdc61c4e79860639e211bc3ad046d51e611c94789c8f03f47234fd583463f52863c34f095a128c30183f8a0234044863549b88c211f2891c2e90215444ea4d911306e6448aa4fc13103d55276a4d901d204b0dc4812549b86f20dfc8835499a70e2bd2a4bd015033a429a8efc2eb23bd52563a485dca927104c58f5491809a32c204cc3031d5a39c404c548f8a6e00a2a46d3871495421e0729086a917068c0d2902ca91310546da47038992133412b42718e0609c2a43c305278e197a307c4610c1d40460d281a303164042a42c3031ce2096412b812d1d59520e0bf83f8a9030c74a245475825a51d296cd1bf04b508de11b92d88aa712742558552a8ff0c4c19c547d8b82095aa3dc44d089e112c54a54798b5a0eaa1ddc5ad04b10ece1dd83b2a3ab16b48ea4e6186023982a3bcd8d186e2da453d5475825e06b2a39c6c516d151c618e8c9ca8df0c049aa546d865e17d4a0c546b85d20b9c1758a36a8cb1b34089544988c6078c08952e18c8208d49705435882a104c5e4543385aa0b1c12e50c7a866431c0d4900ca86706440c99016a82711342258b42a82311347a45401889a112c6c753fd8e7211f29f5c46308f943660fe81f921b143be10090ee8ec30bac3b08f48885b0c442165397863a0c646445045a08a0764853538588c60c4c1ab5351863a4efa409c83110264e1c426442d861e2b9204cc10f004a10b404c506fa02a03ac83753438e7211fa1efc45f07bd3be620584151b2d16963d681bf06563be22c7c42d0b1d16862d285a0a2e32da48b8925aa66b115c9f5516580ee14fc8b28b68a4af0c541898b5690b301dc29f8858a387047c52b51a7863a1a422bdc57b0f69458e464938527113fde267854e8d93047c36446ff80b60fea364c6ff0d924cd237fc3230dfe3fdc17f833e9fef1b245cb8ff705f64bda7fbcd291a4a304c111853d0aa243e237fc3230d924d447b5833f28a60bec14f86ff14313dae14f8be28dff0bbc5b88be701421bfa2b5c1710ad60832364c6c9233e11c419491e50cee158408e811f067e0bfc17d8f6b1a4a24244828b0318fe295c6948c13063a469c10c853d19ce02ec14b8d2704be0d4c844851b28753dae194833f05f60bfca2e8f6b22c64e5c10891c31fee0c741458d6b1846357410c94330d9e1a428e1d4651629458e8fb924d27d251aca00831d0546458c5524f6b95462d44666828b063a3dac6b34ec385ee456ca0f8ec2a34f47dc97b8d1b05fe0bec3488d291826460e8c186cea2c7115461f86c30d96455c3d5869122e637c27b5d1f725ee37bc17f869124de504a795c0f51a4d1be6656917b1c751b2637c811d1ed61b2417f833f064a458c6958b0319ce31fc2ea86d30f6e3cac87b8d26a2c70bfc8b151a388a630fa8b1d0f7272d1b2608e811f1ed61b246958a57160634a467382f70baa1b3c8ad8e3b1a211b2608f811d24ae0b0c17182c705f61b241078557267251ac9cc8469282a1edc36194108d93470ca2e91a3234e38345548cd31ada319c050823103761b248b15257867e0c9492b9339851635b292bd2571ad62d5466884692685495e9fe8469286a32b492b8a4526721b3aa1ac7b10f6e1b14a08c6d323ea50429fec28b1629469ea2e946b08d24ff48d38d6b0cd633429fec46917fe308c9a1cf851959469e7fb8cad043250cc3d84ff7851632427b5cd250516359a335c55908d203e4118831b0c7a0864a1f81bb0f621b3c33546ffa2c645f43a546f9a5ee0c8c16282e3058e0bfc17e82fb023a51247fb86f90dfe34ac52b8b031a524ff460946ffa89251ac37f8f6b286a319c5188c631dfa469c9a146ffa7d2500437f94598546318a37fc53d03761bfc2cb82491c362a9237cd4490df234ac52b8b031a52304c63f846908aa14f46569345a2f6194237cd4490df23daca35943518ce28c477e91a7268950d610c8cd3148a4ff677e94589ed7334410c8c648df35124a2e91c328d63dac7068aa90df2319a7b5cefd0d861e847b58a3127fa31927b5cf6b148a1d2c6684f6b88d20c842ac8cad0f621ed43db9435287e1bec36982bf0d22) (ReplayFast.packedGroup 6 0x15e320922304ce1bac39680571dd248740fd8ed4a43b325464785c9193147ee7bf83731cb1477609682d905a609ec0da84cd229619143218439087e44c4258834b080647ec90e862d0c5e47749bc94071f3a52b41b98ed71eea0f743b454ad9c52099c1ee892ca43b10e421f834b08060b64169827b23ba4de490e94079caa3e5c1b98f78a43b190490e53799c623c8c1b98f1ea43b099c4a5892d0b9224fa8ffc63f0c821a128fdc34b235e477621c843f0696100c16c82d304f619044938973130e175c79a82651dd946be8d78e411f060dcc7b251afa35e38e41bb8f5ea35f0dbc1be8e3ca297191432184390c8213cc30386030962189c9ee4eb187863ac289cc6111fc544c63228643025a0d2426c84b0a243135c1e451198c3218447d783bf1fbd3cb61a586450886190c16f8439086204b4796858b0962136c27d91191ee23de430891d6a23312e495485130c223f6a860cfcf25523db2796c4d309ae43042718f2d1e6615dc8fd50c18f3e4b5c7e850b5877e3e4a84acf871ed20dcc7225091897212dc7ba504383aa410a1b3c53b02b5015e02b83dd06cd41de2788520a0830b549bc500b862a1134a6f4fe78ab2385a7cac31308c647b2737c2f50a7a056a6c1c6411cdd35fe231815a97630bec3c04a1394262ec48154bc18c46189c5e08d7f1426408c888925501ca42426bfc6230c4e2f046bf837d06de360c92a902a9b07188c3138bc11afe0df407490009aff44e488c4c2d8d8604225e0c6230c4e018c5e0803f06b52f065e0903501de3fca5e0c0f101d641da5d8d11106fa44a2509ca13206a0dcc88c4a1386de0ddc81147758096063403346dd807a0f3a2a2c4ef2439021e1c980350eea1512031c4cb0c4e188c03191190c46189c03190350c46189c043909500c7284c0438d7f0996131c26684b30c3e188c304806301e22ec4820900b0076092436e933a9763188c26580f12045018e031903d06fa4482031c0f10a7a14ec8059023009200ec0314a13810e146c26584cd09e6189c31190b517820df41b794ed201617c40c28f952056017c0be4087810e131c3118a1317624cd46c14bb19426146c263862317624cd45e54bb18c46131c509851b05322ec426282a517952ec699a8d0a942735fc043851b098e133430f86270c4630b45d88a131fce2e441478ce09fcf284c31186270c3e1334263851b010e35fc6168bb105320a1c5d14a139afe188c313861f099a131c28d8087185a2ec42e285f10bd63f9c50982991799284e2e286230c3e1334263851b1afe189c0438c2d176217c42f58fe714260a645e14a138c46189c30f84cd098e146c0438d7f185a2ec42e285f10bd6284c7f3cd0d1722340c1138e8094273a04509821f044a089c5be8b6b19e30c1c8ba4a1388ca3a043a28227280e284a5d8cbb119e135ee19091ff0f052ec614f8bb0985b452c6168d3905262ec2616cbb10be208d46bd8ee304ae30b47f3853d226e44c486083d9235e426a8a5d14b05220a942e28ba30be217ac5e18e8117993a867509148a297089411384bf16d53a0618a84652296477a6bfc0870a363a045e382a51afd3a0631186270996146c0438e812232477415294e8a3bb2ee48ee8bdb0be20a445d451dd880e2f8a89cd09520693a0628d8e8106de0df4a5686230c4e146c04394e9051e53bc311861f099a47742f8823504ae3f9c8154e818c46189c30f84cd098e146c04393351d024774a7484b3052253bc11a8ee3054a2dcc89b8543227153be1528ba8a9d32ee403282931a8217c46ca840d206952b62098be2a3bb146c04391dd19f20a945cc549788c252b43a251dd853e146c043829b17713f9e16182c524aa226c13d4e81810e146c6d382a517d9021e26584c7099a187c3138623010e3a047f3514581360f3a89ac46308fa47743c14fe7a9d23f9c85d829f1a153f9e89a94e91fce451485d949704460a7c60c5145a9d2104c2068df30be20a4c6b54fe7a9d2381420994e91bca0194817901d07263f9a740d1451d02021c26584c7099a187c3138623226a53a496583cf01362f04a7794f0a16b42d481154f1889a11f43aa86c5209a104c08f8a84a9df118422f84131b9617a46de54eda9da061480554ed9f2a408c44d836f205542ee17c94ab067d3dae7b58d248bcf11842f350b5833a42d2740d0bb098e133431191450a7a14ec7409135187b104c61e4e81a26a3a028a2c087098e13343119144a18343040c290e0a28b43e40cb90c0a177021c26686270c462f0685d819d2069021e28d84cb098e133430f86270c462f04043513585f644d284ac37301ca44a492a9094a27342ec89c803b00c64cea5e0d145178e2f8c2099145178244dc85d91390a8609245b984bf173145165e0853b226e14ec8a290c1224241841b7913124aa03a484d4bc197822f442098bd3226e42ec89c853d04922db425f8b92810f187c26386230a36133431394e917962f9c20980868dbb1b742424087a9d22f9ca518bd517da047c0438a1f03da2fcc5ba919f05e621645c454eba31e11e2043c5c50c1e517c85d913906420c6c5c4824915922eb45ce875d04ea021aa74c2ff0cb1539e20a847ea9cb02ec18c9448a6ab0c0409f9354a54b4f6c2a58645254949be826926f0225538e61f926f0d215386112925aa9bf1cac307875522b653763068f48a9b7))))) (q (q (q (ReplayFast.packedGroup 6 0x3d7a061c02b00aa06ac0c080c30ba20fbc7c386af0d4e135c3938f928d4f174402a81ab00560fbc7c384b91e7e1a9c3548f8b0c8a190c736808703ae0e4c7c7889f242d1aa6357805500560fbc0d58f870ba2030c0c086a88d4f01540d5802b07de3e1c06185d1119e1abc01583ef00aa3cfc0d58f870ba2060431f851525521a9c7c7813f23011abe01583ef00aa3cfc0d58f870c8a18fc2bb942b1f151aa670f86af0d4f190c31f86090c2e51a47c943ef825a01541b184d709a6174406181ab03020fbc7a38f531e961c9c2b8839f1e9d0fbe096805506c6135c26985030ba20fbc06181810d521dc4353872e8ee301540d580c3025a0d8c26b83ef0a061aa4a76472f8e4e039477547278c2e1abe46785148d5310c421f86e107911a9e2bb8575073e3f3a2e8c3ef018600ac02a8f5f0a0603940788ed70dc23d921f7c0c30056015409684d906c60104a6f43638c8a190c1a594b2818700ac02a81ab03021914321812d1c8a38d471e834b0a0612c426984d71c9239442bb86170a2a1dac3bb8eed1c6a3914724857709ba14a49768e20805701540d581810056391471a84e101860d8c720861907de1dac90185d11c7244c42808e5507ae48122e8c363086210fc1a89121005601540d58e4506c6390430c84b90d4e030c1a186450c86190409686a91c9225ec6e58979242e12c4726816b0a0214a46a585d11ca91aa6322863f0a951a9e01580550356391471a86450c7e15dca158e4887df48f428a84b30e4d0d8e0618055035600ac72284e11c6a060432083630e5a1dc43cf92d71c92394406f8e5886c7015401581ab1c8a030c958836180a63882129c3f5127d010616582d90081030e02a81ab0056391416582d906e20dd471c80411c81019e1e094c480570d7402a81ab05960b64061802b06ee42547d08041877e0f0412c8040805701540d580c3009a0d7412983610e5e1abc033802b1d7a0f0402c436184a644c426d927c84a701540d580c3009a0d747b4802f00ce1a9c129920306c201341b184eb02723f121b0c35d009a030c02a81ab1ed200bc03386a724061aa48c982531f422c3c93c8fc11f8a18747e4406780aa06ac0334253809a1a9c9018253250a3f12129c04d124e0f541b040c380aa0604322864309c20de4061834909b244c490b8501254e4b5c88c86450c7e0fbc12991d70a963f3a129c6450c7e152c7a540c38186013402a8181129605b41298fab01ca3bac65886090c223f7c1fa892684a701540c08eb104a605b402680eb01ca3ae475388df1d8e18446584eb18c8618fca3486092921252e0618f7501e203ac7588f64927f190c320850104f2181a061c18106f2138402680c2924f190c32085010c01233e3b6919324e11e8e321864123711c9e322863f0aee152c724461f89fe0fc43004041910a010416e82cb23e207ba02ac05503691516343863087d7495484a41398c4a3f2203cc6430c82180430183d504c21512033cf870302019c84a837701d64de47d0405981e23e8202ac05905960b4c16c80550a3213cc278827d00f247fc19f87a31a9a0a446c0407985b20b4c13e812d099a4fbc21c843f00f204e47918f971da20f541fc8769216904e61bb91ff00820b7416582d902723ed203cd1ff23f63e7202ac12d099a4fbc02c80550c8a190c89884b100f23d7c01783eb235e14743178f9c87d70604321864107d6187c30083f529bd187e3118f9c87d73c8c0258f9727e649d203cc43905a6190416c843f07d60dcc30f827d00f21c9c4c3892704ce175c79b89730c5e0fe2393c2d905a609f40c086410e4e47fc79b472784ce252c49f85c90a8901e679a8f5703020b74169807904163f6c0fd88ce8c3f10c421f87270c3e189c1e4472787d60dcc0c086430c82180430183d507ea0984a748545a49615121f5c1810c86190478f84ef07d63de498886010c060f541fa8261235e49a4393888aa623188c7bf43eb9e3e060493a86eb0e5a49e47b283eb0c5e3dfa1f5d1ff1efd01669888055025a391426693ef1c7a016489883eb1c71016671884ef00b238d40c082dd05a6190416c851909e613c413e8e5504163934911826703f61bac90e872d263d0fae1a893ef1c7a38c4321864129ea39541f591af0c4e0fd430043eb89de01640c086430c8253dc30083eb0c0553de3118e58a9eb38f4718818104ce493c1a891af0a3a18bc72c53ef8c8a190c1a593eea54f0de402692a6a4e312e41bf9270a9e7191422182df087210c47bc8f5f0696162aa78c6190c2e3eaaa77c0f11f5553a60788f24a9bf03c47c140798c8a19042b781f500f11e76025879c9ddb0e7c726403380960d2c32286430c8204b489884b10966135ca6f94ed0066181c1f894e880673bb47ef8617006553a6271804b0c8610e4320843f07fa180c30480330a263b5c7758edd29d21db2a76c0e51dc153a68c98b0ea9bf190c32094df1f8a3da4303837d07e23e82a6fc6430c820e041bf8f791eca52b61f88606a80f0de41bf8f5ea6f30f0475e51dd896a15c4287514b81ca391202bcfa106f2390202ac2d905a609ec0c08439087e04b40da84cd2296477426d851909e213d4201805523fe3f8a02ac05505a60b6413d80571da30b74169820b0c823cfc7918f8f04ce07ec90e405785ba0b4c105864100ae3b44798826907ba48746b285591abd) (ReplayFast.packedGroup 6 0x18647d7403582060482019c415201500ae0268033005639141f58e3c805700cc02680351f0e0134266804100561914321812d00a212c479f81a310d1014616982d909e613dc7cb86a91e4500d601983eb00a20644794850301e200d2028c03307d601641f5804100560b4c32082d929da2f341f9925517864db47e285d7174500d67d086e129d900ce02880331dda013471e4033806600d4020802b03522f1a01ac035009a15dc79f403380a200d425a8087073e1414020802b05a60b640d480670dc2015413d8ee91e622e8c1348032810f01441cf80f11f51019e28184ff1e621e747ed4051806a12d42828041005614a426e805100ce3cec71a8fc70682021c0728ed507de19041f98bcd10ca49545e187630b9e3d5a043c4dd0ae212d4020876d03521442033c04d1e7d014603384dd006a15c425a804100560b7416980871c72069c288876b0dc6037c0288f1e81bf07ec0af4087806a010425a808700ce14140158fc725521dac3bb80df03ea07ec0cd8e6481bf137401a85710abd019e01a84b5009a01047af80871cd900d602680350c3e3e2a01ac0410c8a190c096834b07d6019c7b48fb909a639d41b184b11e8e00d479484db09f63ef40fd8e45031a012c995877480cf0e7c01582dd05a6019c028807980f23c6c0ca8e3480f3063c0d38e3080cf019c020802b05ba0b4c0968f6d1ee23cec26983631e3e082c0b04067808204b403380792182134c1b18f2c80f312e41a580410c8a110c16f8439086204b47a78f4b09ba134c289858b0c223d5a033c0670c3e3d2a033c76b0dc604b40338fcf09a60d8c79888cd1d3d019e020802b0aea2f1a028d1b3033501360268051080a084a028c04d080a0db2026c04101be01440268f650d4e138496b876b2406135c720404d80a20134020802b0c7e190403380790272064c3128dc31b9e04046e6419383523952080c4e1089a118423b87530eaa1eb48ad86670cc60abc18f86510ae214a48e281008273037c30b805080f32f2c5e68bc5089a118423b87530eaa1eb48ad86670cc60abc3288571178d019e0338fa700a2037c30b8f7f096e138402085130ed6480c26b8e5880a301340338fa11f8a04e402680671f8a3e84028825322963b82028c0411e5239140c8807909f23ef40288e9881bf037c0338fa109c63f0206fc641032612e425a80de83270d843b6876b2326480c2e881931eea394426bc4e11915064e901804d008200ac09684d7032614347bc92030c8a190c43484b10a02487c78f450d80824a0400092b086c31744270804100560d8499281930a2618248ff8ec901d639620c9c04d0352064c718802b264a395471288df01c238a21b0c04106c206a472843618a2618248ff8fe0809b13ac020850d0d1e01347b286110926424479d81a506c1013634780670c220132347c06700823da42758e45005e1a3a354c27d03224802347c68f1c890d861b08512809b3f1c0268cb086c31dac90183608d4f06947a1468f9f8e48421b0c0412562013602683608a1b13ac03380411f923dfc25c861f1fae1a3c7ad85770a1a1dac90192b100a63a92347c5c52271187e322863f285517461098faa8a1f0b7416581ee89c73f24249c62b23fd0fbe0788f4286db10fc21883c88453064493a421380564c948b4416183f62df2033c43906ba00ac26690771f7d01060338041237e46bc0b0808b23f505868df8067008246bc7ce808b8c7e190431786848083022c03390951c8a3e1c1bb804100ad030ea038e3d06e238e2045c067011646fc8d7408b81160de41b880411c71022e0338e3d06fe0fba033c0c301160fac03391bf1ed101ee3c287890d1e1ad4004807a80cf022c1c0816100ce06a410940678452184421c834b025a10c4322844305be13642c5802b26120b2c16c80671f5d08a630486430c823d94308861f1ef1084e8df802b1eca084c7ba836d1e3e464444d8261073e0f541f88f711ef2137411485850edd0db6271839f1ee208a43b586e316fe3a42114c50f0aea3cea109c34b06ba00ac322844305be10e4169843105b204b426b83630b1653cc13e8f1f04ce2eac3158f7e82c3022c32084b5237e037e7b290911eda037c7bf412784ce2eaa061c08b237e38e2045c12d0c8619141a5808b096213ec26d84390862110c16f858b06c6030c1bf84b900560b7416986411c6239547268369042638841008e350aea063c4668b8117161b8c2e492cc8117030c1bd837f09ae134c25c834105a60b64045804500ba017c7148e311c8239247288e2109c60e7c72685290402049c72a827b0101049e093858504de124c37681608117135c1a88431087e08a424a836d073e135c26984b9025a39047248e511c9a1b841f8857109ba38a472a85851c42013c294834b1c420d0416e84431c3a01b401a839300d200944c9808b26fd030e1f580c31c890fae09684cd27dd030e1be83511f4200ac16e82d305b253b41f5805d0dc20fcc7e292630a064db47de8f2904263a640c8826704022dea040c6430c8213fca564055a322227444d402b85ba0b4c16c80550356030c0158503113644c42e886a71c8a0df40408fa08d4f226c28182dd05a60b641bf837b010239022e8c89b0a060b7416982d91c723da41c08f65010346cc37083f1010100ae061802b00aa06ac71e8f8707020dfc7c183ef8082)) (q (ReplayFast.packedGroup 6 0x10cc1a683b50952126c00f89c70a961bb400f872720fa028448c84330862128c00d9355266e220487090f9031a40f2393c6ed003e2684251801b06921c9c1c990730142246498a90e720ae4d54474817b03f24352393c6ed0dd2007c22484330862128c24d801b002a042c78882af05d224644b4811d109a51bca729449027e4c2c4a280b30e4b08d4382c32304f51bb600f89a111662da4374d18f08fd1ad635a84ed22d91b6e18a860e8d6b00ac78b86b50db6092447a46db86963e741a491fa8d6b00ac16582d904ad1aa61978f908c3f02cc24045db803e1f722cdc9a5270e22e2276c01b004d13ae4c1801f0fc1130e26189970a8622b2261c53b0a7a227a260c01f12d112b6192920c880f007c4e343dd865e4f7a06fc1d3208d019e251849b06960d2403386af01be1482156d3430f51037e1a4834b00ce1abc24d84a30a3a1824354933f0c460ab433084070356060425a83dd01bd101e203806706960d242609127224a435c2c2822904ce13b425644c186e6445c88a90d309d616141148267095b508c37443dd8cc2101c033802300360d242568373222e445485984eb0b0a00b499d86d70f1a17642ed83dd04c2036c84744ad898608fc203834b0692019c8839127224a42dc01784c10b0a3d5499d42ad86920d2c03386af0936128c28e86a90c464cfc3048181080e12b40178373224e44942608585055a435c0d586b5216d0ab61a591250b0a08a413380eb0dca1ba483a87870e0a130c11f859b055a191c19b86868987008c00a8349069e187a256c3490696019c357849b09461474311933f080e1b6c8d78023003600541a79107222e445425690b3261a434c3b480eb07aa0f74838908f01b6035c19691cb0c3d12b620383490696019c357849b094614743119117267e44542c286090985037e03380eb080e0d2c1a480df06e641d2203c3490696019c35784a90946126c1bb837d0a3a14843048a1317824cfc887910d080e1a3c2a584ad2215101e2c2818106fa0ddc1a58349080e1da486881ab2162130e01684c30d6b4cec1248f548d5f444c1bb838106fa4422354c3490696284a1b7c36f06ea407a347c5b10d5d187e1e484590161019e251834b0692019c30f949d0d5240b230fc34b0692019c251861f06de0dec3549026895b12a4251849b095a26ec4c8853b138d019e30f84a90946126c1a584ad0d1e019c1b7840713761abc4c8854b138e14ec81440678936128c1a4834b293a40b4290868f0c3e1abc254849b0a9640bc81984a3095a0d241a783cf0792026c22484590d6a26ec4cb89d70ff2117c1c9864900cd1ad61a783490792116422483cf013640bc35a89a1138e201429f839308be22cc25e891905de019a35ad02f0a76007c3f346af86920d3ca2d468f8936128c35a834906965274816851d09520d3c1e4842b08ae152c81786af0d1d1ad630f84a909360d2c1a4834f06de1ad41e484570a961a3c81446b58936128c1a5861f06de0dec813851d06920d3c1e4842b0d5f2f041fc46a9a67e284a353c34b069e4c0a347c98b135a14ec4da461f8936128c1a4901d0696406c1ba901f0a3a2f0481083d708260d2c1a79303135112d623884b48ba30dec81345298ff22014254849b0fce152c29d8354876f118c18c946482c313bc967401f82c20edc294887700ca0054011801f0036263443b86470952128c24d84ad137614842a5853b0a1640da294c3b70a52270c9a989090ba2164438c87a90d42413404d89910952128c24d84ad16d222a4180813f22de0b5412a45d18952128c24d802300360054256801f131a17443d486a1209a2da404d88a90c230c04302c13f1e9a45ba2e8c4a90946126c2568583270e14dc25b88a8831f063c8264571846a0c049bd4529876e14a482686cb0f560bdc25484a30936008c00d8015095a007c4c68e3b137514a61db85290b7202844844529813612a4251849b0046006c00a84ad003e2634050890904b604fc45483efa9862da21f5c2fb28350ede1f583ef0eaa1b148ad85830a5214dc1db88ad1e2252f448743b78d8a0edc44f83c51e2223ea1e2d15b078a160a294cb690ae10fbe0b0841308fd0fae0b084550c8e12a424d8529039615341f7875507d50fbe8ad83ef0ae3021c4cb455f8eaa11fa1f5c4a309360d2c23f847d06f60df41b7845d204e3f94814851d07260faa294c16108aa104c23f87550d8a0fbc61f915b0b0614dc47d94bd113d144610f91c88a1b1154387858289ff1a7c2bc44e38d9e135e17c84b9846a1de225bc13f03d912d61a5834f11110fce2fe80d487df1b148ad848b0726160a1f5c34b069e11fc23e840508be11844c5888913490f1629b94bc876f0bdc22a83671c7614ec211870e86c345744ae4253863a084e08e883a834f03bc8264195a7ba0d2c86380d110a5064e20a840b136105864bb816108aa0d2c1a7819308fe11f422e845f08c225cc4c383f90bd210544bf419382c20d243aa86c522b6392c826418fa2fa160a0bfc59101363afa0b0c40512de25dc17b847f0eaa456c71d897a82bf102c4b941398b1205fc13c86050c0e18748cf410d8a5614bc1074101892a1c9206fc0eb20e1021e17a853d089a1942033d4eb0219015626783c5076e194c952854b0aa214bc23881f305f61f32028c5ed07f1013630c8fc8805746fc01540418c22) (q (ReplayFast.packedGroup 6 0x11d4109815f002a4bac3b1841b07ea1a2c274401b803613b41d0821302be190400a84050aae0d2c1a6834f083611b48b68349076611243eb84630ada11e43ac87570d3e1a7427588a90a0e15e425a831d289202cc20185c50cda1ad430d4775843e0c4419c457f843a15fa00dc7f9074211c400d47638c8203f41a4401b803e275c1d08641002a006c01383488b37536423f4529a8a20482261c02b03d5128e19090d8879712a424d854f25c6224a1a4c34d06920d3c1da83b30ec5030e0619094874312a425183a10ade00542ab8213080a12a424d801b004e0f2c08e847f0986152c8c4859a8797084c1e589190c7e22221e5c405042611fc3aa915b079627744b689a509861e7c4f644c38c7e1f721e5c405042611fc3a9834b069a0d241a784611c2e0c6c9de82af062a209c4b08953124a0d9c356841b12d216c431f83b50ec500562ab80670426130c00a83cb130e253c3ba8fd48797130c1e5806709d50f2e1d086410036009c3ee4361a7822da2011c2f303ae042a00ac0150986155c08e8360802b14a433f84c3004600541e5874f01611fb617988588fbb115c8b645298426057c261806706960d3c45487dd0cda19bc1fc898304261dd400f87f90fce14a43f6853b08121d54306915b0c951f76261821302be22a4254849b0a961f743fc88050fce14ec20a91368fbb007c033898286c3084c3ba8360898703ec1d08eb304261f741d087270aae12a4444849b0a960b2c16e802b103a1a1c7eb882d03d6130a416c9691faa27b240ec8890236143c2cd847d1027118423188528b371d4c3aa87ad22b6204c9cc859b13d91f7632080fb07423aca260c2ff0cfe0cfa1f9c41508f50d861098067130e20b41908e1685af084c0af834b0046006c1a7819307e60fea0afc15f023a057c16b8361103a1f7422b84c0903b11641b047c181d6419216bc15f05ae019c011801b023213ac141867d28991bb62dc914485af057c1b0845905ad12d6468853b11d10b5e0af836108ae057c25a82d706c20cd423a8641080a11fc3aa915b01fa0d341d987c10dda045c315801b0046036c224834d0d8a456c1da87c1003e0ba444f810b134208d403b8259060222ca3e0c8050fce1e7e1758e3a85af057c23a834b069e258416b85e90806034440e42d782be0d8416b8ebb13ae116448442d782be0cd423a80230036036c08b415f8046006c3e0879f05ae0354499815e903b0a4449c415f88e22074231864102be249a40ec8230516207216bc2d71dbd176e227887685af12d433e879f0f82393c16b8817109a2074413883511b61134178831108be102c8f542d78f8219f4011801b096a035c2f5832f128a09fc16b864108e245b422c85db017a26d24a2c4630f8219f4727894522ae1d4c444847c928b118c2408113063a231a46dc841102e087c41344b5883212d23cfc7c10f3e0482418c8db106124ce1a5834f08da17a4201492da2b24722493d1f5124e0c4c49241e3908225844d689d7089a078a440c2f9067d1f0644087c128a221323e0c01f023e1f02440c681233e3a3c4968319110124b623184710d020ca41088641124e057e8ab8753123211e4209815e924f47d4348892c923311243ba80fb22d9243e22782e91f2923ee33e8ede8bb7242400f85db0fda1f9c17588fa9213007c3fc48fb88be0d9a47ac3370241237e39b875883c7102c0f194c091b70c4c444898b119f102c05e9448919b53044da48c381f619042388eb29173088492d48ada8e61d521b0c0fd06c122a63ff801f13c5227e00f9149014224623cfc0ad0f3d227619a8210912723ec4498b690fa11f5e3eb87c09113113422589a091030c74461487788f221a68c78f1090770cbc2f593ed25ed1fce18e94e28faf007c4264775889e112c3f346cda3ea1b34a7347699de20cfa397c5b30d0623221b0c6412131094e32092988427084c3f9811f12ba0a6c1b0890912ba084c3f982910f2624ca109c25304260d82129c2530426007c39789c684a7040c109895d003e271c12983050b6612a424d91e7052224cc11a8f6f170a153a397c95d05220a6c4998909080f08d43ba43ed8cfe1b22109c3ed138e101c10986c8880f084c48486830546270a1f6c647080d094e01180150161084e17c821310ee1f5c4e6825307da270c08e883b27524a6a129c7d7139a0be43b488db04a61cbc97b8933023a20ec23480bb24de1d3c4e348658376086470d472f8fae273425484a306960d3408e872f1076270c90589a90ade52da3ebc2f906520cfc33f840687db0c94397833e84270d241a7801f138e18fca2884570e9e16fc33f89c30792027c4e68213069a0d3c22380f5241624cc4d4823506460fa41f6827e8f3f0d241a78459294d1da604d876901360d3c1a4845907a21f5c3cf841b0b72242414d811f12b91e7e04d87d708321e7c4e147d786920d3ca3147698fe602843b489088f9b116c185810e8f3f047c154895c8ed31da4203479d85f21e262dc93748eef0be49ba47758b661dc618282588edf08d419791c68ed30d241a785bf0ec7115c1e8472f8d06101a1e5c349069e115c1e547278c7e03ec22d916c8d6b101435a8449086610c41a68457076a1bb43f988050fce1c9c397875522b638ec3fc472f880a11fa393c2e305d60bc43ee87d126ea1f5ca72811d0f811bb620284570862) (ReplayFast.packedGroup 6 0x2de01582dd059607a2040c0b70ed9018e218843f09963f4c1ad404d89aa0d8a022ce5900c601340738fc9008a02047ce92550e4d02060158f17097606740168379010101160158f1701ce3f2425d8063009a011472c819d1fc6137c09381751f3a0de491e80e501d61dac7778ec92406024c961888a824f039c7f181270c623f240158f171cb2067479b81b3045212a4372837f237a3dfc8fe83c71d91049e0738fc900c6013472c802b1e2e07ac7ce8127036e4642093c04d00563c5c72c819d1e6e06cc09341eb897606740168379247a3534145930081cf396407380f11f69039e03180e71fc6189c34c40e7802a018c022802b1e2e39640ce802d0c8a0b6421f80e70c5a3f8499d86d70dc608a479b812f09ee47bc0be40e7802a1a9c031804d0056191432182cb05b213b412b8d0919d6244413382691e6e3bbc27b86e109623e7426591fa809b182402686991fc618343098fe109da3ed2026c6090056190c165863f0c820b647e4804d0c2e44e47da8fe10d1e180a031c06301ce3e740bac5031cb203940788eef0dc23ed2073c01500c604bc0158f170c8a0b7432182cb05b2039c7e484f70962132426584c70e063f848fd8fd71eb607ac12481d51819039e72c872700563c5c25d8e5906f2018c0ce802d04f244e4040d23d01e203ac3b68fb51d9246f499d83c31fc1018e130802b1e2e39640ce802d05a6190416c8f3704fa09ec92a8f9d24d21b948de933b01e23f847da84c107ea04f492e84bb1f9101160158f171cb2067401682d30c820b64022826100c6020479b827b01a601747ce92690dca46f499d80f11fc23ed492e84c1265a3f22040c04500563c5c72c819d005a1914321816900be05d47ce822d01023f241bc93e4810300ac78b8e59033a0b2c16c84c909961c0c7f091fb04922e42031c2d305b209f402d827e808b3964022805b0e4d011600a80450032191422182df087210c479b86b51fc608047ce805d01021e8c2c58eef1f6a018c31b84d504ca3f240738f7e84033cdc72c84ef04021bac75287671eb5080679b84ef0d6a3f8c0158f171cb2067401686430c821c8c0788fb50c423f8499d86d70dc62d9498e8eef07ea3a94303820109f23f72310c621077e1a647bf92711f911ad679b804500563c5c72c819d005a099c91186e50dd646f4396933b1fc21f9c02e8f9d0d6a493a3f3ce590e4f039477746b59cb249e48fd83bf1f6913b60158643059618fc16c84ec8d4f00ac78b86430c7e08fc1248fe10c5a4cc2276c4ed26611a6632186411f3d1a3e24a84ed246d13060158f170492091c7f083c31d9112a616982d90b8a09f4900449b85b6459a239c32925450d361b492b886970b54163825483bb04dc0ee425384a60a8c14d8bba84a72e3c1548b9a84270054269869883c7004492340678136452200fd2df0ea9006e19891aa802b006c1a582130242078c07d84590e4e094c235801500ce1a3c82c40158426078c1a5801b02421c9c235845d01f61164129830b002a12a424d84050836479c23f854f0ea6455c3d6834d08e6210400f81bf1e421ad2239c34b0036048407d845904a6084c0f1872708d6101423f875322ae0d3426087ad0952126c185841b23ce153c22e8927298216944d68cad0ff10d3600d896d104e208c4ac41e38696006c0f188c302410d2e239883083c7006c40981e3080a019c4a787e712f5078e00d8889102611ec0f187530eaa25b44b08969104e1eb48ad94e5195a021c49288c70b4a22620f1c813003600541a5834d08f61d4c8ab87ad0d4e0e9423581e30982205c46646a79026214c426884120161d1440288470b8a106435348358662083a418c01506960d341d2481786260bac86c91eb0ae635fa402c2eb06ce20c23f3c98305d60d9c4b744c190a653044dc401f90a632b440b401b8fce084c08e84c1102611f43a987ad0036007c00a880510a632b49168816900b1f9c109811d0982204c23e87530f5a455c00d801506960d3440287f9063a32b408980bd296e26e2402c01f002a48b23fcd15706960d344778321277a1a4423588d48fcf084c227844b023e1f9a260c01506960d34402401b8ff220d44ee8329023e130400d47f98426113c08f87f8906b047442083210426118c00a834b08fa1d4c8ab87ad02261e0c05985c525721a444d6482d88ea057a405c75308fd09c61188270900b11c41d247ff86464cca3f0c46119591f4620a83a08f8f0c7c7f343cb8652130216bd055289e43fa0cad0cd040243f20c9c0bb076d057e33f91e4803f084c08f87c7003e5144227815f0eaa1b1478883ca82bf084c23e847f08ba118423184050326065408e82d70d4d007e227801f11661f44362875529ce11f4454846102be27b23e8cb6913411f1e08f8213002a1f1c3fc87e100ce1f44405815f0ffe106ca73846d0eaa47948ad867f010e20123e8c213023e1fe43e384a909361184737880528a21ffc2a792e305461f42411c3210d21207622694d28fbb42a40ce90168faf427c0cb818523091e7e18f922a8ec70bfca014675865219d234dc69b0ca1130e16e84c28d6b0a444114663805607a2276c3c304a913ae17c92f6896b118433144798636385a1d0c6e91e210d26811834920550dc69a29398869f0c4ca70434986e240e200dc7f9003e275a00ac3a11186006c08e83a1066a)))) (q (q (ReplayFast.packedGroup 6 0x19ca000c03700b200b40008405008a189431582dd05a608240158505035e0b64165825704fa01e401f80411de63ccc124803a808300ac16c82cb04ae00ac1338f571e263f7c751824903f22de201fc02b05b20b2c12b863f0c822e345d68baf17522e9c0f582f10aee00be22684610d3500b60168045000200bc32284430872190488f83a4807718fc3208b7917322e745cf8b97063e11347f34037a3fe0112016c04523fe00dc0008045005e00b42ab8001008a00ac16c82cb0c56095c20280590a0a18fc3208fc700762e745cf8b9708c2113423d80b71c2e1d545cc8b6722b61d4201dc5051f8e18ac31f8641024e07ac01d83c1018500ee5e58bcd178a2f1c17884610aee056a01bc0590a0a00ac0db402f913610648ff402d85ba0b4c1074001800201642828fc6800300540178055025e00041b184d5009a0164a78802b05b20b2c12b8505005a18d46848127007e017c21f889b08720ff4049802505ba4e0a016c059005e0154097800106c61354a78802b05b20b2c12b84d1113600b402684390c7e190421f9255006e342c6848d0d0be246743ae81a115fa303443787a1270e340201bd255025e0d8c26a803701d20924775403780560db2000c015005a00bc0268055025e0164282802b0c8a110c3218439086210fc04580011dfe138401b803b0a0212c4259923d0ed6480c1b280531d1100ee21f8443005610e42188eff006e0fe46df8635078e03bc755403780560f541eb83d91e2624fc7664001802a016402a808b005e0134097802b0c8a190c16584390c820b6421f84bb000213541e384b104aa136c280851307f21db48de803b17223434681813d02d600dc67085d71d8d00ee00a805909760154045804d0c861914097802f0002135425883c70a0200b4073803b07ae0d7a01dc2471d69000600a805909760154045802d005e013409781570a0a00ac3228643059610e432082d9087e095c00084d10962136c280851307f218d43b58dbf1792373c684920308ca05ac12592ad1a9a0f5c18d8270800300ac16c82cb04ae016425d8055011600b4026850500763e2c7e884e1247a09243b6876b1a1246f49018635027a4ab40008ee506ca0f5449f403b80b212ec02a808b009a00ec125923d0eda46f409d82491cf900ee01582d90596095c026803b0986303201dc04d0c7e342c29e8d06805b00bc026805500b200ac78184bb033e00ec7c1808b247a1db48de91fd1d720f1c7d5933b005a390201dc05900563c0c70c802f009a01540978505059618e431f864105b20d8c44d84d109aa3e9412b94f11f5609a46868d0b1a12192431a85f10b8a49548ce8ce11dba1d740d0831b04c62bf460681cf0f0500be0268055025e01640178f6500c60d8c01d876d0082495476e80e51c8101060158f03033e12ec0208faf09be144a01dc02b1e0600ec0cf84bb237a012409e805704d1018e0158f03033e12ec7c1808b00c5015e2678fa503aa3d0a017c04d00aa0164022802f00ae02040788e388117190c21c8641087e18243d780408103067c83084bb0c8610e4320843f01023e4c0ae876d03063e5c30e87ae8103067c30c84bb00c7020491e40578056110c21c8431087e3bec77f802b1dee00ac0d2816d1c5900be026805500b200ac02b86191dee00bc2ba839f1e1900be0158ef7034a3bec09783630a2a1db48c98063005e38b2031c02b1df612cc9404057802a015444d8503009a04bc02c85050056191430c819f036e46445e485f10b4218d2026c059009a015c1c0837b1c71015e7b2837f1c81013602c8055009a1644a78812f00c6015c1b184d11f4a00ac781819f1c820e7c0168fa9267613748e091dc80af141402b8f8280c70e041ba8e3d07023bb4097836309a20e0472484dd070201342c894f1005638b40cf91dd0eda46f409d8e1c809b018c097838106f20dfc7d58f83009a3d92031c12f1c8239441ba837b1c7a013471c405580b21414022802b05ba0b7c16582d900f206cc0318175011612a47168e411ca20dec71c83c700aa09547128e491c3a07c413244a980560b7422182df059610e421882d9087e0e041bf8f031f563d941e3805504aa3ae47d281f10d66099612381d916cd05d671883811e49022e01582d90596164412b8505036601e4169808b1c5a3904124837502ea38f492a827b1c5209945c6408b80560b64165859104ae01e41c083791e063e0c01682692676022c36b92550dc64a3476e406380b2141401581b300f20b2c16c84a904ae2e44260824900c638b2260d4ef1ca112a602c8505005606cc03c8591178e19045e6863f17960b2c5e2844d0952021c9038b6b0a6e130a254c4612341124e3d486a11e210db60748ecc84d309247d5424b84923e4a045c2d905a609f4792808b1f5d08061008229181e14ec60a42298a8614f468942019a2e306429f8d2e82eb39540158e2d05a60b64718827d0117061442b406381e23c0a02cc059008a022c02286430c7e08040ba80630c7e190c100817506d9080600a802b0c8a190c16582d904ae1c0c3148201096213dc0d685248403129429141eb80563bdc1248f5282eb18a499841278056049c787824b1d55049e1248ec481cf00ac78982471d8d0166022802b1e0e3d1c0cb82cb05b206dc02c82571f8209247a3802b1e0e02dc5b381d31ce90166722849300b1) (q (ReplayFast.packedGroup 6 0x2032010c019024615541928323025e04b444a88f11182218410a8137215e42b431487d6803306543238555064a0c8c19484ab094a127400c8895128e23042b78935096615349da4019803207ec07c819502461554192832306520c34261846906aa008444788a511560bc4656844d268d0086010821912190d562aa8325110e235c73788dc803307ec07c81950c8e048c2aa832506460ca4193830d0956129400c856f280a14142618443110e235c46e844d06a9130e4e4891b0a0622d2221c4ab093a191c2a680f908d2110c010890d09b643d2010c2310041110e22188ab0ab243fc31490fa80430bc431d84ab094a127425781bb287e1c343d887ab103a32b44dd4019894a127425786030b86440409790cb0032008413780d5211508162aa830d040907ee2aa8323064e07ec40c43558a7a1dfa0cac555064e065440c8327064607ee145881e832b06540fd428d825e04b410a8159026e42720fdc5550652246c191828b128d06562aa81fb064a06520fdc4690aaa0c8c0fd828d11e224ec08f892f10521f4a146c28b052e24420fdc1fb0c7a03e42aa8323061a0a34a2888b126822452146d451128107ee2348555025e1ec418686690676165a091c555064a0c8c1948327061a0a3409188b113d224544248941040a2392091c3550aaa0c941918329061a18ec26180f908c6048c48d88b5128e23ac17881bb04621a5436791f4824715541928123032b22f4191832505162302091c3550986118c2a9844d032a18242aa8323064e0c3409180190042162c3339399195a1614272855b121a166406a81fb0f761cec467949483f704bc0fd90cf04de42320fdc12f03f602ec84245978aae0b5c0fe81fb20a1162e26183550aaa0c8c3db86d30b161754478458b8f621b142aa83231f0a047c78887d289870d541468555064a0c8c19483271032213c40f8461102a213c40784ab094a12742a6856f107a130c2ac853d1f95154e19d85548a070bd431d894713b223ac118808709f706ec3cc44c384620bd431d830d03761e7c38387a109f50d562aa832506460ca4193830d114a272441b892f11ae0814482428da8a20652102c23101f218f4a1f86cf0ba906562aa8323032a223c1458894832b16441aa85550586065419d8658832b0d54257855506520c8c2528603064a0c9c1868537032a24444f2884312762384176863d01f208c40dd87070d86047c3fd8b69133506562c882c327ce0c9c1948323064a130c18684ab094a19c40ca891b051a251a0cac63d08c2065449a88f1103e230410c8cad05da03e40dd82450f6106562e593290f6a1bec146812f117a24340dd8219032a0812261c9c9106e24bc46b858b12090d562aa84c30aa612bc1948323094a180c19283270a0616d417a85a30b2e14f407c83550b4224444f288e1046211a43cf45b593d2245442489410cd623922cbc93b0b2e23c22d1c8430b2e20622d0c5971236172c478458b85da03e4234856383764e522aac00105f9148e20a94e485fb0bf400c813102660bfc01382e0888704bc09684428967250429e893485fb1554a3a82fd05f212cc14f852289670be4a3a82fd023a0a7c2594555867e04c4099833d05c20064013452385562442259c4b3052623c228ac4550b6a160a124c0a120f2092483642fd90fa0bf43e1845505f2217408e880d10e630fc23186c30d96455c3d591f522e62184259887a8a2704c409982fb293e523c1704503921a273c2cb89d289f722ac9c38994896704bc00c802102660c8c259812f02661c12277cebf0fa50a160978133065a03442f8828489db16c48b044e188da4ffa26fc28b052223ca26ec133025a3f0a26dc9150a7a243226ac711083a4aaa261c8af111e165c45844c18c46147a25dc5fd253912cea2a827c896317e413444a9865606fc10780fb060e0b8411d8212894305040d6449f82c6472a0d4c2db05f206fc0f4832500024c542698e6722ee049c91641a586de406a0cfc1a50fba067c0d49004834b065c0d281a32011110e0d787d710a9016611a849b0c8600ac261805904ad10fe2f8946688730c4410b9170886710cc73c8ce88867047c14d8d40886315b49164401881611ea00ec03f0ced005600e801700290f662fc85f300750f5e1548d6e8703102c35d437b85d64dc419c43758bd2168c1328268842706fc109436d837e0d968d58213841245d410981e886c714dc971435f8d8a456c9f04353879a15541e442d3a2ae1202138c8df072909a6236867284cf116c9c488c904963fda132c5670ac200ea0f3c1e503ce0b82131c65b085610cc33b917700bd09360c6925280af127c11a84a1092a015a125c30928624e748ca8547007500fe27c91950a5600fa0f8c52b09f600ea0f5c2eb044e51fa00ac0152909073e00a8e6083670054a4341a1802a39c204cc0150131062600a8eac830700542d04175802a509a0b6c015250d057600a941c827b0054a14413b802a4a52093c0152515039e00a8562818700540c440b7802a1002052c0152141024e00a8d82811700547494089802a0222040c0151d1901e600a8f2680c70054729405f802a0d4a02cc0150499015e00a8e2e80ab00547134053802a4f3a026c015278d012600a80a4808b00549124041802a47ca01fc0150cb900ee00a84b0804b0054012403785f21da2016c46d0bd2) (ReplayFast.packedGroup 6 0x51d400c41318bd2396a00cc131003221f436b81190f8504c63598863003204c431f829b10ba0c14723869880331ad431f813310c6006417e8513061a0ca442d886b10f2220c439844b1fcd04ce099880d04de220c23486e3062604bc19c87110f5a0a34334885b0ab221e2137c6b50dc62034189812f02660ce438891570dc219f421d8873219e2184240826f1c7e44142f4886c826704cc43c46e3826204b417382e910aa15ec3e14133844a04ca370c2a910f510ee197843a8d6b21f440686b310c60c4c43994a30d6a2154a6d88788daf1ad442a83ef10d51ad60e581328d6704c4096929300311a9e22583b68ac71a8ca70443ba3ee17ac7bd856285a30b4421d86788d370c3ca6d469985222182347c45106f519ce18092e08cd702cc91d4639889a0dea2ccc1830b3101461d4841908d60da4028463382ca08322ccc4590092458226ad36f02f219ca0d0c149034109de13b827305c1002e027806900150db62dc863285970c2ca5242858626538426a94da80b30cac0df8209059612a48d580590c72155c31b851705b60b8417d836d0d5a4df432e866b050a1662335ca1114320c54a5190ef21b10a1622a8285171e2e5c5ca831508164362142c455053630fc5db8285176919765cf8a2117d22f842c5c2851e210db619581bf041218e416582db05c20bec25491ab00b218dc28b865d06da2afc5c78a1117764df45de8bbf064211a422a80a129c649bc3908bb486db0cac0df82092356016431b85170cd6162c9be832b037e082416584a92356016428b836d065646ac31c85570d1e38cc77e86c301c24132347c32b037e08248d580590a2e0a6c5cf466b865606fc10491ab00b206fc28b829b1575197619581bf041246ac02c85170cba19ac14e8aba8cd70cac0df82090c720b2c16d82e105c612a48d580590aae18dc28b937d0cd60a745cf8a0d1c663bf422a86c30ce30384084466b853a2e7232ec32b037e082431c82cb05b60b8417d84a92356016431b8517157e2ef45c78a1126ba4df45df436d85362832165c32b0c860b2c1b6464982da1d7231cc32b058a08ec1b64637861218fc19581bf05b647341b6405986020162315c46d0bd219f419986768c4f112ca518a150f9a02b4310c29b172513be197928e886f10dc27741e78056079a306c0fd1ee50dde340883a8273140409c436f86ee0dba276c2cd2081093610c860c8097012c126401588ae13b2008c0110029187e19191ca81030b3c0404619886629a2122c02b1ded07661768244839b07640e642bf8c7e3c2a15bc2b7057d09ae31e826a82770cac09d461785da50f20aec32f02b9184e263943a8027004c98c460d85ea3b6a303c23923a9180e2638f808b870c8c96042dd86124552052c32f0149020616e80808b6b11b41ec867682bf11b400ec2ff065219fc00e815e8b4719f487b45a186521a041084599977a162e14d8b9c8ac704bca3041338ac604c40969293026506562cb906303f2438a099c563026604b40f641338ac604c4096858b02660b0c0f441338a6e00a40988133032a155631f942e832b04b4098857b0aaa0c0414d81948b1714dc2b18131025a07a41848307060225943ec851511e515ee18381e88ac751d442a8019054a225a2adc60b03fa4e622aac131025a07a22a9c4612781144e19285128a070ba475044ef887a0e8c1fc44df8eaa217a26ec2e908a6042226dc5591c65130e28484ab8af64e620cac19511e50ff622688ce850b1b143aa8380832b12ac0978133120a2454261819509b61d4c3aa91570f5a1b148ad91492822026c2c8828511fe117ca608819065a0ff47c6891a87fb04bc09987450b8a09f2142c285075210648b085f1103210ac30f83fc89b70654227838111fe0a149f58818832b0cdc0ca44c385522442259c25702fe0952255c4ab05521fea255c4ab0fe912be19b92f88957200417587ef0956087c3e493d70f7a118c1b387e2895712ac14d87ce895720040978133052213743e982c304fa1aa42e285f1100e3a043f44409a31a1022221c6c51e210d5623191f4864f10549e2428da57e4e62144c463082a0856226847a840b0ea420c92b683f70fd420d419589be23c414d89208247118c010c2f506cd006601080190aaa0b0c26e4021825a155416180190266095404d82570b22008409180ad052e277c75f87fa824700640968555058604cc2df8256804300642aa8323058604cc096825704aa16fc04d8591128202b427740198aaa0c94191849d095e04b409181950c8e006401085c303f6225447888c110c2085409b90ac83f700642aa8325065207ec48d8289116907ee24e84af032a191c01085c30aaa0ca419184a50c0600640918325064e04b40fd8887117a238442d81370b96430a0fdc49d095e191c2e181fb101a215443d885d01f211a417a856283f704bc0ac90cb21ca08542e588ae804300640ca863b024615541928329064e0c340108205116a223c4078887114a2154178823101f211a422681590c9e07ec3d087ad0e0e07dc3344205804200642aa83250652081448d828991d60a344414205804200642aa8325040a22f4144885a840b00841028159042a07ee091812f219e07ec8654205804200642aa8327101a081442e41fb804200640ca81230aaa0c941948327061a12ac252812f025a18a42b787d70886))) (q (ReplayFast.packedGroup 6 0x212c08d8967081626cc38f829b122d1c9e393840b13651c9e202870187521a6400c93bb2969157e20a89e087c300741f0841312f90f8620a801c878f102c4d742bb881620ca159c01d0566104c08c882a8567113431d80f908c61a3c36782b301d21202159c11f0826253200ec3e1003a157c38083c7023e18f4226877f0faa11341a383450c7a118497a82b308f61d548ad864f0576183c2478489090e0a6c805829124ee167a1e3c55f0e020f841e387d91066262431e844b0efd0f1e1e3811f00390f1e2af870108c218f41e38967133e112c393829b1096245c154829113c21dac4a143c78abe1c0400e87690f46118431e8341068e0d143e9844b08ee1d4c3aa870b0e6a0e5429b82cb078e0f0c7b047d3815a0a6c47c47a38abe1c0431e87a300391da600e855f0e0218f43b487a38f4625423b4c0150ed11e8e225877f0fa91c0600e83e1134e1e8c38f890705161ebc498455f803a0f842af87010fa627144d389cb1382116c0af87468fb717f43ed8f44815b02b43e647d3803a157c38087d30fca27844f3801d0fce046442247e788b603ec236863f0752111c0af8963052224f42fe8f450fce02cc3ed47e786265124225899c8fcb00743e987e50892112c2af87010fce1fa415489508fd3057c4d147e78896267a3f2c01d0abe1c043f2811f0552259a3f2c01d023e1f4c00e82a912d6116c31f80fb068e0d1408c882501f2118c97a82bd289202cc23694e5124617f47a283a9088e1f6e1d184028fb3046400e47d387c200742af8701136e26cc4d787d30552255a3e9c01d0f87116c3f147018f461c0408c811f107e2094387882e8f7f1a2c33b47a39382047c3a3c2a912b5157e00e83e10abe1d1c3d187cb0f7e269c2d0895a8f7f18ec22687bf12ae1dfc3e147cb936616844b347a38f461efc4d947a38f46263c38789bc8f8b02cc27047a38e021e8c3dfc5e90d311e8e08c88328e8f272c00e855f13d61c043a3477f868e0d1407c846325e9157e2af94370cfa268a3a3c11910a11d0e341867d12d5157e1858341068a50dc33e89cb0896479c29b83950e6a157a349c47f0e621d5a00ec7f10fca1fc400e84610c7a0d1c1a287430d2604743ed47438fe2007423087470efe1efa349c6930f7d00761f087eb0fe20d1c1a18345101211b43d187bf01f2118c3e287db065200743a188030cfe19dc97a8f9b07e23eca3a1c80907c21fac23687c50fb600743f887a30f7e118c3a1401d8fe21124226801d10051f163e287f68e03118c38047c590121fc423f875f0d461e8c3df87f1069e1f14189846326fa1f2c10f8339056a1f9439347a3823a1f6c3bfc3e10fd61ab43bf47478c7a1c9a3a1c63b0e4d1c0607c8345068e18ec22687010eaa0852393c347068a1a4e07c92f487c30f8405e8693017e02cc3e9469382321a4a204c44d08121c6a349c3e1023e02fc05e882510420a6c3b4879310350f863ec87e70d260f8408c811f10490f863ec8343068e117c1f087430eae11ec22687e70d261c9c3a3830b0b461da23a3c11910951c9e3ec845f06860d1c1f087430eae11ec22587e70d261d1c35183d50fd21c9c14d87a31cf623e23d1c1190f451c9e15487268fd3046441f4727a9c20a4418a829b0e4d1f9e22f8343068e0f843a1875708f61f9622587e48e83115c00e469386860d1c22f83e10e8e1b5407c869302260af43a0844b0fca047c4a847e388e200723ecc7f10fb21a4c3eec11f12b51f6608c88388fab046441247d38f7e4b4c3ea47cf823a212a3e4c347068a18f4232870a8f87046c41947bd8a0e186a3a0c34706861d023ddcfb70a391ebe2f886988f47228434988108f3311a4385470f86820d1438746e5936e240427389ae8d27119c372869329811dfe14887d48ee314ec1a083450a191c3e17584510e1d1db61c680528ed708d47b3470f8a761c3c71d476985520a6c3fe8e7912251d06347874107c11d9e059935e8ea303e41a3834508521b54089472d8552279a393c91d12921e4c4f347238a6e4622390c95f0fb61c1629d85828dcb0d1c1a180bd07c11b8e17c921a8dc30c142d980dc8daf1b5c88e837322591b5e1bf83792221156e8ab87ad0ab51ad610f890e8d6708d43b8401980a2116407d80188d330144235845901f610641d483f900330dac000928307160e3400c468f868a0d1c380415b85ee056a33ac28b052233ea301c45702bd12fe28c813f229e180c25f81c30b4e00ea0c8d0190322433a324c0ef1fd916d601e81528b331c5c39c8461089a11f2289c33322fd13fe27f87a6894b1a0433a449d8a761a3a21dc52b26450f6627986230a390dd626782fd8a5a00ea00cc0190b31007600c801c82bf00640af42bf803216d2137c0190c9107c600c81f084cb0064132426780320f6201fc019007d092e00c824a83670064133419780320dd202bc01900ad062600c81b28133006404c4183803206220bac019030505b600c817482bb00640b641518032057209ec019027904ee00c813a824f006409340e78032039a061c019018502de00c80b6814b00640524079803201e2031c01900c504be00c82be80bf006402f405580320152029c01900a5013600c804c8093006402440418032010201dc0190075009600c8024825b079c0a84019825a04bc00c87d70302129424e85208267062c0cb90028033) (q (ReplayFast.packedGroup 6 0x2419a8641000603f402f87691cb6115c21b9282807f000c05583c7003b0024001805f003a02ac1a383430106258c01f89af08be1aec03d87530e7e0f7c2e289d1253a087c471403f8006017c0418963007e0a4449e40838552017c4af812f129900fe356826880131dac02f896b0e5a000e3b5800313b6007402f876b000625ac17480ab089e00fc476821f06223a8404d80090b1e47b2004c05f0ed6000c4b58015001227aa01fc76b000609a407e801d02061d7401f89eb0c7e115c2d889a304e2163c1d48419002a4a0c1a980af0ed901ee00e82e90156113c07b8347068a4bd415e91ea807f017c3b5896b00131c3c4d1400781664cca001c03f001209a402f80ab0006396c2f485eb00f603b4003845f12ad000e134800309c2034404180ed80be257c1488936810709a427080d1007e002402f801d000e1dc44a8400785221c3c4954003807e0024001805f015615b403d845f12ae001c4d5407b803a00fc00482f70c7602ac22780f7068e0d1497a870b08161e844d58e3b131100fe13484750c8203f41a083430cfa4cd422b8ebb23f2227416e852b0a9e134488883a3088e0a0c1d692208013000c134805f12ce0a444a185eb1cb6275400e805f12ce0ba42b6877511cd001e28888d280071c4c362801d01560aec8a4809b0e2e1ce438a87330c1209a4227834106860e0461f8003000e17a400a89d51cb6245c78082651e32260443f84130a160e0a003c76b1366115c37240038e261b1400e80ab089e30fc38b873907020aec891915b0c12124424780030912121c24687190b3e001c4d5870f0e9601ea003c4890c12123c055801d0e2e1ce41c0876b090e1c4c362844f187e456c38c859f0f0a1e342ec86b70576452401f8009000e17a420c808320b603b47f442bb8e2e1ce4389915b00be02ac00e81030702255c27083a908320f844b3872112a10ad619785fd0ed109a600e805f006904be05583410686141c349838280bf0074097805f007e047441f8771105d04be00e80ab089e03dc1a38345025e09a41df874108ba4bd2134c76b007e0474428412f8ed602aca28841108ae00fc055874102be11d415d405f8f9e00fe00e80ab089e118c01f812f00be1dfc23d863b057a1d4c3aa944922ae1b14059842912ce02f461f91f51366245c4a181f18bfa1ffa02fc03f0156017c31d81f10abe00fc4d9812f0156118c27087cb016612048ab875310be267a0f8c40b0155017e00e80ab089e118c07b805e825f00fc05584630ed6007422780f713d618ec02fc68f0ea100fe0558463003a113c01f877f08f60af415a875528921b14338403f80be0ea422b84050daa1d0c236853127b60afc32d85a9007e09a4258812e807f00fc0f883f8857f11b416182c90cf24f6415f453188da0ea422b863f0cae46542dd82c305920afc29886788e871b54055876b0e8610464f3841113091d0e00e876b0e9e2474177805f0156514400a89db21ee25ac04d830906263a8411288b68dab10a43b587430f32258c33f89e6886b0cbc8d844298222007408188f480bf1f243df80ab078e1f2420280ab08c61dac00e844f01ee0d1c1a294510faa10a436a86cb00be25aca6089b680bf16c422b801d0156113c33e85a3266a0b0c171810901360f3c1e684d1086a19dc33c852b00bd1f5600e80ab089e0af446787d484e31dac05582710a7e14dc45b830923cd1f562d8876b068226dc33e85a3266a3df416282c309a2478405b47c98f7e02ac231876b003a113c23d87550d8a115c3e48f110dc91f2600e80ab089e1dfc15e88ce8f7f04443b5801d0156113c08187990efe0af4a248121077e02f44db4799882a02aa1dfc457068219fc3df8f7d077e3eca3b5c0ab08c200742278347068a4f343a8c75508f91c9e07791488b1f02ac22f8461136d065e0cb858f04c9139e2f685e300750b460e2815c8157263c39380fd0156256c00e82e909ce272c18a89bd0536241c16889c50c7e1d4419c94e1043e0a4445388d922ce24c23a8c0ab09ce272c4ad801d08a626f414d890705a227143a7868905d203dc38887130f921b144d381090e8f026c00a42d189ce272c055895b062a0074229829b120e14ec168837a8e4f02ac01a801c8e130ea4a254563862a32b42b187b8815700740558453131d02ae00e811d1072139c4e5832108d218f407b8347068a02ac38487510d861edc05980bb187e24c44838f390ffd02ae27389cb01561e62273c76b138a1d1c4e0945112b619f422b84e7120e0a1c39347d3a5de09923dfc2ff0cfe196a3a3c76b138a11c43a087468beb4c140ae452d865e17d433d43af875e3a12168c225043e089c45388d9230e21d2097c6410cf20b44161812f088e14b48ca47918716151c3c847a38a76087c1bd4799823a20e23b5c01d137a1dc44c7476988e21efa055c0f9068e0d1431e8798803b00743f887dd003a1fc473c80aa8e4f3b7c498411788de014c08b40ab8536241a00ec0ab003a104c3ef43e188ae16c4273835285fb19b401f42b386d652d2055c2b3003a0f8405582fd0826260217ec4050616168c2058051136d02ae1f082b3003a02ac393427186820d14225827110bd02ae2058413080a02aa028c30b23ce18fc22c80fb07521a64028928327b6178c17e40ab8616479c2d884590f9a02ac4b883a907924f6c1ad47278e4e) (ReplayFast.packedGroup 6 0x1ab443f847f10fa3634441c2971a7521fe20984151b0121f635681190f7e1dfc3aa86c528ee21ee14b8879a99629823dfc77f0d5a178c19a806d015e0cd40368149061207a40f682d50a92097432987be90ef0464a3d4543842e150c31c487585360a4463a486d90da21ce148861890db14441488a6c90d70c041748341052220c46b84863852228f242ec31110b9218617382172951217610b925a90b70aa455947478e8e452242cc2911add215e1548a4890ab533453e485394fa29ec9d18a5090a329e43e38a7e909f30d43e38c3a909b1f1c67c4849909229fa32ccda50f8e36b22dec3050b7a19620fcc4e905060fd486d81f921e1212e29f82190af92126530832714f5211e1548c50908b4e24464845b1087133c415854e9083379c0438dec907f0aa46f1483d855237aa41dc44d089620e61548de88b6f3c042db803a906f0d5c9c293968307060c3e6482f88d6467441794b49063456c418422d85f608d43718ee7008a034c116933283230bdc1b3418b8322068c0c544d588da47dc26a483382ee11ac0cd8f4509fa3abc2014831a6c652ea417d19d290520ae32292ae894311b40da85a10941209e23582fb0cfe17f4909843a85af11ac7a2946d04c906560ca82d6904b34d41d08ab29043104c20a8cb28adf01140f444f18a5613c42b7481f899e097240ecb9b1e22287240dc1c31d35206692f83f901661014a24440388da19b42014817882a37a240ad1f51a9d204631f8810902717f430f481188ae4a0a25ac5c50aae12d2407cbf117d61f1c5c340c995720d545bd406da5d6032408b838d00d920362639356901311b47a24807968a53946ad480597e61de45104803a7460e8450f480187e20e7c23947fda45e46b427e92b88ff71d6439983848fef1fdc52447f995ea2b8c9d18af28f0b11b472f81b509433edc3c2400f801e128492447f794961c6c51d44a18942045a3f8d19d0fe1128674a84a08feb46b43c247f18f0a13d40da4785836a1e140d647ef836a06b4266930e8f2b35d4a728b5e8dff11b43ca919d0dfd1fae26787dc8fd30bc452c47e7837e0bec9b391888fcb1c643258a970a762aba324d06f01e219223efd01501d23fe207fc325037e0bec8c487d5021a152a04ac0ff01291f768c581ec82f304fc745916e82ef46749b7817702f23d8a2cbc5971c2d1f6e8789035031a436a21dc7d503de10ec2a5418b8316404a3eccacb15721f1c56247d583de134c0f447cf889a112c65f42bf8196011413b419784220b3401685e9273a065c15f47cb8752106497447c9882a36b23dfd1f909d217cc132409388da151c2a4809304ce476a3ccc315061e2c72273c46d0cfa49320f9c77f06120ea487b81f309cd1e3620c83a908ae0c242d88015227a479a3c5c0a115c51e16266851c8eff19f444e47758e1246da3b8cd8519fe29fc20983a08e930c2422b846b1e8a15842b380410cbe4bbc34946758612115c1d4846b0be617e433686930f22010432f41f38d0e07cc22b8352875f0b941a0435788c60d5a165c46d0fb5030e22d83070186159c165869305fa0eba0c4c46d25720e942f985f907161a4c0c445e38e9219d42f18d428edb2bec595871b16511d2633a87488ed7034c06580248e930aa414d8cea8bdb0a4464a45e38546337a125c45b0bda178c1254675852e19d2116c5ff0bee08b2127c02b049d01b60678053008a01b23a1ccff1b5a4e8c6d745e38bc618743a146d785220a6c67744e7a71a139c8f343498dae0d22028c41900a1139e2a4854709cd1d0e34982ca8e7b0ea400c94b48e770a6c69a470188321c02396c5c50d311c8614d8b068e1f1a24464470ba6de05e423946e583d207b426391428dab1714a07820c8d773c4468f46b7827e45bc0f686531d150e4e1c983868d63116c33e82be8d2f113c2258a8c8d2715242a3803a8d1f16cc715467988961f1a33bc499254109ae2ac81bb04d61e82244c3150911163e54d8087145d14c6298858e8ce3113423e918d270d195e29d853d189517861488c208bbb0aa414d8d1e8abf167c3c5855e8bb3190c8e645998b0a002e2ee87490abd000e001800a8b1f000c39e455f80061cea298c0030d2d12ce0e0815c89630c4c1888aec89230a446af448fa3ea2992210c5910c9507668ad863b288a482421081d8891b0a4464744898622332a06dcec122ce036a243cc5b07de375211dc23b153910a61788366882334747888a9a84771c6c52a4213a2ea07a4109823b03cd0f8605985c50ffe31f21efc7931bed0f1e9ad8752877f14242c043ad8ffe52fc30f43a3883a108c2df92e3079e14dc93340b78cfa4e7433b85e1016d0e0e180813f046a12ca1a3c17f04ad0d1618a821f229a32b21a1c5990a210d0610f831123d90b2617b815b295215cc7ea42bf8906092a15ec04f00fa0aee362915b04e3000c17b8455209a042c71d808d00621ac2134c3210c7a03e48ab87ad24d61c1a097c2f9046a1de401f40ed808a4e0a068c5b30d0642ea055c2351e09020e22a86c30f42008c2c1407b8b32477a02fc8ad10bd00fe36787b10f064b9c00ec5c501661ffa004c2eb043e1e92001c01d0156105401f8003003a10141348009066a190407e83a900f617e402f89e108ae4a0c1c5838d0082099c08b83590791017e001899d00be258c38789d080f700fc00e840504d2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2cac0f98b2683f3028ca0081f9063a118c41b847d00fe01f43a9915702260b2415d835988c6500423e875322ae0b243aa915b23ea0bf66a2938718390b268fa8d3a8577072ca00846308fa1d543a9915723ea351448f8d41057610a45308e7919bd07e600480a316562c845939401015217a40f9c1f30d3227e20f9c7050f521ce4a49847e81532cac59494e70eaa456c382876d1cf227e2051c46d0012028c64e8ae70896118c23e87530eb2455c34f91f51912139c7a28ca50aae328c0548bf90a7e15e42838c9a8153118c225847d0ea6455c8fa80ed1911028e00480a30152118c18e846d1e8a17f427381f91b1a07cca7341f988c60c7442f81f38ea6455c08980b302e9062628380e5070903b62fe8748815311b47a285570bfa139c5908b271652539c3ac869f10961d2456940a38012028c05480ed1b1606246a040ed88c603b42ab81f308fa217ca73844f1b1a014453941f38ea61d648ab869f23ea30744258d3a81db00b40768d431b1a062605d86a681db118ca7387530eb2455c34f91f5183a34ec29f8219237634e2054c64116422c345938ad30a7e08643f689f901f6116c18580a90aae0bf42cd8405086e510a054c297165200b633e802c8147002409880a3083a112c5908d3b0d9a3632051c1310146048406185e2814707cc18e846308fa1d4c8ab811301660c24236812108b6043c051867b25720b3c1b593830091028e2fc85f30d2619d49c440998f9a116c0c480a901460dac076809883e704c40cbcb0d052e2ca20bac39f24bd04c633e8196801f27e461f8afa80130e54356800903e61f3c0078175023207e40988cc11482118416441f98522324a098c2eb06ce11842b1400f8f9e1ab408c81f9001e04c41878c8d17ee0fbc51e413186b204c41488c8c86b3288ca6d8a4682630fbc1488bf6801f07e414183350d5a01b42f681310bda003c14d835918f5003e2ab829b001e0d64640400f85d61e941138291001e2dea0fcc6ad02eb0a4464b4009872a05d400481f90d5a165a3e5c29114dd1efe1488c2a8ddb2acc63883ef1bd5165e22687bf08c21f1c23e91e90f9507e60fc800982ea1ab41ca81f3023251eca3586ed0b2e04c42ab80090f961c5c39c847f08262a1462183ef1b651f2e42e887c80130c4428894db00121c5c39c8c3d08fd165e154889f0e26456c2cb88588ddb046435686ed10ba0a4461446ed8e261c5c362873908fe104c5448db716d2311a2cbc0871c76211a0bac39503e605d42cb88770d5a1efc23087c708fa1d543af86a3023221b443586ec8f7f1dfc1488d728eff0c4410f85110c721c5c29d873908fe1da62098db88dbb0a446bb459782ea07e60f98877072a1ab40fc82911ae107e63e382911af105d60f9839506221ab419a8e9500da1b7415481f9026215842b3841906b205d42cb86ed043e507c31c46ed85360a4467441f985060cd43b483f50d1647e40fc8557082637240048db48dbb0cd403681190d5a1b7409883590dda21b4544871708264d0a376c31105d20a6c6978d0b043e104ca6b83388dbb0a0c19a876907ea1a2c0fc8413082a37321acc4191e024f4c1ac82648b2f46fc36e439583e650041ca8c9d194e165c654846108fa1d548ad888b0e0a328a2cbc335023228fc1f78bf900da328c17b853b0e0a0d9c3d484230d421ce42868c3f08fe539c1a88c77080a4f4c6524427a802363c6d78a7d187211841b04395884e1ab41ca81f32802226408c867911260c5c34388510752106441786ed0b2e36a2376c2f70f8e14ec38283670f52108c350850d187e41341a886ed19fd19e66d787c71b4d109e1ca813108de17a41d48419079b0e7c1fc439583e65004356839502320f3432c832711250f36a008daf1b221f24424847f0eaa456c3828da8872b1ab40f9833505063a543b483f50d1621fc0fcc1f920b907ce0f983cd072a109c08c86ad0cf2218c230844f08fa1dfc3aa46798d5a158e1488c98884f0e540f986ad0bd910961548cda872b0f340f981190d5a19e43df88a1072a1184212844b145a158c54844258f8e21845194395862228e454b8a6f155e0b9c0dd885d089614fc1a087110e26108c21284270e6a1c1c1ca823106a2297c22b87ca91431e3433c47bf8d5a1e34174844f0f7e1f1ca54821710fb0a4461247bf852230ac21c8d5a8eff1b143a3467982320f340f9877f05522acc555867915251dfe154844f05361a243a78d2d0f8e34d21e6c3cd0d5a1dfc0f985ed855217b21e6c1f30efe046435687bf07520f34447885d05521c5c39c847f08262a1a1e6c457053621f4154809b113e1c5c39c847f080a104c1e685bf1a11227e42e889d8522309a447c2a9146921f618885030552087c42c41f390fa07cc64e8ca90896118423e87550d8a223c64e844b1952118423e87530f5a1ab464493290f1a3292421c45b0d124e2442188c883e7046443e889d03e621f4427c44f109e22645b487ed0d8a36a43aa949a912f113c23f87530eaa1eb43629477112e36449e28d3a912f2da443c9329187507ce43e81190d5a225c2f181f3113b29cc225885083e7113c08c884d074210140f9484d909a33fa44bc78d112d22666c887c71b15225e43e88958d121d3a449cd410f8e351a447cbf916d2222e08c8a3e91131d543628879110e0a2c528488796d230fc605487d8efe) (ReplayFast.packedGroup 6 0x4c465381f90c120b3c51f871f18ee0bc4328864f0a72002a167c7190b0a01ca0fccca7118a32a465285c7274631dc0398e79147d01ce245858300e601bc29c85410a6104c604c800915ce00b4654832127723274225847d0ea6455c08991f519121d6439987550d8a04c20c4c0490f9904c60598ca90642112c2f385c51c2e155c95c835d193604c41678c771e22014451f41318826328c0c48ca4813300b40048099026207e4226844b069a504ca3d87011bd90d361a680510896113c20e8a91068a1e341738a2c869b112c2278051152d07e60988099005a00241a681f908c21f1c23e87530ebe1a8c42e82a5053616542ad807b121e18d43808a5c8c6b1c7c090459588c211f414d875522b61652318c3010d8a4524148809b10621e2458d459596b62c1456d86310fb107e61a68131013200b400481f88ac72ad45108a3914de297c7a4813f046a0c0481d41f9862207e4231847d0ea61d543af91570d8a456c35191f50226217415284350ac618d414d85951a6e1444698463598da1dfc6394595860616547098bef0c63511429b84b68b2b14446bc8bf3046a04fc77187dc8ac72ad42888aae886b03848a441f986222d8c5a281f916b90d360988311013200b4004834d08c611f43a9915723ea044c14d80b3086a525c2ad85c5121e1f1c30c856300a229622b1cfd50aae0b3a21ac131001200b404c834d08c611f43a991570ebe1a8c14d82a510ba47d43aa86c50e8e10d40288a5e886b02b41e9ca2114721a3c537434d869a11843e3847d0ebe1a8c42e878d15b50d365a28b5d069a0144503434d8fda1e345704131813200b40048131089e112c5908d910e0229ca005c5410b2a002a167d2b9069a18fc78083050b6608d41e99333260a095c0cd8729059e47640a386310c6a00ec739865507cd04c6098831f0bce171404c800907af1a640904131801200b49dc847d0eaa1d4c8ab8099165a36448fa8d470be204c46d7867118760f5c34c877087af17c418082350ef21a6453f41318f1a213c0288a7e81330264098844d089620e4225844f05522a4c05682bb85363452098c099001204c423087c708fa1d4c15d83950ab601ec165c2a91c1d0aee04c8131005a0a6c3e3868905521d3c6964131813200b400482bb0262118c23e875f0d460aa470a85111c210aee01680990d120aa43a7873a82630aa45b04099805a00249dc8099089636446c6841508fe1d4c3d68cad1b150266004802d01324ee423e875522b619e432c93a3109a03b673c812081870a8c67f40a381f6211204cc02d0cb21a243a782a3109900b6051802d08c60c4c04c80c30f9e11f43a9875522ae456c08980b30db20a6c076813105d6511432785370b220a9415d8c8d0ede31ea15dc29b02620bac3388e3b05761dbc64042bb90ea2fdc25e8b7a8263325c3b78c8481db0a6c1548c95086a320a061c099005a028c07680c30bd204c434c947a82630c4c231847d0ea61d543af915722b61a8c08986d910ba0a6c15280b302620baca22864f0a2214dc2c88c4f17a612f468941319ab21dbc68b40c38146026441d80c281db028c016844b0186118c225847d06260aea061c0a3005a118c23e875322ae026436c829b08fa1d7c351885d0eaa1a2c8fb80c301da18644358ce881db14441548d748133026407681310ac632f2098c2a9014503b62b18099005a028c14880ed107e0c4c23186b50552211c5498d5710ba03ec38891570752204408980b3059503b6051809905220aa40768d568133028c016831308c6112c23e875322ae044c05984e1013200b4231844b08fa1d4c8ab80a30db20c4c08980b30ebe1a8c09886390bfa0cbc1eb82a919a90f5e14d834f07ad18e65fb94e1192504c604c80a3005a118c225847d0ea6455c36c80ed0552325204cc0a3005a118c225847d0ebe1a8c42e829b0ea6455c36c809909ce04c46128c090d6a49845134099814600b4231844b08fa1d7c351885d06260a6c3a991570db2044c0598099018617f419783d785524ccc60b40c38552309a04cc02d0146112c189846308fa0a6c3a991570db2044c05980ed07ae1ad41548a6b013233aa046c08d000502660618098805b028c004802d15d618e45a18b3f0a221c5c39c847f08262cba31cc2a90ac62d02016c0a3001200b431c8af505d62bc471d87a90e7211fc33ac41315d118e62b185ed85522bca2b1c67d04220b0c2d1402d8146002401685628b6f0aa456e459785522d7a2a1c3110a85158e18885630b2e2d6c2a18ada8b2f0c4410f81b30bda2b7c3af86a310b9158e21b844b0b2e16dc5ad856323d247222dbc31108da06cc2f6875f0d460a9414d829106722b245848b1b05c608d4354813f170a3d140b5881b0b6d17b623f8413166d165e10f821b16b62b1417585630eaa456ca22864f053614dc2c884bd1609158e23f848388262cca21bc311072a087c15481b316bd07e610f81b38a7618e2016c0a3001207e4236802d09ce3d142ab839505522b7442e89bf109500b60f9867d005a120c2b081b302410e561548b5883f3028c00480ed026207ce15482911631028e00480a3280207cc64e8ae708c611f43a9915723ea32248fb8463194e328c345836708520abc63b811301661dba0f9c0a3280200240fc82b503e60c74231847d05771d4c8ab87c5022507ce2fe82b51642)) (q (ReplayFast.packedGroup 6 0x1f44515423d865211b433d85f910120e941c582670c2608f40a181ec847b0ca433d833d074a1fd4222838b071a005c11e41fd8d7e1a141d4837510020ca4236800105f2161c3bf846d101219ec1d285f30bf20e2c01d85c11c6e184c25e850508fe1d6434f87550d8a07f439487a50b02086456e829715a11e9629d853f15bd07f623f87590d3e1d54362844b063a53949df85a90f3215e40fe85808f3314ec29f8c288d7f1a141d48375100211fc3aa915b0d8a0ca423680010cb20be42c386bf0eff0e6c201809700b6009ca5c46bf88da112c404867b074a0e2c13385c10c2612f432d94e50cd75264566465b947a2da45fb43758d0a0dd42c3465988961fdc1d08c850e0a32022c3c32909410dd6236882f0efe0e7c404436b865217f440488132666159c75740a780125144053425188fe1d54362844b0e7653942d440a78cb2112c00480a703130474a45840508c211f43a9870910421f1c24140c18c7e09441c6836b0311029e004811f0896029c004811d0b0e03041ba45a98c322da461243758896118423d87550d8a0bfc5ac872914024f141d08b1706ea2c12060c45708c211ec3a9863f087a030438445878896047417f87c701220f9e17f844b15e61cec4f993c507422b94571837586464b8c2df823502c3095c29b802903cd024622587c708c211ec3a991570c7a0f5407c91350cd64b9c305836906d6013c1ba838902c2024497a4375804e20420b0c457089611ec3aa873507120e2c97a80410b0e197c1d385370d7e4b1c1cb40c186d6009c1f340a78012047c32c847f0eaa1b14004811d0c7e112c0b080c1155e2d741d08b6929ca34c46368d7325c616fc3bb8323014d058631f844b0d4e1b8c52683230742321c97185bf0eee029e29b8549014e02bc014822c8183058432c83a908ae002408e846b05fe18fc22580c10e9e465432d85370b5200a440883e707360dd40ca8501025a055650383a1161504b618e88188183196423f87590d3e04b42ab923107364c3c42588110052009c29b800d25c60b6c0608155036e2dda3c8ca6f16d230aa139c3a119dd04b600482ff0cb204740b0847f0eb21a7c225833b025a118c18e93bf04e614243c885370d9a31c402f8ab28f234b8c41286cd0a7e0a8c60d45099892017c545427388960c749df94e508fe1d5c34e87590d3e0ea422b846b0c7e1e4416d83e71032142429b854904e61e64280803b0bee353c3668d768f33112c0da9011179a1b3440745098b8a115c17f865f25c61644412861b0a0e1422096c47f0eaa1b141d484570e92281c3cc82db0742003458592e30b7e4b6435b8e97025a095a284cdcf151614241d08bcd0d6e34323ccc47f0eaa1b141d484570e92281c16d83a110222c2c1c685bf25b2029c3c4c0af00491b3628391bb03fa15e20b0c6590752115c004811d05fe112c3c48161155e2d741d094e51a621b346b9478988ae0bfc3538a4d0742321c366c5bf046a4d320b0c6590752115c31f80090d9a1e640b081948d9b18fc22b83a908fe1d6434f811d0f321b342ab923107361fbc425930f102243ac16d8b768d9b1e24366479988d61dfc1cc836b004e111a3c4d0c52962414a366c47f0eb21a7c225884b0d9a40c418e80e528911dfea4194b48edb11fc3a987ad22ae291c578867907424b9c3c1801d19011d265708b69140d10f63d6915708d64ef4973843d0f0519ae230847d0ea6455c23593bd226a4b9c21ec43d0cd51cf639e8af313e64f143e88ae509d62b8a39ec7c728be2d6450085cb0fa22c5c2758b048e77112c230847d0eaa1b1439487c7159a017c4f9472995b62da450046e395ee301c526846300bd1b363e38b61140e2b841d08b0b0d6e0aac3ec46b5843a1f62353cc9929ca2bda33ccaf129ca324a32cc6030011058686d839f20ba44a487890490fb60582212c29b0849195620994888c730a446ac463581c2007a26ac83309a918c620c873c825b134c096425181f6510a127c251049d02de23880b68bdb0c8c3714273898e149a04bc273012d16661898798893f0cac24f40578656015a1afc2f706bd098e33e8262839b18ec0e645858522355221ac29b14a5072615482911aad01ae03581c8884b39e468b434d85d60ba454a41f9965653946a24099814249ba016c305009a196a005cb691875002600483d5005a026400581f90f9e0d34212846308fa1d4c3aa915722b647d414d84351faa525c27285850c121c7c64288bb18f651147a485958a7215042cc4585805a026400581f900120d342128435053639e464280331905156e1548cd88a6314eca2244358f9e118c23e829b0ea6455c8fa875522b6330464c8c8719ba08d43388f49180e16441528b85171510963e78aeb15ee2bd4230847d0ce21d54566915b288a0a6c29b8ae3054a12dc55c434d8f9e0d342128463062611f43a9875522ae1b148ad8113053610d45258a411476218c3388f49046a0a945118591170a282a212c7cf15d62bdc57a89f308c219c414d847d159a2b8c3188754869b17b4231831308fa10943a98755292e455c362915b022610d452594dd149107e60fc80510016026414d834d083b0aa4641434d815a07e600481208263113c2258a4080170264016800907aa32a49dc8c9d118a2b9c190844b1c2e179c23e84e50ea61d548ab86c522b647d408980b9016a) (q (ReplayFast.packedGroup 6 0x1fc03e915b010e1b14021800906b60edc4948271023e298a1dbd15b2746021c36280b303fe010c00483b70bfa1ffc47b8271023e294a1adc0870012010c4cc8271023e2a4a160c4631bce16846f1841508f65394a4087551aaa02cc8ad94d50bfa0ee46f241ff83fe113c021800905821f843db873908fe104c1ad42c1889e0b020ffc009023a010c0ff87c7167d07fe021800903fe1f1c1e694511bc90f363e3831f08c2378c20a93c50c1e52046aa85c501661ffc68988290583047c54841ff8012010c3e380f9063e118431e8e170bce11f41ab81ff0b8a1d4c39c91570baa4b9c6aa80b306461ffc77e8d13045e0bc416043b98ffe4e8c68943b7a2b64e8c68c82f9023e08d43bc8a968757047ca3d438d905227ea171cd59152a1ffc171435b823e2a021a4c2f9023e08d43bc89fa85c720a468b42bf98f630fc5204273823e2a5a136c737269d094666c9387180508b65b1938715c108165ad938715b5065604b812d1c762d6458287d11401029e6408f11148d023e22582bf08c604448fa86790e0a28f2027c41516c1010e004804f008606540218009014e013c23f811d0eaa456c57a8af10e0a047c4f940438012010c02785a1011e08142098cb4840b101422584630ee9023e225846308fa1d548ad8009014e010c02785a1011e335c66e8705023e2932047c44b0012029c0278205057e047c225846308fa1d548ad875322ae044404787050ed90816225846308fa1d4c3d687830b8a455c97380b30012029c02787ff023e112c231847d0eaa456c088876d040a01cc52542058e0a10a451d4195823a19d2047c5d51479013e00480430b42112c0278195011e1f1c08e8482832b10142258463063a11f43a99157022602cc0ca846b24a217c4231841310290656231847d05c61d4a047c11d08262ce2027c0090086029c23f8755009e023c08f915b0b4204741d9408f8012023c027847f014e047c22587c70eaa0be408e8b5b0e7620c4500408f809e002402180a7011e047c2d0822c811f1684225945f0b8a04741ad404f840a002402185a1014e013c08f82f908fe1d54225808f032a099a047c2f908961f1c088847f0eaa112ca7282511ae220c430c404f823e112c027818929ca09ca027c44b063a0d5ca40804f01f211fc3aa915b0d8a1f1ca2f90d906921574095826d011e35c41678618845b04740aa42058012029c02185f1023a11fc3aa86c50b420004102835b0be20c8c99980cb046a0be408e85a1023e032477182db0fba0524116435b88fe1d548ad844b06b60dd65b18b0b28162d721adc7c7160a0e8434c8a00840b010c2f8844b290202cc102434988fe1d4c31e87c721b207fc38383491a5e0e84556434985ee1fa2171c4050e110afea728c9684cf53946bc419588960624362883129ca1e420c4d4e514dd05d620a8413166904b617b837480e70e84642404388960024021811d05c601cc202818904ce0ea423691e501660e7c1fd407380e60afc004407385c604b40048043023a029c225811f076e01cca4080b308d605dc0ca8f8902e901ce23f875522b61b143a987ad22ae112c1db86a729ca182c3c1939925ce325445f8c97147a013c27285c7016a01ca171c0090896010c8fb818908fe1d548ad811d014e13ac08f83b70cb25204275847f0eaa1b143a98323067e0b14171838c825b0024021811d089604b4202818908da47948fb8267073e1d9a096c009025a0afe236804323ca155c194811f0756029c08e833f08fe1d548ad82f905f60afc32c412d8012029c021811f023a0edc22583ab077252040598463075211fc3a9846b0fe204b421e8f891f9a06543fe85012332005c00693f509320d6c28e83d1036e0d24058813f0a110ee623f875522b61b14225865929ca0be432d8a3d1062325a1dbc47f0eaa456c225873d0767281c5b1870516b9035602d80d4875711fc3aa915b0d8a1d4c00480a708960c8c8fb92f70b8613ac16282e305f6196408e80c929020e3677e882501c20a8c0848a5e81931cec3a44043814e00243428043080a03242929435071a1c2c808438d875211b42fe83cd1011032602180a70191099e20a8413166a0edc6a640c9880a002406486850cda11b420283a9079903261d486850652202437f85870d09010e004811f00120474021406189fa3aba021c0a70d0a0184336855700860ea423f875522b611b42258009073e1354064836b0cb204b441385f281931a14236852508fe1d548ad844b019204b4808814d959227bc3828ac480c3029c342800900862024385852508fe1d548ad86c508960184808881d10062aeca728b8c80c30eac053868500860024404870b065211b433d904f10020fd41d2823700c20e2c1c68267004a1704057814c8757029c3428009008620243858525019311fc3a9915720220322021c009023a010a1bac2f113e90afe2f9844b063a4efc23f87590d3e1d5436294e50b52212c3cc84450d9a309a11ec13f03fb12dc3f58178808700241d480a70d0a11b4000844b06ea200435f81fd047a155c336812d008617ca04bcb0907422812021c8010752100c1cd866d065211b419e84a10f0a025c02d802707d20ed41d983b90756099415f8143008517ce23f87590d3e1d54362872910962b3c1d089f0847b002405381fd0d0a0ea41ba8801000208f2222cc45181a) (ReplayFast.packedGroup 6 0x8400482cf07d251445b143e9859e0fd41dbc46128a209dc42f81a90eaa110c58442cf8b420b3c1f4846328a2112c02f885f18e61d540d486c5187e34da167c325076e0b3c16a945108c6217c3a991571dfa47d453643b7a8a2118c19283fb22ae50548fa82d5037e3bf41db43fb88c60d6a1fad45114090fa6a288ab487ab1d4c3aa91570d8a47d43c84391987e2da460b415f804200240af83911402280c50283cd25fa281a1e6c41508961184193847713ee1d4c3ac87ad0d3e18dc4f8853f077e27bc0b18517041a12d4909439187220f341ea83e929ce1d5436283cb0e910fa697e8b6087ab2d7c56f83d516d10f361c883cd07d210541e581a902a90fa63018b60879b0e441e643d58d8a1d54a7343cda6fa2d8a1c8c44b08c20e441d3836b082a4f1402f8ad0874f118422583a7082a4f1441481a915f10e9e2258b190c2a11e21c8c4610896099c1b5841508f61d4c3aa87ad0d8a2da4037839102c61b5424f439185562ada1b5c05f15b909de02f8ade84cf06a431b8b0910522d7a0afc0210012112c0af826704ee0e9c1b58391082a180c0c443a788c60e9ca6a8a39155e2acc29f885f0eb21a7c1df8a2102c6145c16a81c5038e484c15192350bfe297c06980cb07a90efe11183be874f2ad451b8ab1155a47dc40482e3082a155c2cd822307ba287a13bc44b001209dc1b58391082a0f2c0c443918896064c535436b94da148c55842778c6e4df455a426782be118c0108009064a0b3c15682c7037e1d4c8ab91f504ce4d6c535836b0c31099e3308a6d146e1544556868527520b8c50f822321f1057e23180210012112c1c8826704ee0e9c0af841529ca11ec3aa86c507961e420afc4630c06057a1d3c46308960e9c20a94e5076f017c614427788c6112c13b863f29aa0edc20a847b0eaa1b145b48233046a0f342f6802701a64e021e6c23529aa07140e383cd0ee6127c06980cb0bfe0f560098024879b0aac5bb43b780be31c213bc46308960edc1d3841508f61d543628b6918e63064320880903e2204c17c805b040e009c13b43a780be31ba133c4630012112c1d38267079a105423d83cb035201f21e6c44b03260f2c6bb426780120e9c225937d04ce105470a43b99a66148c67643b788c63c441d5c6c509bd0e9e0d4863708c612ec70a88291a6d0e46231832508960ab43a9875522ae1eb4a0a86c523ea4b9c3c182c7037e30fc5b480b30b8a0e443ff8c2518520dac6134391982a305c60c836b882a0242156c46310bd01be61f8b69159d008603780090b420ab40108a07140211841b38e6f025a06a44f840218b42118c1b5835b22ae47d41ba935b155e008451c43758c320084513436b88c6168419281bf03520b3c557842914bd0b3e231941506b50ab62d0864707de0b3c1568ae115b611843d2815a855b0b3c2d0864703520ab4230837509262c2a167c2f707de1684192846306ce0b3c636835b282a41ec16a8efd18490d6e22591b6859f118c156c44b05f61e043a84233987e2da460d40b981760c6404c407d8ea61d548ab86c523ea30fc677406f801201bc05c841526fa048c1198a0100fa27c2119c4150c820c94225828929ca1d548ad9387274628cc5138a250a7647dc404823505f200a49484123882a0fbc07f8adb055a1c1207fd35305ee0fbc20a844b08c60a24a7283670eaa305426b8c2481734df405c8aab1406048c51a40b987de06f42318adc80df191c3428009089607d41ea80ff082a11fc3a987550d8a456c119938700de02e44f8406f89161c140378ffa8467456c9d182fb0f020d6c50389f5278a13ac4fb40ff81fe1bb423081bd1556008451a41bd87de0bdc1b38c6881ff191c07f40b9882a112c14494e50ea61d548ad9387037a28e2037d35307de0a2403787530eaa306c44691570f5a1b148ad92e727321e0c05c80b509ca0b3a0ded35b144d01be9a982f707de03dc20a863b0896118c14494e50ea61d54362915b0916042438c858300de0e4404d809d0b22164c29c92f50dde0e9c3bb81bd046630ac190870686b706fc19294150352297a171c53f26950b0608d8a9682bf35dc0af8c7084e32da403b91e283ff0284059926e82bf16748fa406b88ae2044415806a81835144a3d407f889e1124a3d815f152d01f61568086808730fc60740098086002408e807d15d607fc09887cf00fe01440608821087a202a0ffc0430012047403e8aeb08c632ec0ff8cc10b4232f420a94e508f632343aa94d522b632fc04393a317f631ec17d823d06d507fe0218009023a01f457583211956104c2f3847f289253942e287550166323436287ff18f63c4408f8a4080fb010c0ff807d00ff1124004807f0fc60eaa03fc44f04e6002203ec1ff00120474235804300fa2d1403f8741168501fe03e8043001204740ff8b450086002408e85a11682539c3aa915b27462bfc1a48297162101f60ff8009008601f42d08769001201f42d0846303fe04740219481100e02cc19185f1266634642ed827280fb010c32a8009008607fc160846329ca520403e81ff001211ac021807f1ab61d046ac407f8012010c0ff807f016609c42fe94d5023e0b8a138cdb90a0e09cc23d87570d3a1d5436280b31052346411a87ff0b8a186c15580e10b222f5c0848b8505e6315203fcdeb232e47dc6ab407d88c611ec3aa948126a2)))) (q (q (ReplayFast.packedGroup 6 0x205a1a4c7550ea64d6c1a48b42871b11840d485a503072bfc1c68b4082eb0cc435681bf00da0c248d2927e804314fc11281748017002c00493af00410516676853119d100860a2800b0042002408c86ad26fa395c0dc818305220aa41738d6f14d614fc1128270828b002c0108009050611bc08c811d0d5a112c1e4814503964a742b683f7074a0e241fd841508fe1d54362887a87f7072c6d28a7b28ee14fc03b92d4879300249d7800a877333e4528826d8e0a33f20a2c02100120474356800b26fa307414b8c36822f05140db400b8012008400581170772046419891d10d5a09b41fd83538c7e11bc07e83a90832115c2d8844706a60f24a57840389a250e21fdc44b0f7e0fec5378aaf0d362ad21fdcb6907de1b147098d790e260fea136c1190d5a112c230831508fa1d543af86c50d4612d43a382910c32538451341178662112c8d585571faa1ab40df833123a2033c932916f0dad002e00480210806046408e844b022e36a453f8c3b001614fc02f807704da1b1a08bc00900420ee42018119023a1ab4225846108fa1d54362887908f2155c25084270a122da41988119023a20d49e482d5058e045c1458a510abb16cc98245098896047408c86ad08c211f43aa86c510f211e42ab8a29023a221c19893c9022e02bc00a44a1889611f43aa915b0ce230d43828a2888070cc48e880cf0232047435681bf235649942ab916f0d5a112c250877087730084004833123a2033c08c811d0d5a0ee428484028a570aa463445098012008419886ad023a474406785088773112c1dc8509837e49948b785e2896b112c2308fd508fa155c3aa88350d8a0b54163829b052212d43388b6914d912d65138c290ef23022250c46108f211f4530886919bd120e1488a268807060c201845985521b72201c44b08c20aa423e87550d8a2da41488a6a8773212444b84150f92154ca3b4183855222720bac2e722e20ae41384091810e1ea439c817508fd013e0b193ad09da09f2024c32b243500862418009009202440108183009e11fc9d78174809f112c02786990b8a525c1acc2911639013e225804e830700840488049090600241ac93af0ebe1a8c2cc829b0eaa456c3a987ad0772100c21d8459054a538455b8ae108c219a42ab86332576060a22cc291086510ee58294e1159d100e3aa915b045a118404943b988960c1c8ba81970a6e51140288b09054a04fc56443598042024402481f284970c1c0df87d4832f06fc2bd409385222b443388b1a8043008400480930806024c048802100922c3424180090ea61eb49d78b2d27720c6c39686668127008402481970123120c3d780910092112c00484bb009f11fc23e8461009d0246024844b00121d543ac875f22b61a7c3518091049614c415280930be20d6431b84e70152538429f8225062a15f45658557275502a655b849f01510d662f894671591092e048875522b601242418009012617c4125845b0c6e0a6c58285b3046a127c990424b8be2092c9c3829b16120a9424f8ac8849703ec56d80790a45024e048875522b6012424180210012040404940a985362b3a049c3650b6e4e1c2cb40918eb21a7c3aa915b0092120c07d802100122c9c04885f101262cac31b8ad30a7e519c55f82230b02142c58f4093a70e38ec56982f100f22bea048c0090042120c0248b270202112c054404988c6217c02484630906112c00487530eaa1d7c8ab915b0d4647d4219809106b214c41a7829b0126118c3a9915723ea0c1c1259175037e1f542a58ced0a5645bc106846b232210ea1acc09109060124231875322ae47d4010844b00120ee41ac862b1a8e1cb489a43b98122120c02480210772092e12586988773118c3a9915723ea10cc6a284290e3e337a048c4830092118c3a9915723ea10cc3af86a30eaa456c010844b08b214c41a7829b0122024e61480ad181102463aa915b08c61d4c8ab91f50866112c2988009060e06fc2bd83b908b6024404991470e1d0246004829b08c6455c8fa8ceb082a4df40488cee87730a6c6ba83b9054e45bc5d6445989060124010845906b202b42f1445988c61d4c8ab91f5004201246a18415090610cc004830708b24df40488d4688b3118c22584a080930ab422c8313090600243a9875f22ae1a8c240829b01660d9402485f1275a4c5c25a82a516cd12d692d94e104422e62024c0090042120c22c81010ea60d943aa915b0d1647dc02484b488b3120c22c80210f5e135a03ac1dd00ea000a26bc009020303ec25d8637108500b622d9389020200b2061c0c31b59116624180210012116428493af1b5e118c07d867106ca135c61d830325c24ec42778e7686cb0cac07d8307037e17641b24523860e06fc3cd857b22ea1f549b2854b0a56505a284c4590e02120a26bc671186a10a4605445989060084004868b23ee0ab43a9875522b611640248008896b0aa470a938718e1128673c84a088b30cac07d8daf0e864e1c61d81bf051b1b7c127857a80930cac22c87ad282a0a3416381c502de012408744a18ea61d548ab915b23ea35146a1871b19bd120e0108120888b289c9c38a6c8807217c9d793b885a71c9c36180e905a50fee18794e087eb28a4508822314f1024e16d809326290fa6595875b15a5002e0058a7e859f0a7c9204021823e00820afcc3f16d23062010c15f0b42) (q (ReplayFast.packedGroup 6 0x1184205847b0eaa456c1f987530f5a1b1461f83c70e0a1f1c57a945307cd0f1e3628729160a0bec0d48af110623e645ad945316b10d6e08e846108960d6c54d89fd10be1f1c3a98a4322ae47d49ad8a6486b70474230844b06b6121c20a83c710be1f1c02f87530eaa455c8ad83e10e0a164c34691f518410f8657685090b090f1e5a484ef0b090d6e08e846108960d6c42f805f0eaa0f1c56b86c50352110a1adc46108960d6c42f87c70ea61d5457691570d8a44d49738c3f07c10d6e19180f708c218f42258b49198a0c842ce84ef1bf20d6c17b91570f5a3bf430585c3a73208bc997459d88c211eca40945f0eaa02cc2e286c50ffe104206dd27b01b5166669b8cdd035231ca096c12d1c75161622581930af9121e22584870c8e16145a489fd16261f1c9e28aed0b270edc5a54585889611ec3a987ad29ca4e646af8a650aae1f1c02f8c8f245a3082243c44b08f61d548ad857d29ca121a2becd631abe06445324509a8a2331a277d45125c9135e6fc8a9b07de3162243cb4913fa1c145a644478e0a2c6a221cc3f160110fe08c8b2286eb0dd4536443187e61d944fb43f38642233a1e8cb2d1952033c6cd43c994922a740678a0283e307c45b042df9c020fbc62f42c9890e37f20f8ccdb1bfe033e18e88ce81072d7c1e28b0680cb1b1435d83c51bf90056388808324b5002e03c82df093500260328009275e002c00a80cf023207c403287af00a20b2431c844d0522307ca6d8432871b0a94310435f8522356a187c29b07190b2618a8313168907c6004801500ca033c0058051037e0b2414d82a50522338c8b78ba480cb005408c80cf001601940e44175861e0c4c5884065802a0194004810100160194067868b23ee07c40ba8008859303ec0cb802b22ce148a0bac46107920aa41e38b40819f002c03280cf002a1ebc69d871f051633ca067c0150232019400580cf1b1a2c8423181750592539a0bac065001636340678c2f1b160fdc6c784d70029033e00a806500163634441836500110246a0094e51a750056005801501221ab4067829114c5033e00480910662474400a8175001601941af80cf0f1a0d4a067c6ad019e0f441f9830f275e356a1f9c44f275e37b4a6d8c5487a34ebc6f340cf8662474406786ad037e49948b793af07e50d7e00a809100120cc48e880cf0d5a05d4005829b07a20d4c2c28639062a113ca6d8291183d0b4e227846306260b4c23d863528910c9e31f832b037e0c2424d8095016100560ba80090016019453983270c56364400a8b2106621ab48e880cf06be0d4a00ac62b14e6113c23580150c6e064c69d40159b2229cc2278c2f05e60ea420c801510de026c616432780ca002c5398009064e0cc435691d1019e10c46c78d8b08c20d7c7378c2e864f01940058d8f14e605d40048b21064e10c638e8d90880730fc679432788c6113c193847c87a306fc932916f071b0a44671435f9a760c6c23081bf235649942ab916f0cd233cc22187b0864f10641d487530eaa21bc215835e82eb002c03280910d5a0c9c0ba81c90c7e11bc07e8d8d14e6105422783a908ae111c3748457185e0bcc61f810919e6026c2df92e308060f420bac009012205d4193c09100121ab40058065064e1c741c643f39b22356c1438d18864f51ec04886ad001601940e48d8d064e34ea164c7530ebe455c35182c923ea14241a78d54871b07246c84349889e53920f8c83d1b21034e0e48d3a81230484032c11d00c901fe24f8b6c80cb002c03f85a100ca2d1408f85a1152e0304231847d08c61d4c3aa91570d8a47d47888d5b1a32514c17c82350ef237b2032c11f0016002403f80c101222cfc0328b1113f60304230832508fa11e43a987550aae455c362915b2356142425a874b11021a0c5a14065967e11ac23085f1087e2b041d4841907f22cbc1ae847d0826019428587fa81230024005807f0122034c0608461064a11f434687530eaa455c8ad91f50a12298c3a587631ab1034e060846126b646da048c07f01821184004800b15220244361875308f651440d38de481230c948ab941523ea0b5477e8d5480ff047c0048349001601fc59f8b45233e19fc2188b4301222b5203fc00b069200240f88415001601fc231847b0eaa456ca728009071a034c5318807233e19fc2188d590e96307a069c4bb07e6034c54b438d882a01fc231847b0eaa53941c68d5483e337ac5a0919f0862118c0f843f78512463404341f19bd6378c8cb8e6f18a1034e0d484eb0d8a01fc069867f0b263152069c4eb05f21a1440481f109de034c01392e087e7456c03f83f3152e294ca6a871b15290fce8ad87d11a32535468b874b1762303a1c6cde7152215f4a6a82f9046a1de46f24349823e0024005846107ee27ec5a0818329ce113c3aa83f3071a1b141a4859795aa164e179859287ef07d419085970b3a105407a847f14c624a43aa844f0d8a1a34a2493bf07ee534405a85988b3b2a4c6ab844f0325165e2cb8415078e11fa2ccc0710005165e1908a93089e195489a94490742171405987ff1a29164e0848587813616fc3bb457d95221f4468943f396820c9c588438d88c20e340d486c30ea60fcc1fd450995aa47d460f44d199c63c4453144b593f630fc57f4137826e076a1fdca93187e3452021c04314590fde6288327183d0f2623e847f089a) (ReplayFast.packedGroup 6 0x112c39587550d8a0c5486c85570db6171423091eb054a042c1128b6914b1042e2258c1518122d9c3e393ab17e9029e225840b0db6175c1f980a702322c1457c87c70c6e2b8a053c44b08161b6c2eb85c5014e0ba45278a590f8e0a9451d94671419029e18a844b081643642ab86db0bae0a940538a4f14b22834a0b87c71475029e230844b08160c548f582a50db617242eb90d90aae1cac3af86a303ba1d6439987550d8a1d4c3d683f309ba042c07581f104ce006c07b85d70b8a07dc63a86c50aae102ca0b80a718f215d41c38385071e0f6c9e641f78612479c31e87e103ee33a4386832d045e09f49b0816b0d25099e2258b990f8e006c5bc41f188962c1457c8abb0f8e505c3c541dd862a112c6968ceb0f8e53841528c83182e505c5cd419385360c54230844b1a3a1f1c42f8fd518fa1d4c3af855722ae1a8ca708c110c6e06fc672883523ea2c020a2c041089600240c9840b0db61cac2e285c90b9e174c2eb875522b60a6c0a281dd1a5e1f1c1528c8528ce2e720eec44b0e560a6c3aa915b0a620bac017864f121614e42a0855e83271184225949708fa3f54272875522b60a6c47e8d2105d60aa414886510b2a193a0c4c29b1a390506723852f236a3a2a087c5b902f103ce2eb83e2818731ac3e38c0480fb16fc359407583de07b416a81c10282057413f404f97fa2da4521404180820464004804100ea047c9e18d9b0816112c6d484770eae1b043ac869f07a22cb446794e5061a0abc6a3836706ca36bc61d845b061614fc03e804f0136043a027c0bd081603cc0618bbf02c6013c0da8bc11b09030e111915e80fb010403a811f00124f0c5968da91b36112c46782af06ce36bc185863f07a2102ca728d4706ca03ec34480c3005a071c02440758082002403e80750232118422580c908160fcc23b8b0d01a33f643a940c99646064c69e407580fa0104004811908c2112c064807508160fcc23b87530eb21eb434f87e115ce0d9456983e90a7e116c18580d102aa2afc14f8afb046a16cc90794ae82ab058c36a946681a30d945698689165223249c483bf099e2afc2a781c70a2d02d611181dc80eb11842258b2312aa0c8489a885f0f8e0d5c70b85c50ea61d5464f855722ae1bcc2d292e7186202cc05a853f22f22ed4111931700ea33d2064cb2707e6365203ec11f008101be9c38cc8808b4e1c62c40418012010402293c314fe366c6d481210702102c02f87550bb630ec8ad8cff0e0a36bc03788950b66351c0bc8293177d01be31f830101fa0cb411a8e471dce070444a80578b663b8c982805502ba4cca022c44b00120474a638045081611ec3ac869f00ae2abc50388cf019e062418682af149a0d9c55a82ff28a618dc5598a390a7e0efc51092f702c6013c28b820d2566071c96e84990a9e4b4202bc44b023a531c022840b08f61d54362806f00ae01f40d483d50e9101f63aa86c5187e01f45854057823a036422594c7008a102c23d875522b61b143538057019e05543a483b3163a02fc06480d10d0604fc35a908c8193102c35380cf163a0a5c0f8406f8896531c022840b08f61d543628c3f16d2456c03781f501921c142cc82ff0c6e08cc1338748819334c40d48c6c80df112ca638045081611ec3aa86c500de1b8c06780c880df112ca638045081611ec3aa915b00ae1c143628c3f16d20bec0378af7190e1664133c8cf055e0424063c09b0b7e4dd2037c44b298e102c23d875522b6033c0aa83b3046a514c5b082ab22821f6202bcb5d019e335a022d4c708962d3c6fd8aa110be017c3a9875518be455c362915b23ea30fc3828d651a46380419181a9046a514c66581f1063a1054a2480b30e4a09fc28086010b562e141558be08083112c00484610082048407e806f081611ec3a987550f5a1b148ad8765008a21e45308d41187e1f1c3828cdf1912351419881bf25d618fc06d404588961184205847b0eb21a7c3a987ad01fa0cb40228a790f8e28fc0638a29094214fc53e863f04ce29ec1ad8305046a391c02b926d038a004e009826e86b711ec3aa86f314a229e41ad88350a2e155c1fa859a86b706e409b946702c629c45e081b4826f28a41768a1107ea04da133c74d077e155c508820f82c60832063c44b0f8e28fc23091ab0c6e155c53e8e17055e0d9a022c32d08961184205847b0eaa456c36287530f5a03f45b48c3f008a083c3828267084e221c31f8305046a391c0e280c704dd099e8d586370aae33f43a680791b55083e67c8c35060218dc3c08da6808b112c230840b08f61d543628c3f16d20cb48ad80fd008a1f1c3828c77194e2fe418082350aaa4bac0e0815d018f157444a40458896118423d87550d8a2da419687530f5a03f46518cf9186a3e6418082351b4a4bac06380cd0ef2369c2aa85b3260a0112037c4610896365453a885f0f8e017c3aa8c9f1862456c1988705235636642ab863708f234f2020c461089604741ad840b07e611ec3a987550f5a1b148ad8765008210c458b8b690f8e1c145688ae5076e0e9a020c44b08c2102c23d875522b60fcc0208a010f8e27cc03789f10ce228141e69453140501be0d48637025a2812020c32308961184205847b0eaa456c36287530f5a0fcc61f83c70e0a0f841db826706d609dc03793690e9a0bfc15785570ad60424107809b038e01049ba43e18896))) (q (ReplayFast.packedGroup 6 0x530414d81191615051614d8e791a45019e08c94c6809f00b4020800900ce013c3e580a707021d5436282910f21013e0048041005a019c225804f08be102c23d87530eaa1d7c8ab86c522b61a8ca608749028a28e49c3885d156a293431f81f1046a0c1472381c505520a945598a210b6617d43b941f18536297a0a2c02d00820024033804f0896117c205847b0eaa1b141199149013601f4020844b08be102c23d87550d8a00b45b4915b18e614c4636404f88962a8462f82df00ee2da43638737009e017c2118363072d019e22580670dae029c22f840b028a116415282910b6605e45d7414588f61d541528291032635e2053c2911ac901be23f84050745019e033806f0896117c20580a6818f0c040df86630c19029e11a826103960a9405380c707a6216a063c47b0eaa1b1411a830122920aa404d840704aa04fc5f840a788f60a943aa915b047e072c2b1847b0eaa1b1418091490136095409f880480af08d419680fd0aaa07041808ee700ad01be11a82a91bfe16e45c282a517c1019e02780670896117c205847b0eaa1b14037940d054a1972037cc871e222932033c44b0622013c22f840b08f61d7c351829b14be0ba419c821f1a61013e14d8d22805b0104225802d08161cac3af86a3062a1b6c2eb8067014e013c03780c729c210ca063c44b08161b6c2eb83f302322b42037c0a70082019c016804f060603ec225840b0e561d7c351875522b61b6c2e485c507e60c5411a806f10ba538492d93870442031c22d81450656127c9368beb02764c820a2c63f19aa2bc42d98141295d031e0a2849f02322b22037c0a70082019c016804f08960fcc03740c3980214c4602406f8f2604642db404f8896102c395875f0d461d5436286db0bae17241f98315009e01bca7085a880df112c39587550d8a0c5486c8557144e227456885b92292026c037865b106a02a616a82c704b101be225872b0eaa1b143a987ad0fc216a2027c44b08161cac3af86a30eaa1b1436d85c5062a013c42e94e124b62da45238221093e286a027c2350896102c39587550d8a1b6c2e283f3015201bc31f8305009e16cc2039305013613744f88a231c460b44723406f8152112c20586db0b8a1184a35806f06ce0a94061946716e902a611a844b08161cac3aa86c50ea61eb436d85c507e60cdc15287e116e628cc394852b22920cb404d827d0b72101c12d81ab0a8901be11a844b08161cac3af86a3062a43642ab87550db617141f9823f28d60ce4152822b0dfa1e1c037849f015228245ba8835058e1de2037d46b0896102c395875522b61b6c2e785c9180a504432885410b3d013e182844b08161cac3aa86c50db6172451a80c7229100b6033804108c2112c004802d009e01bc9fe871680df0c5403794e1092101be2308c2110be1d4c08c915723ea2b5a027c46108961784148836114c900b605380410012013c0fb80a700820c54004802d082a07c4a7083de805b08d41818315064e0d6c19580fb24da0cdc22586db00de171422d802d093e1a242d9932083e31e4c62d406f88961cac3aa915b0db6171418a806f093e099c92d938704422f7a037c06f17f9013e23081f1062a0c9c027836b0e4e28bca708a9a86d711841d5435b97fa53846624327889621743e38c58809f0c5422586db0e5617143aa86c5009e127c1938a2f1172285a193cb6904cf0a945b741dd8136101a087cbfd19920fbc521410b945e150c54f4067814e0104004810b00ce043c225840b0db6175c18a90d90aae0fcc13382a503ba06fc41a916f1579077690e81dd16f5099e225840b0db6175c39587530f5a0cdc15287e1175222540eec5b302f1043e73c84610896124442f8fd50f8e1d4c2ab848d22ae006c087848f13f9043e16982911625019e085863f014e01042258009021e102c1f986db0e5617243a987ad00ce03ec8b3811908960a940ee87e10fb21a3c57941dd96b21a3c56240678896043c205872b0eaa1b143a987ad046a0c0419b82a500ce1f8444a85b30d1e101c982809b09ba0c9c50540678896102c39587550d8a0cdc44a868f080e019c50d410f8c7e112c1ad8415021e0a94133940d0d1e331a087c461021e07743db435b8c7e0c5439590d90ea6155c3d6810f054a099ca0b868f06af0aa4663426789362e02087c7e1054a2f6c154868f1bed042e05380410012042c18a84610896099c20583f30db643642eb8557021e040c219830d0f8e2c6c00d8c9684cf39e4133430d85d60d9c439426788c20a442be410b814e0104004810b1cf2099a137c4b31c45099e133844b08161cac3aa915b0d8a0c5486c855707e608d4180826f054a0c3409f941704aa019c525430d829a006c5c4426f88161cac3a987ad0db617242e283f3046a0c043f082a516b6383c5f680fd065a3b8c773854b00e9099e225840b0e561d548ad846105d60d9c0179411054a14dc2c894bd097a286a085ce79021507de23081f18e2e077639c885e82171184152810b09bd043e152844b08161cac3aa86db0bae17240c98d75021e2eb20c9d15b05d6504432885910a6e12f4a5e8a0e828b046457a410ba2b61b1411a8301021604fc12b82550b22026ca089149153d042e1808bdf1062285a053c0410012051414d81930896102c395875f0d461b6c2eb83f3062a029c21d811902160b9c1748a248217) (q (ReplayFast.packedGroup 6 0x32409b807502b70b3c2f1806504a501d62258074826f0c2c2d140c98896013c22f840b08f61d548ad800f0082047c01681951c9e07e417e938729ca2b4a027c00f0082047c016800919ea2c8c6188463009e36640648d95065e217c3ac869f053e2ed40328c9f1096155c769867d0546365a032c1632765013e23182328083003c016844b0012013c08e80650082117c205847b0eaa1b144438a51050604dc8cf867d044104de3aa86c5110e28a453c853f14a20bb43ac869f0de628fc0dd82191096222409b858103b6155c28281352472396a020c44b008229d461880db8d8e1b1403b87370eaa365442f80978a7e4d3a027c04f02410196225806508be102c23d87550d8a456c443885480cb29d461883ef1b31013e007802d0796112c004802d00ca102c22f847b0eb21a7c3aa915b0d8a025c46780cf29ca0abc041823b276e4ecc027836706ea2ac451b8a5d02c60b8c1df88028107057c61f82010b0501961e5844b00ca135c231885f0eaa1b148ad80830e0a163a047c9f1270e2812041c15f153d013e8ad86c5025a29649d18aaa801f013c73c800f009e023c01680090242056c141833501fa190404181bf01b5020e19a816b1d2a4ddc041416b8602190433e85b3098a4e742a382628107112c041845f081611ec3aa915b02d60a4c5de8a110e0a2ee20b5cd4114c21c146a2415b805a048419a80fd0c8200240ad81bf01b60a0a0adc02d02423a549bb815b05260a5c5dd415b9a860aac5d0408394ea36540418d98811f047c08e802d26fa00b4897802d06520c0419f815b0896102c22f847b0eaa456c047816b005a1a0414b879514061c145ac416b962e111c4fb415b823a00b4004912f029b05345a489fd169a14ec382815b0f52108c35087390a1a4134a73847f06a2026c5a5840527a1013e007802d0012013c0b581f102324df4225826d051632240678b0c83e305ac08c80c9889603220b5c44b02d6117c205847b0eaa1b148ad822d0bc6064633e945682d7112c67a8d3d008229d40c886c30d96455c3d5835516460cd405b81f0809f013c08f800f005a0f2c004802d02d6023c08e8096825b34bc7888aac812f112c205845f08f61d548ad86c5028a04b404b408f8896102c22f847b0eaa456c3a99157019e023a0b5c11f0796053408e8065969227f4580849300c90536231858480cb04b45a6400f805a1904007823500ca06a48b3860d01f60482032c00f1cf20194007802d001205ac0a6413b846a0cbc09d416b805a05ac2df822b25c505ae225840b08be11ec3aa915b060219040b58e4704ce070411a823f04a907de8ad86c51cd505ae225816b03ee1c1465180cf164d08fe057823e84cf19041808e470382052411fc15d050507de51f80cf13f105ae65380cf1655053611a8301065e29d46ca80831b321b846cb812101fa3b9c1558bb502772e1402685fb02d6472a041c70505ee14ec3d483670d421ce4211904d29ce11fc286809b1b2e10141a893d080cb047c00780650896102c22f847b0eaa456c11a802d0012029c1e5811d0276020c1e48a01140a14ec155864b1d9e27ba041c44b0816117c23d875522b608d4180823f01060aac0fb814c8277112c205845f08f61d5446780cf055e04ec11dca4b06ce291a09dc6c5046a0c04418810919b2026c12a813f05562e22032c00f005a0024053811f07960474032885f08c604ea032c0090eaa01948ad823508960aac11d8a9b153e285c29d8421170908ee180883117be07de09f8b850fd612da032c065153905b66628a430e0a3322007c00f009f4df4016400f805a0024007811f0232112c027816d060e168c0cac44b04ce09b20b6c11900eb09b41518ca5019e2ca2027c11f19ea0a8c11d8d96801f00b4225804f08be102c23d87550d8a456c0ca800f00ea3aec11640758896003c167825303ee01d422b82dd0a92194c0b6407588ae0c24197865f00ea07bc2dd81c300c5088678882a314f507de225845f081611ec3aa915b0d8a0882007c45f081611ec3aa86c5001e09b40678f11147d065608e844b08be102c23d875522b600b405383cb0816112c32c80cf0329013e016800903ee013a136cafb019e31da133c44b08be102c23d875522b6099c0678ca70852328a133cb2728162caa11dc43f065e118c05b8d99046710a46ca422d87723c4453c940b14f908ae2a4816d8a8e05b497781508443112c4298c3f04da33e20fbc44b023a29d467a80410d961eac0c88ebb03e33664a058d9483233be41d04145940230fc582404f809e217c22e846316464f8c09dd4e71695029e17d80a6809f112c3aa86c522b601040278b011e2227f2027c2fb009e029e34092f6809f118c1e5844b0822013c033ca9f187e3482027c44b032208ea020ca75187e33d2016c04f005a0104225800900ce029c22f840b08f61d4c8ab94c102320d62033c04f005a01042258009028a07c403381f708be102c23d87530eaa455c8ad94c1046a03ec195830324da0464116845b05522d8409d94af25f64c820fbc2a90f2637fa033c1450896019c22f840b08f61d4c3af91570d4653040fb40678896317c665848900ce0b9c10b91ec83e30024020802d03e2013a0fbc11915c2217457b41458896051422f840b08f61d4c8ab94c103e23adc08c82a5159507c60a2844b08be102c23d875322ae) (ReplayFast.packedGroup 6 0x1bc02f807508be102c23d87530ebe455c35194c105522b7442e82a515e607cc0328ac680eb0aa42258c5b169637dc17382251f29017e07d844b00be117c205847b0ea6455ca6082a9054a2b1c39081f3065e013a02fd37d0552017a039c1030c32347475b8bda80bf112c5a58df7198e118c1a0829105ca3584152805e80df0104007802d00e6112c205845f08f61d4c8ab94c10eaa456c19b868b233e10dc0374073801e00241548dfd16960bac23183671bed01be73c87f880bf2f7475b8d1e8083003c016844b00120104037805f00e619f48cf8edf090601d422f840b08f61d7c351885d10c501d61488a6480e7017c020800f005a112c0048471111e01cc22f840b08f61d4c3af91570e7e1a8ca60885d00ea215c3ae929d0ada02cc2e283e506ba0e949d9841b0f1e022a03ac2a91405017e0378041001e00b4225800905d2017c33e919f1dbe01d422f83810eaa1b145b48291184a0d045fb4075853601d421c848c80eb1d3c608405f801e01bc020802d0896002402f845f08160e043a987550ebe1cfc36286a316d230fc26e8291013601d423888f501061d7494e856d016617141f2835d074a4ecc20d808b827210ba041c65b00fa2fd203ac4dd0136112c154889f00fa0e4202fc44b00ea2da403b86c70e6e05b404b805e80eb0aa462d406f8082003c016844b001251ac03a80830116117c205847b0ea61d543af915722b61a8ca60808f052211142f58e5b0ada01bc188885d23d6087c519408b866e042c52182911c9e2992041c0750082003ca358337005a112c004808b08be102c1c087550d8a456c5b484dd0522026c04180b7014a393c6128367185102de148844b06220a948f5821f0b522dcc2f585b925de3c6409e408b866e135c045810f1c9e0a442f083ef1ac5022e1888439043e06cc62e40758082003c19b802d0896002403a808b08be102c23d87550ebe456c3518291088a02dc727806e816f2174447408b866e042c3738a4280eb01d422f83810eaa1b14154808a814b112c061408b96d206f4637407585520b22039c2a9153901bea468a228083003c016800900820644225806f08be01d447a80fd066a4df4045885726fa112c205845f08f60a943aa86c506121374148809b014a01cc5bd85bf0c09029661f937d0839022e152834105360aa414882e914d6296c0278a1c80eb01bc225840b08be11ec3a9915729820e5407e833505360a94154829117d634b40278d6e80df0cdc03780b7066a0482037d37d02da0d5c2258311043e17741548a9d05d2140c1a0833901361c4c38b87350e7201ba027c309009d01ce18485bf046a099c12e404f846a3b9c09d4041801e00b422580090082013c22f840b08f61d543628073014a01d4152937d14962e248a4813f01363c7203ac3010896117c20582a500ea036c1a082e9052229b411a826702821aa42f58ee30b4e022c72d40db860211ec3aa86c5155a2fb48a4813f01363b643ee40a588be0cdc345919f0ab6112c165834105d20aa45584073889611ec3aa86c5066e04b406d8e4f00e5013e6fc8a9f26fa0ba46648311043e0ce428187170e7203bc23f4041805a003c22582eb0082117c205836708f61d4c8ab94c1009e11ec3aa915b288a14dca08859105220a940c984bd02822b12027c44b08be102c23d875522b650442c882910ea6455ca6086c505d60d9c0a282a505360aa45cc8a5919d234b476185eb02861f4c72d4041801200b4007937d009e0104052814d091a06262dc8140829b4df4027844b029a1c4c38b915b0e7214c423f84131b79053618082a50a2208f45ed40a5805a0024007937d009e0c0405282a5031208f45c040a588961c4c38b915b0e7214c4972847e80834df4027830108e2112c020814d065e08d4052876f0d5217ac02d8ee30cf648cc13285a726e9029611a8301066e1a2c052814b03121c4c8ad81f70a622a6a0c4c51102db0aa46fb404f809e1c4c0c4816d18fa1ea43508f1114850626288818882d70a4458d407380e6292c1d78a5c80e70ba41a08072828303f433982671d15048e1808e4681b7036c536828714b9036e3aa86c5187e0a4467640758896117c205847b0ea6455ca6087550d8a28141529149187e2b2404d8b0900cf16e4308404f88961b148ad84110a62019a020caed05a6290a007c00f005a0024020804f0246036c08c8075060a112c22f840b08f61d5436285a328ee21ec97185bf060a19040a040758896117c205847b0eaa456c362807516d24e1c53e407588be28a49ea807481b7112c618811914ea036c5b44123808239e4091415f846a1632091c04f024101d661c83671869013e08e802d0082003c027912f023e01d207fc3dd27e101d601680090aa20ca403a80c98d02220203ac44b0816117c23d875522b61b143a99157024602f471f807501b216a43cc841b212501d603a844b0816117c23d87590d3e1d548ad86c500ca03249c38b6915622ab417183bf143d01d622588cf055e033c205845f08f61d548ad86c504a208ec07f80748247023c13b81230379032622588cf055e117c064836718de0aac5ba40c9946631ac07f8c6880eb2da4602404f8082003c016912f005a002408f814d08e24f8c02789fd169a048c5a5404f88c6013c338805f153d013e5178c5d01fe316a020c041023200b4020811f009e))))) (q (q (q (ReplayFast.packedGroup 6 0x1f600e800f152a020c0438a93014e28b2037d47b152230fc6894033a8f6375c546803300bf047459d403388c6007c68782f9046a1de43aa828908f6375420286810bd60db200fc8291d1e375200ec00f003a007c6c8835f003a003c0378a970012376400f8d910066046402f406f801e00740048dd9003e00cc6c8844f07020ba43aa86c5021230fc04d807d1a31017e5a2829b05a634640af8a968067379c6c8840b08be37b410a87550ebe456c3518841052214441528c551ab63304a068bd6803f0024007801d1bb2007c6ad80bf081600cc02f8a970236356c0048dd9168a201c20f812d28a237aa02fc009001e00746ec801f0816113c08e880680670024007801d1bb2007c6ad840b1bda1134403811b1bda113403a875522b6210462a86c5152e1f9482685830516164404d85371a324d541498bd6803f0024007801d003e00cc5a282c1003a003c004801f00662d1407e82ff0c7e0c8c6ec844f07021d543628c3f00de3462019cdd904e6113c1c088cf0eaa0abc3628c3f0212161c68c401f8012003c00e8dd91bda113403a87550d8a456c4208c55003e2d1408d8a970fca413461f859101361ddc68c401f85f6113403a875522b61d4c8ab8691019e0abc66086510a6e1e0428784a9152d007600e801f001e0024011840b0066017c6aa8d3b011e0464531408f862a1184007844f05d247ac86c8345044a155c646801b183d017e20584610636175c079841f0c1d00ce007803301a2113ca64829b1cf22bfc0628ce28047023c6c3401f8046007400f805f0232003c068815f001e036c007829b15fe02f441192451c66455c2e285590e2231ec1a782a50c6e519c5b640db8536344a068c40b164204ec411405f801e007400f80230012017c6c340c182322cea02fc00f00120a6c0af8d0e805f036c6c3401f8182034400e80230c7e003c00f80fd065a01ec0078141081601d43a987550f5a1b14045829b0db6344c2e287e1071a519c15f401f805e042c203809b003e113c4fd8a73017a38cc15285590c4e02ac098401f80be0fcc03a801f1641042e0858141889e043e21a8a7282170fcc05bc0b71641034600e8023001e0024344874f01a2113c5398a93053a294a068c0750216463c04540c1803a008c31f800f0012361c54682d305362cec68780fd065a01ee182806f846a391c033d2e30b7e14bc12b81e7236900b622b85bf2641007608e8023001e002400e802d001e102c2308033083e019c0798b1080cf5144087403387e601d40688b10805b2cec6a880f50059007608f8023001e00740178033089e0304037403380be0fcc03a87530eaa1eb436287e1096a2bac0d48596805f2cfc548844f07e50076007846100121a5c59d8a8d003a00b6a288dd4804700bc43b802f02320024007802f006601d43a987ad0eca1d7c351875522b61b142058141005a008c69d807b1aa900b654a8de51b1e30fc8a482a9062a53841528d17013637a4629806717a9008e8ad86c501fa008c3f0808700f629cc0458c9d185e08d48b38301005607da011cd8b15220d34154829b004650446f18d13189e16440164141823a00ba019cdd31bae04746c3831500660a6c1a194db1a1e32dc625800b011d00be0078009005e1134a098dd71046102c09dd157101500be007802f0276102c1f98075167e2d0c3aa915b023e2c8403dc31500f651142b990d88277003c0048dd71676374c190813b1b0e0d0c03d94db052232dc1138c4b1aa250345e7413b823e00bea3d800f005e017c1f98075167e2d0c3a987550f5a1b148ad8765096a1d2c5888ad502730c0425c402fa8f6003c0048a8d1bae2cec6e982d31b0e00bc2a981a6805f0bdc251802f0ab2195c9ac8cb6825b0c642e686aa821f03149058d56812f343c14d809681e71d9405f80f28217036c20586db0b920aea06dc2a91ba9030e629885d197d02de14d8afe814b0a6c68740339bae00cc6ea4097823e361a049c07d1aad023e1488d5080470c5423091eb0e5600bc3aa86c50045022e2018a7281072a542048a5280e704746c3406f9526482c4fd405f952e0fcc4fd401d864210549e288290c1e51246a8801d1a1d011617f924d01ba474c21585af24e64e82020c463017100b618080fd065a08d49ba930504ae3b9c771824f00aa09ba007c44b001200b4007804100be01bc03987130e2e456c39c8075008a046438b8739026e112c03a82ad169901ce0208119001200b4007804100be01bc225807308be01d43a9875522ae456ca60808324c219f4047919f1dbe10b2041c3370896081429880931c9e020a039c1030116191c33e919f00e5022e19b808b0522025c0528e4f061a118c58940a589620d6a04bc85d0a223162047c29b0875022e6fc8c5d069e2d32022c5310089020e56f885d0cd501ce14d807324c2304442e8c7c80e7317442e8cc880df010408c805f0082003c01680090d6201bc358844b26fa01cc389871722b61ce4156808a80e70a9414d808300e6217c2318b4d0a222bb2039c29100e5020e225875522b6020c045cb490a622d32041c75522b61d4c8ab844b0db2120403980b30a6234843b78d6280df112c22f840b08f61d4c8ab94c10eaa456c08182a5053601bc186816a80df01bc2988b051d6e2b1203ac45f080101be5648eb71611017e02081190082003c016844b0012) (ReplayFast.packedGroup 6 0x3462ac821f21fd01d606880d318c201d455140d39e5e0d142348ad90fda27fa068cbff00ea2912067c1c30a69032615b87068187153c97140c1865e509205fc32f23964ccc030867a816f052c1a39242814b29dc2298c3301162da429f86c70e6e0e5c1c480291021025e113821f1705024e0e093828123308c3f68c90811f1fb4667408b986601dc53b4087825204ac383408396d21b1c37a82f30c7e14fc0108bb70446027c05a827100fb33dc0dc8305009101d603a8ca10042333203ac7ed08723672039c2f708ca1be2037c5070af1017e2ac8370809f036484640458656058c02a9418808704fc8b7817902fe0d2a020c0630cf500be23483448047409435781a4803f0ba4008401d8fba0b5440f401188ca0d12007c0a70089002600f8009060a00742d180110046003c148805e8023008c00f8009060a004400e800f1a76168c0e440238012010c00f40098022003c004802f009e0464011840b008205d41488d5907fa2c42027c04f28f600bc007806f00e60a446c7407380ea1d548ad801f001e0a4453985830a6e046c25b8293176501be0078011005e013ca3d80750eaa456c362801f1ab234ec53194112292164404d82a504b62e9409f8c1f0e963552027c02f0022003c0048022805f00bc00f801d00670ca4064402f8022003c004802f009e01bc0398119017e102c019841f089a504c0968de880e735642268119006501be6eb8d511baa113420a94e50181013e08f802f8022003c017804f0392017e14b8d8c809f003c008802f01a500ce03a875322ae102c03e82a9008100be08e947b0012003c008802f081600cca728297168100cea3d80750eaa456c6ac8b1114c6355c2c180cf0a6e32348c48c1f07ee3552017cd511baa1054a72805e803f00440078009003e046408e8033005e0c3c679402f8b16298c1438a72803f007c00e802f0616047c2d180110bc500be0088009001e14a4017845f0816060c027828b14c620a46ab404f99c60d24529402f951a2cec6878dd508c620a200fc01f023251ec00f8011001e00bc03a87550d8a0474045829109a100be004800f0022007c6a8829100e5007e00f80110012003c017840b023e0c3c020c091164100be6a8828b1a1d007e008800f001251ec00f840b00ea1d5436284b529ca134200fcdd71aa22a3459d80411a1d00460088119003d0046027801f02be01bc027801f01f60074320800f0012004459d8b211686504c59f80750eaa1d7c8ad86a3010e144456a916715d500460278235003e0c0c00e8009005e17ac3b786a900b6035c91980112486169c09e402f80de007c00e800f001200bc727808322ae1d4c03a844d084a5002037c11f003d013e007806f009e02da03fc5c5056d013e00e801f009e0c2c03f85b101b901fe004800f003a01bc01980bd00fe107c205808f253a1714355831319e60a8c6c6408f8012003c0378033081604ec041d4c128e21a4203fc00f00de02dc004800f003a007c027806f006601d43a99157010604dc00e815b00df013c00f87c30039013e00f800f023e013c004800f003e025c08f80750ea61d543af915722b61a8c04780d1010e01bc5908ad50a22148c575406f80ea1d4c8ab801d001e393c041404f889a500414d8d16806702946c3401f803a003c0048033003e3aec037807f009e2a4c1548a72809f3aec06183810eaa1b14027914901360aa41308092809f1d54362844f00fe19041828e47046a013c61782f30212026c97185bf0a5e3c542a7404f80fe3aec6c680fd065e013c1558bb2818701fc75d802e80ff19041828e470cfe20b427485330bf6018c02685bd09a63a2a037c033003a007c23a800f001201bc0878ebb089e01fc03a87550d8a03cc045407f8bba361a037c7410039007e019801f0242010e897801c803f00cc00e800f0012007c54689fb14a60a6c539804308921f8a021ca53053629cc33f80cf233e290200fc00f0012113c00f804300ea1d4c3aa91570d8a30fc03740439b0e0b4c59d401f889e00cc00e800f001219fc00f80750eaa1b1425a80cf233e0afa00fcb3b08c6007c6874033803a1904007800928f600cc02180750ea61d543af915722b61a8c03f8a9514e653044fd80fd086a2a440438511145a459c520407fa8f60024007801d0066010c03a875f0d46036c07f807f1b1e0a945ea88390bd6062424f80c280ff1d548ad810b02360aa43aa915b0ebe1a8c03f874b10ba378c65d85eb054a127c5e9407f989e314428882a50bd601fc5fd411b9b16021c617410b846a099c18081f681ff51ec004800f003a00cc02180750eaa1b1461f875f0d46456c6798d17288a344c1008511054a0afca068b9281e70aa41fd40db80660482068cb3f2982362a047cb432982363a041d4c1019e327203ecd8d29822d02037ccf3298212d2021d47b1bae361c54682d31676010c6878dd300de37542f58e5b0312312ca6d83110ada32da037c2a91b0d010e14d8d8680670474a3d8009001e007401980750eaa456c021823500de01f454a89fb010e033c51681a9148101f611a82f900ea1d54362801d001e1de45a188cf019e0abc65f810901fe026c5ea879d055637a2037c2f928f601d43aa8de50ef22a42021d47b0012003c00e803300ea1d548ad86c5096a233c06782af057e01bc03e8c3f1a2e021c32887230085)) (q (ReplayFast.packedGroup 6 0x51c0d5803b205a390c1c583b480a3304c0178c3300ea5162026c05100fe0c9403e80d300a201ac0078b5700fe01f45a9811f13fe0bcc59e853f16d2114c03b86c30d8e1eb437a8737009a2c542e5831b269e199a026c02905fe18fc02482350ad606e40e3804c80ff01ac0288aef00fa01fc39789ff0fda2cf203fc07d001e01ac5ab8aef0ab245ac10c805116a6023ca2e89ff00fe0a5c58a407f85e606ec17f8323046a02b431e87ad0dee1c1c03f866480fb014403a806b16a60a8c581406b80a2024403e832500d6034e341888080d7014403e809100d6034c08f80dd0baa1b3c36280f5154a2da46ee40dd864a0bfc6a98a671ad214fc1798b6900ee482c36186c71aba505421e86f503720b540e383690099034e007806b1ada0a5c705407d80a25144028806b01a6047c03e40db8baa1b4c3db80f52736333a048c06b00a2003c03a80db267234aa03ec07d01ea02446a940db81460a2c79540a3a71e339a035c06b046a028c06d802da75200b206dc05100d6028c0078de10646047c55482f3046a0bfc31f853f16d201dc01486c70bda49b437a81b90ad601360f0804d1e11028e028806b01a6047c191876300fa08d419182ff007e3bf436286f30efa036c1798b69197216fc97182190376028a06dca4504322a3c29f91bb150501f603e8aa481a701440078cd3023e2aa43f68de0815b1bc42df92e30147095c29b93a480d70144007808f00d6028c056832314ae4ea45cb82231a220bcc29f8b6904e21b0c0dc9414815b028c9d4935b0d860a7c5e88b691431028e6959453014501ae028806b00eb1a0c364406b80a2023c00780ad00ea034c19182ff00d60a8c6ee406b85da11a407c863f0a7e00a403582e1045e1e7c9f440d39a2231fc3f68a5680eb0c8431e832301f201d410c81bb0ab24e6c71987b10f6a02cc05e86fb1a36080ca1f8157045e09ea056cd2b0d921a0c051c2a31c15023e08f805080eb330c9058cce80a3003c0178b251b46014403a8d3f0baa1b3c36280ad14ee2da46c4407580a2057c0904051805e33dc04f802f001e368c03a812100a2028a03acb2519ee364c41186d30f6e11a419086690cce4e6c14f85570b8a32849d58bb6801f00bc0078075225e30ca03ac00f225e01d203ec08f1bb901d603a800f005e2c946c4802f1a7e0c6403e8a7716d21b0c8ab80a50d22364a03ed2611d5101d6007830500ea19fc97b4075805e362429f802f00ea29dc04582f316d21fb43638ca10dea019403e8bb680eb057c007c02f001e0fb4619400f805e003c069807507da027a03ac02f00ea034e1f68cf680eb0fb40818d890a7e022c5b487ed0d8e328437a8065016a2eda007c02f01a6003c03a811f013f0a2c69f400f805e034c151809f14ee2a9433f800e813f00bc323811f013d034e8e18cf6813f367c8cd916323a501d61f68a76805f01d40178dda80eb00bc03a8c4c80f71d3c1a9868880eb027c069802f00f601d206bc40d081e370a03ac2251e5e035c65c86ad1ba201d46f0831508ca496c38887ad02aa0a945e840d780ea37841a284650d5a374203acebb00e9034e47a807b805e3134017807b02322cf203dc07b005e378418a82e7066e11a41a78291068a1c446a98cb922ae1a446e8843d0032040204fc02f0522354a03dc02f026e01d61548ddc805f00bc069802f01b6027c03a80fd0c7e0cb414d807b1a4901d66308aa316d21b0c8ab833716a20c4c3488def01ae381c03a85d525ce359c05985f1262e4eb4692829917c5035e27380d2813f00bc04f811916a1027e017809f01a70a446b3409f81b600bc09b8e070616116c63080670b6652bc11a810b0a6e095c6668135013e06ec42e81732351019e14d8d24805f00bc14d8c1301a603cc07e83050c7e08d4723832d00cd034e017833701b6035c51880dd18ce0a6c6098ad900ea0a4406980ab1845037633e88f51d76308c14580dc81af00bc079802f0212319c06d80d702322b6206bc45b01ae2ffc085829b1825042e11a85b301564c8206bc469062a027c9cd8559068a1ed471982b10df602cc05e82032796315a017c02f01ae00841488a6681af0464085802f27f6036c08794e10e22455c06b93fb16ae1a4438f8df4821f4fec36b94e10e22455c06bc0d705222c5207fc051168d035e2ea869100a23572017c0ff065a03f4017863f00f6035a07fc02f0216089406d833724ae035c18282350b66095c09a9165155227fc03a94e106564b6a06bc02101fd00be08c80db00a2042c92b830b01f6089429f82e701b618fca7087110e26455c379802f046a16cc90c8257065604d48d481bb19a62bbc4118cc2805f042c92b94e10e221eb48ab82e7005e2d5c5a38b031eee119414f8aef02aa2b0a017c691005e035c68d410b81b623ec33e874f244d02460488a66821304dc06d40ff8536295a079c291184503763a78c1281b7037407980db00420aa4552811916a5036e19b80db1d5103ce1548c62805f00bc66140db81b603761548e0281b712bc14d80db02be304a06dc29b0626538438a869f02be089429f8d272376341206bcdf508d2199c97393990b8a02cc2ab829f22f22f62051c689014500be6fa802f1bdd027e10f821718c101f604f82230c7e02d403e81de81a70084174831516e2089c19c8713054e0a6414786c518c6304c61181dd09b9) (q (ReplayFast.packedGroup 6 0x354a1a1c0091a910d060048d3e864f00246b4431b801235aa187c0091ad90c360048c56861700246dd430980122a62182c0091ba10bf60048d9285db00246f842e7801237ba171c0091be50b7e0048df485bb002459842d3801227fa168c00916790b3e0048b148597002458142c980122c92160c00916a50afe0048b50857700246c442b1801235f2157c0091b390ab60048d9e854f0024481429d8012304a14cc0091a210a560048d1a851b002467b428980123492143c0091a4d09ee0048d2884ef002469542738012308a138c00918c909be0048ad884db0024619426380123182130c00918c50976004887084a700245ec425180122e5a127c0091705090e0048b7084830024561423f80122e9a11ec009176d08ee0048be684670024518422d801229da115c009155108860048a828437002454742178012295a10ac0091549082e0048be8840b002450c420380122f42100c00917c507e60048bc483ef00245f241f3801232e20f8c0091489079e0048cc283c3002466641dd801232820ebc009199d07360048dda8393002455141c78012359a0e2c0091c0506f60048b54837300246e241b38012368a0d8c00916ad069e0048e06834b00246f04195801238320c9c0091c1506460048cd283070024633417f801237020bcc0091b8d05d6004897482e700246d8416d8012370a0b5c0091a09059e0048cae82c30024620415f83da4b1426381b082bb06fca16917482b700246d04159898e4b120abc6430c8a00ea0a6c1592191051616193068287002461185d718ad05060048c5717fe3ddc633413b80122d1c5ab8f7715dd020e07c8082826f11943a24131837e0c0406381a103d1000e8ab8002825b13dc140410b81f2042a095c557056d04a616294ce824f11d48fc80c10d15035e19980d680d70be403540458932011208dc00918fd037e06f904503ae410a06fd0b901be43b2087d35b0f41042e11892151c7d000e31e8321010e000a084c51b1c6d000e97380030c1503ee090832b037e03ec14641078bd6127a080d159069d03fe2b485f908e5012611a80490056095a079c02b1ea1008e81280230d5e0dbc2e840a582ce14640da40a3814a028a071c7031d050376a3c803a81b717042d6812681af0b5411c80e70415034e17c93f0818706fc1808866816b1f047fe40ad8ab212aa02fc53d05ea017a052c0eb01ca41a2051d00101c23fca04fc0af25e5025e0a3947c811f18ec17681bb063a4c9c126408385da0c74009407f8bd6519a03ac081041501be22a94da802706ec29e863b00de09040e6801280df18ec9c98243247e076a02bd1f91cb6188c3454051865e17aca0c813c805f035c0718df0801f014408e806f001e00bc028807500ae3d7203dd2c91af901d679e806f801e01d40174051805e003c02881a9005e1d3c007805100de00bc35b86830cfe01fc1b1807a80ff2d4c0418b1480f7023c03f807a811f32446b38d691ada2e9c2ac821d0985020e14a8ac280ff036c03f40758d6e1d3a037c00f005e08d40288323061216fc0b092e280cf019c04b8ccd04362f8a033cca11b3a08745db4051824239e4017c02f00ea019c0288ce7052e349a028c05100cf020c0178075005e0474033802f023e023c6888c7f1a4a349c6958a57160615642298e3327321ec43d987b50d8a1cc434f8d05082e141c03780e101ca0e4c083408f80ce00bc08f82a31bba333c5a98e031c162a94229808f2735024600680b080cf0fb4017c02f00ce33dc0078637013d020e31b800e80cf00bc0078637244d00fe093820c805f00bc01f8d3f051633da01fd227005f00fc01780671b3a328467b8d89164a046453b80a108a6528436187ad0d5a3ddc6c94067805e4fe401f809100ce020c14d8a5716060ba435694090689024608c8b5116062bbc172834508ca03fa017d3f9007e04440178121194236742ac8e33016602f43188d92805f00fc9fc806701060c842348559068a4e6c14d8e3305621ed405980bd0df6346c9e5802e811f50843d8403fa7f200fc47d8da2807f23ec01f4083853631fa03ec15d25d500fe14d8d2a805f087c101400f801e01f4703802f1b3a00fc6b3811d16a2514403fc0f51c0500fe03f800f00fa381c0178d9d18c2047c08e8aa316a200fc362808280ff003c0178d9d00fe01d4701408396d2376a03fc00f0546349203ec00f005e367433f874f001e00bc1f68d9c80f72fa470582951ad901ae11a87030a3e420c279861e80a30a2c051404d85e64e7a009c219217d003e017800f002604746194013801e0474009402d99a635b40ac8be8802700bc0288da3002634fc007802d009a046453b8d8916d21b0c3d6875d0eca01ec6c94013801e00b4026863f060a391c0e281c7046a15ac0094051805a003c017811914ee01346c4806b0116029494e80511cc64af4061405180ca020a026c00f023a003c017804d005a362467b8051013d01ae323919b233d014629f8cf71d7604643568da314ee022c6c98b6908ca1b0c36387ad0dea02d40aa8bb6805b00bc0078ca1005a3622026c02f27ee33da016c7ed023229da007c02f001e01346198ad928a20144633802f18660bfc31f9297046a00b41918c63046a3bf43cb920b18ae2ffc2ac8e33016611ac3ff87250b8a17fc2fb8c410a0e105c3de8591055603943bb825716e2) (ReplayFast.packedGroup 6 0x24c0aa818f0832026c928801d00a5008608c801b000a0084002801b023201cc1888011000a046473f837b0a6e39740a2806c8023046402b801b000a047402c82eb00e60084188849d034a0044182402183e20e440104073843e0e44045405983ba0aec0d982fd00e608b200ec3011cba052400e81e880af04640028e7f00ae006c02c836300fa14dc1bd808b843e00840f8407d800a006c02b801f00b23a5408e80ed06d612fc765405980ae0cd4320801b000a016408c801f1cba048c0e0807c803f022c010853b003d022e14d821680b3003c02b801b000a14dc08c802103e20c4404640578036001408e800f057614ec02c8057024e4b1408c84cf045a063c04d80a104460a3202bc00f06823a5404581e509a64b1402b80c322de404411e40c385160a32045ce95001e022c0618057035d030e0458e95001e057a045ce95001e08f4033808b02b2061a045c0570fad01660f68005023a0aec29d801b023208b40ee818f01420a3425b8267047a019c1a08e950299008622a82eb0ca2063c01087ab01361a8c2888291054a0d342b8824e804311541758651031e1eac05086a30a22046a00dc08b00360a6c0108291054a01641a440218eba0cc40df820900b6024c07e80c30602068407980248037022c010811d00360b840c19447018a0db2045c11d01160d04010826d066206fc104875d0126016c14581310519022e08e802104da503411e875d09da031c043c29f05190086002853d05ea047400d8021044a021c22a874b031e536c3d3809b05720c5437a81db026a091c0768f1d04ed021e01081190036001411583151cfe536a010c119023a08b4002811d07de0aea00dc119000a047400d401f85360a6200dc00f1c9e4df41b7801b045a0aec045844080370a441ca838d00420d2a002c11d001e056c00f800505064a741d793b2800b007c08e800f02b60014112822704e208eca0683aa800b0474007815b003e04641a9868703ea0ecc304811120aa001435c878706aa008414d827104f6121400d80db2205007e08e800f02b6007c0ca811906a60ba41ad831107420ecc19c87130d8a021c1aa809b0142008413d82710b720624308831b051e08ea00fc11d001e056c1ad83ab023a003c0ad86ad02320b8c00f835287670474007815b05520d5a1d7c27907570a4418d43a782b60a9411d42bd89fe160a018c2f7074a00c20bfc559273638cc94f82bd0f6100c6234863d0061041e083817e80830cbc02043a588d21be204fc3010292027a1d1c00f06b1088e32082672866048a100c201044e088c13642c7858e09b410f835e8743056c10f835a86db0a7414d826c858f086411281dc8287087410c8242820f03f400082c702ce041c0b0811d0562050c1b3c2910685050e8b3829b02d5041e0a182c702ce0d9c1a1833706da0a6c0b582a501da041c0fc436d801e06e40bc8315023201bc1104367823a0d9a163c11d001e0b1c1a1836785220ac2163c1b9058e0464110814302731154188851129b61c4c09c8160858f05ac08e81eb85360ac20aac11d01d9050e08e82b0828305243ee40f785520982018c0f70a7600c2062c0c50207003c13840c5820608cc08c826f05d6098c2348345028207ac062835f0156090a062c30d018a09ca0a0c2eb08d20d1418a871122ae1eb40898745016617141af93170285040e17084550c8e098c18a810302820c3423281550486089c107c36f06f5050633081408207040c17583150f621ee425c86a3058e144419c822706be145c107409d8642538a038c4cf04ad000e3a58441031e1e84038809d00050b6624a928881df03bc83380eb1ffd03be07280e11fe102d605a80f101de3faa015c2d900560952156c2d3059606f49a982c0841f08141e2824281db0ab415480ed03660db4151828d046a0d9c007815b07421ab417e82af023208b41d187a10f5a3ddc3a681dd0aae083a1d1c7190e9616445c2826c87430ab415482c901da003c0ad81b305460a341b3836d055e0e8405580e103ba4e6c3d886c522b641341168eb704da4e1c15d40ed855a0aa4151828d01da0a0c1b682ad05520a8c14683670232003c34584e904f2003c0ad9377057609b41f7822c855b0ab414d828706ce0db4007868b074a0e8c13081c5044a40621d2c2ad05360a1c1b6836701d603940078357038a0e941608285074609821d2c00f06ae07141d182610a7a063c08c82148747003c1ab8eb7008608521d0c2a905460b240d982af051a02ac719855903b90e5e007868a840308f4121822504010e561a382910575008e01181b5202207e21c6c26d05c30a4413941a186020b840d0838e811b0d4c10d81f1039239fc3d14087a09a0e32018c2f70e0a063c22087a10062455c0438113011a04521c9c1bd05a60afc38282d08723078429d81f2871f0b147d6438d89ba0d52004c0091d3900be004802e80f7002403d40678012019a016c0090059003e004800e81170024045438b80123daa1c4c0091d0d0e1e00486c8870b002492b4381801251721bac00928810dbe00492ca86db0024754436b80123d721b4c0091f610d9e0048f3c86c7002473443618012228a1afc00917fd0d760048aee86b700246684359801238121abc0091c110d560048dde86a700245534351801237721a6c00919210d2e0048a668693002467343478012)))) (q (q (ReplayFast.packedGroup 6 0x1dc146401f88d203e42ac939b0f3e08643da86fb056d006600c82b100a60d0c06280c7020e0b7402983430632003c0dc8015003e08843408179006205ca063c10705ba014c1a183190176003c0dc801502ea007c11080c702f20224234816701320c9406640c7820e0b7402983430632007c110800f0372115419480c704220c2ca7180cd910205aa063c0530686031614b816c80a7007c110800f0372115408382dd002a05d40118167063a02240bc805323ee0c2ca71869109c605aa029c015003e08840ba810705ba003c0dc802302ce02240bc831d0d0205b49a9816b05f208d43bc86cf0d220c2c23685fd101202fca3c809704c9007e00c811f056100660298179001e06e41b3810705ba0c4c00c830b05521a440b682a522ae07e4388801500fe14440b340198752014c0bc83670bfa11b48fb810705ba003c0dc8337002a1a2c270841901660fe4142801902c212ec11081670272007a029c107001e06e417582dd05220d0c234833700a60a9411a81f91e0a059c1a280148187047c076408781860a9404340c3847a0a6c12840af800a005204ec11f26a607c2046c2f925e5022e34083868113115402f817e81030bac17a826c80f30a5c1ab4075801e0eac0ad4065832a0c6c07a8356802b019400a828b038d01961448065002a071c14b81c505f2506c0d380790746047c08e81c9057e0bdc97380750d9d01e600a81c7017602ba03ac3a308aa456c32886c5091600540e3831901f218ec3bc822f0d2a07441e2826280cb00540e38291055d006e19980e700e9005603c801b057e02040d384690046078418e8015023e07241d1828903fe0192040c3a3002a047c0e484550046078400d82bf051202240e285a10fe60b9a03cc0150115006e0468015802a02740e44015802a030c15f4015874608d407e8081038a3d9c173801503c201e4062401580360abc11a8311002a031c2e285eb026e069a063c01b055e0c440fa832d074611540078e232396033406380671d5e1dec3b084fd0b22049c2a240c78746010c062c26307de073200ac3a30f621eb400a40c380360444090809d81021e4c0e24081801e020200ac779002a0c04131401b801e027427586810036071204ec09d034d02be08e82be813b0e8c08f811d039204bc15f4065874618ec007828905e2023415f80f901160c8c08f8023003607240f081c526920c741bb86c3034e01948ab87ad08d217c408a85c304fd022e0458288811b0a2408e808b85360aba044c00f0035020600d860901d9006e04082f9023a047c15f81c925ee008c0f0823505f20d6430486850ef21b3c8d382e7102617f440483a909aa13f4a3c856100350206144835926a6047c0e4407785160d02039c157011101960e481a7057e0a2404082e68093098429e81c4805722141e74023804601940158073053e0a8c0fb402b804604740328077009200ac2e285eb0be2022c14a8d7b04ed022e08f829f040a082c129808188aa027203bc2cb053e0902032c11d023e01240118163095a019416982cb04de4d2436587ab0e960afa032c06502c60c940158023275209dc15181930bca17bc104938b01010126007802b004609ec024823b023a06f415193a906ae17ac0ca4049801e008c14f827a805700ac08f8023023a003c03b82cb042e0124916829c809309ec024808d253a09da03bc00f023a00ac011808b245a01da046c10f0b0501de9d5838b275601dc9a486c30d961eac8b9874b04de09849ad84a50305022e01593ab023e0a7c102407d8542085203bc29f047501ce128829f05560a1a015c02b00460e1a036c26f1c66060a024c22904f500ae19e800f023e008c01580270092058c14f805c80930cac024820880bb08ec121820507de080a024c207242500ae19581bf05b6084a013c27b053a085c1f78298804706a417c811f09d6003c013809b0046187c24f8049040e00ac2c8932521be067c03b40498046187c0b8807d0ffd008e011827900e6008c013800f09d60be40d4866d040e00ac30e86848057058c0b7823504ae177c0244023804e003c08e84eb046a0be4195900f005619b403692dd2466095c02e82090a661a14312862300aa1364011406d8cda003c2f8868480570474013807d09f217fc95a9232804f009c01584f90a020832015c2f9046a009c12c858924860cac040936b00d9009e17c802b0c3e1ffc0b78171004e17b4103807da56a0be403692b5023a0cac9e49233015e1daa03bc23b1d7e0812039d2b505f20cac9e4872502e201b411b878880db08d4195802b04b2490c01385ad0111016602c80e901e23fd202cd07f01ca401a02bc29105360d22029c1eb02d50046002811d00221ab414881c6809b0a4418740218a7a09ac328401b812e00ea008c2af000b04740108005023208b2002c021023a0014008826d003607743a587a70dea013415d4021800a014c22a80570622047400d80110041014e0088053023208ca029c00500a6015e00d8057023207c202bc01b00220d7c002845529b6001400d801106be1d2c3d386f50a7a0bac08e82c70572077c03b81f280a70c4403781190036003c0464021858e003c10740118022001408c811d0036007c15d828d045a14ec28a4011802211bc08c811d001e015c00d80050042077415d81b3045a0c7c29d87050ab21e843d686650b8a) (q (ReplayFast.packedGroup 6 0x14e03a804d010202bc1a082bb02160052026c04d001e014c09f830103f9042e0858e3a809b01341488346809b045c03a80af009a0a4402b82cf027e005410f8031069a065c003411781be01d424e801480eb003c03a827b0536056a03ac07501b61e4c07640df815e037a012c1b5022e00920b3c0af031605bc0b6404d809a06ca058c0af0709025614d80af059500f604a80b1007a0e3a0b2c35526a60d420a1c27705160c3a03bc17300ee0a5c1a44131835a06d401e93a6804b05940124019a1e2439c00c9018825b1a1c0238012825704ac096851c82571494000852680630c84018411386260404089411d8f760004292410b8f42455c14881b30baa0b22083c11f000d03d60578cf1024103861a681d7032203d41ae40558386015490940df86ea0e1416440cb859e0a2c16540c585360a72042c29b04ed01a6771809080970b94178815a808f080400a4039a1e640dc8258039217a232c88d800f026244ac82f804700d20e7c00a913b227e050c04286bd0dd6012c86e819b2322226c01181230d0d00e60e980c48003000426484cd0072146c0764039a1760e1a000c51b072e000426684cb098e132440683cf0136003c1b7811f000e003c0c7835704e204e406f400181c2133426384c9020e19fc08f8007101a0dbc00083bd04b60924013400181c2041c08f80070cfe1334264836f0196131c07081070cfe0dbc01c811f0002146c20d9283073620240b98026820f146c1cb40e1898e132428d86850d120bfc96840cb8a36096c04d818f06ae1334264851b092e1254076829721760be418d80630d0902ee0248356812f5304175915702cd018e11a809700c502de275812080c3018400a409f84ee0e0c105407d860202da030c36f0aa20b1c87c402186b6469c17140138aa20dbc87c400781b6001c1a5802100c207c405782d3000e0d2c03e8217064a003c1a9801302aa08cc4408681045641ec3d09387043501f6003828b06950186003834b00c2085c00982330376003c1a981550c7601f410a811d07024c6c3d08617002901f60308217001e0d4c0098155046618ec003834b00fa0474169407d846206ec18b80f9021650fc18486cf002217541154061800e04741698061042a01f44408681002a08ac00284da80fb0ca411582cd023a0b4c17c8013046606ec007835302aa001c1a5826901760052030c007052e0d2a009c0070696004c010c2970429004e17d8007023a0b4c0ba8013035200540f884db283608aa009c107000f003c003802303e1001e08e8353002a0b4c191809f000e08cc0aa8013042e0be42758235004202ec3408efd0455004e0038233023a004a003c11d06a6005404f820505a6086c29d8029000e085c17883a500c208aa003c2fb023a005404f82d3064608d47738021014e3b8c11580550ab2001c719406180c201f204fc11d06a60054169809f042e0bc4065822b074a086a065c09f01c208cc17d92f70d02085c1518214813f038411982fb25ee0c8c08e82d306a608d45c281890d0208542c8831d002a04ac04f85c50bfa0c2405e91a7081e1b3c36886ab22b61a7420f861b0aee192a04fc13f0ae20bec19193330c3e0eb4065805b013e15ba095c0e104660bec97b8323023a0b4c11a8b8503121a042b8809308e204ac336856726660eb43b5933f022d062600a822b0d0a1564719861d000d04ae10a8235170a15c4404867b0a5a0c241e185fb081e3d0404b809081c30474169831d06a6005431d838106460bd410c81bb0026085c17c82350176455c37b8efd0e0e1a4411583090bfa04ac4044013802a08641a982d3063a0e0400940bb8a7a1bc43d0824d24b21932010c2150556081200ec2190041001600280bb059e05d40078179071202cc1d482d10a760fbc0c7826f0136028404982cb003a08dc01282b30832001414b82c08177038405d800502ea003c0bc8187831e14ec1a34179837a02ec18d4175869602ec16940798352001400781bd06360d6c05d807907d6136c0ca4079801e01e206acf5101a905ce151807682e3439c87481312031022e34083291102022a0a2c1710349015e02b8052826f08e42d380e2813b075c04e811a81d7401407580f1214d03ae07590a9048a3bd48028137028a429485183b1073a0e648e740eba00a05cc852813121460f04075906a82e705cc27a8175215642bc007839d073e0dbc34286a508360fc433d4175912205ce31790ae82e308ac5b4818282df07dc10580f5047d05b60c5824082d70b3c149824082cf1c44a3f416184824e6c105415f86d205660fb8297047d03f607e8fa282ab0bdc17a8232829b21941b0818302fe09ba06ec2df0362469c0c8406380c6037200cc37d003105262858018828b0dfc00c4139882e006209bc379003104c61b98018825f141c00c410b8632042a030c68100c1049e11a92f08247004415a411585f20952022c4a70089004e17a8012811f03e404740838432020a048c157039d005e00b80908023004408a41198536046a08ac5a10bd20f5a06dc0db0029044617b863b09f61d2a087d21304fa0b140f7410786960a2c10b40fd89e6130205ac0e9016903ce3ef80f1210d03a607080e901ca3fba06dc0050241033606c83892111018601191d322a601841bb40c789d60e1a062c1990485027604e835a80ef0c9c145828680a7) (ReplayFast.packedGroup 6 0xc8c00082db0b5a024200cc00d0016006c0b18015015e00a405b80191d6e0b1a014c00d046a006c00581ab072e18a48a880da8033003411a801b001606ac06d80ed0606049c12b862d00310036005801b02c60034014802b001e0182015c00b0036058c006801500520b1c0b480af001e0e5c31786870246192491980f28053002c00d81ab001e00a418386e48053036c006c01b09ee00bc005811f000e0c8c00d816309ee00040ab8015015e003c1c3862f0c461a0400681bd04f60654032835b05de007c05980e904e204a413f82d50079003608f8007015e003416580a1002a063c29d82d0801b002c08f8007070e1a0400d8163002a00340c88017806207ca006c0070016006c0d58181002a003476187b12736027c050818f0a760692006c0af000e00540a681250112060c04182768017006c27b800b0a4a0034011817b1d5e047c0148017070e13dc757803e805313ac31187fe801b1494005801b09ee005405792ff232205f4192800d00b600a4989811f00aa0144440862f0c461a041ff83890056016401a857303aa01b202ac00f098e04342a64051803613dc0be805b0a4a002c00b8387007f18bc05a4029803613dc0be800d25fe002c0d487e68017021c00d84f7001e03b400592ff03363abc3b786870051002e007800b008e00fc3148687002200ac11a80db0606038a01fc00b008e006c27b80db1eb20c0c1b58137046a0cac38180728017002c9be804c805f1494000851c8053006c27b80670a42132c0b8401b801e00a400d802f007e014402a814f0d5204b202ac055005200fc0288047001e0e9c017801b002a02bc075810b0486090411e90f9050a188c9b9405580a2003c2a84051807e00a40578121005e006c406805100ce028c3548edf0c5e015432485b50af5028e01f802900a202bc090880d060e00bc00d80b900ce141429b84f1015239e405140a9802a02bc0ee82c9015a06ca028c029015e04841b2801a807f006c01f940d007e00a40578121060e006c017800100aa07bc9bb8015001e014434384f10146077416481b309b61564072903e8147003c343801502320344029403f803600bc0d68029015e003c01f8045024617ac354828103c64e9a022c00f0d0e018201fc01b005e0004022803e809f03dc136402f805203b200dc02901da00a40268011003600540158067058e4ddc02b402b815e0364027862f01e5006e014804d0056001c01780ed0132131c00d4099815e013400880d90712003c1b78035a1363ffc31780f1212500be00780f50a26092c962402b805202bc01a4029802a02bc007811f005200bc0158023000a0264054819500221a0402780d91102421480080a3031a08ea054c029005e00ac011811f000e00540028099276e0c3c06b8629051609dc0d481830a7a063c04d80a90411026608f8007015e026406384ad04dd031e057800f037a0fbc1684099a57e38ca015c11f000e00a404c9153018e188c14080b300ca037c30f80ef242600bc19e86290c5e02840c785370056043c0a7402b800e038401540ef802a02bc165827709b6046a032c015015e003c03281bc81c302840c7853703dd00ae0d6813100550266014802f015e02640088681009e0e2406c8881210a40040c680a304a20a2c11f40a38d020fac09880a2813300a4017811f000e0054057806b01ae18bc04c80df026a053407040df835a03ac067409980d6001c00a8005013201ac05783c50d9e037c1ae92e70321037e03583c50d9e4ddc0678015015e0874324809b031e14ec0b580cba5ce069204cc007002a02bc00280cb028611a426d80990235033e00a80af04820974067824e805f047c0038015015e0b34161832506520c8c19d818b00d600bc06f80e186ba06441a6835f2306175206fc007002a02bc0a68135024a06b412080cf8112082a035c015015e003c0de817900cb065426d835a805f062c017824f069a4ddc145811a805f062c0038015015e0e1c3bc93770f620582014c11f00520c941948323067601940b381ad026a00bc9bb838680cb02bc0078065037900be0038015015e0534070402981fa047c057806b000200bc014861f07b202da014c02f023e03f403580df28da000407782fb025604f40a880cf04ea14dc0148ee6825700bc08f80fd00d60004095411d82ca0a62077c02f023e03f403581ad01be00049d3812b015e0b5c0f140df801e1a14063402f801e00bc34280d7867e0be41c3402f805e01da024c00f01bd00be007802f06ae0a5c18d402f823e03f403581ad027e04d400380ef05f2000400a826100922194014818f03ae026c06b801b005e0eec03940ef823e03f403581ad027e0054077853d022f0a5c13940ef823e03f403581ad027e003c2a8811f000e063c04d80af01de0364236811c80d7001c007823b03ee4d4c128806b02b103f60078181031603ac19d8685099a3eec07e846d06d202bc035828103c6054a070c0af01c103fe00a800f020608641ad402f804602bc07f841b071200bc06c90928037003c16c86770035042e007823b002a14ec10140eb822e042c0754117834604ca085c185033a403205cc05503dd026604c80b9063a0d3206fc27b010b0a8c1ab4053809a03b4042879301b50136026836a809f02bc1c4804e809b037c03a804d00a6042c139834708a2536c00a410b8522))) (q (ReplayFast.packedGroup 6 0x29c03a400b8006001400480a7000202bc00580950591002e00180050012029c0088015001e002c025800d00260bf48d386cf22b638ec15d40138536002a006c003000a002405380db060e0cbc000800f0026003408c40138006001400480a701b60c1c197800f03ba00360ae91aa801700240088003000a029c0008015051a0a5404b821f010e01fc08c4009800a000400a80af001e030c00380db0046027400582ad063a00340098295234e1b3c8ad87050011004e006845526a6538c176400d80020122005c0c3000a20242ab800700020054007800d014209ec143800b025e0af2006c0c3001e0004003800d04f6002c0c7400d800e0054007800908a630fc36587ab0e0a0212002c001000a01da005c007002a14ec004c001001e0472002c00307d6015c000ce7901b600040098003001e0014275823506464ccc34285e50bde0b6c0344005823e001c0098009002a0014035801d001600342c1917b003d00760038009002a02bc00786cf0da6456c3db8705072607cc00cd39b03490036009800900d6047c0038003002a001402180cf000205dc00e92e7032200b400c400b802a02bc29d80cb05a100060098009000602cc006811f00ca001c1e287b10d9e007c000800b00060c0400782350ed601f40a0401f802a02bc09d92e701b90006059800900ca033c000939120210076057816a80270034019815f001a0ca40018009060213ac11a801d05b6004c773814b08e2010200ec66f0cda02fa00cc21d2101004e0018301001e07b41c780710fb9003600180011c3d002e04980028013000c0d4800326fa02bc07d804c8007000c007836e8007000c007800d00161a1400480d3070d002e00680090016000c011800f023e001c01380a1031e00ba005c00d0012000c00785510aca000400a82f9023e4aec005805d029200e2005c0010212029401286070075002600785510012000400a80af02b60b2415d86870366020422890f9001644fa006c003001202bc007919f253a154400693b7002217ac12f862500f60e24849400d872e000c011800f0aa200341ab826106a20fbc083400d800200540978139226607ec08f8005212d000e0078019003a001c001835b07de07ca001c0af003a0e04003801300060064007801f06ae0b04014809b01420034143401f802a006410c8001001e0dbc2a8812f21e5007608f80138006003c00940038032002400a8003058e07740228009015e0b2400a801108e206ec18e80f9001e056c29e80810c76154415d80cd1c760cbc2f580c10f42155c37b80c88007006400a80af001e00741ae835b0a7a007c0c8810705ea005429e80f90005007e007835b06521a0408f8881000e145408d401d8116006408f800705e60054057800f003e06f40d8853d08aa219400e818f026a0b3c04d80a1011a0b2a00fc019023e001c1798015003e1d2c22a87a900be1a840a2401f802a003c035819500ca0c8c05e801f0be20b8a00cc00904da047c1af80af04de0c741b0800f04e20054003815508aa05fc0c1836f031e194405087a10f4e0a748ab869f0d220c3400882610032202408b401984c2002413682f906520d7c00080150aae15842b3857f04860cfc03181b72452051ca3c82648013003c19b802b0012004e1cb8060801302bc01580090032004c00a8011006200840378035000e0e2401b82850029008600a80af001e06f40808020806b0cdc00980db002200c4057802b0012006401a803786ba06ec00a853d015e538438981d91cf20b2a01ac0150a7a00441a782850e221c4c05980bd0de6456c3b781e72412023c14a4031815e00ac0048019001e09c4137835f061a24b4348402b8026003c19b8e4f002a02bc00782e100560e2401882850226119c1714031803200ac05782e1002a003c0de853d0aa20332015c013066e003c38e4019802a08941708015044a0cdc1638047002601fc0274013866e0054057804d00a6004c02382c7044a09bc05580c48027003c19b86870025003600a831d0222219411781350229002e2ba83708003002c08f802b001a003c000827b000e006400580150532009c01883eb04ed00360158015001a001400380190016003c05080352692063c361853b22ae4b9c1b783eb034900d6006800f005f0a2c18d402b800e0004057800f003706f416593490d961eac1c9400b801a015c000c00d001e0004005801b0aa2026200dc00101d9002e00d8301001606ac00786e4800300340058015023e0004003804300f1000608f80070036002c0d580af001a0be406a8015001e00bc04d802b21760004079862f00520a5c0c3831a800300bc04d811f000e003c000836f031d000600d800b03560be40158257047242eca558e8b005e026c057800d01aa0004007810301fe00d434280e7267900d608f800705e60034007831b015e06f400d800b0356506c317819500b241ec0e986c3020900ae017809b002a003408f8005000e006c00581ab015e0be406a85911d7e00ac06980ff211900ae08f8007005e026c2c88ebf001a003c015831a805f006c00581ab09ee00dc99f825a805718a414b8029801e0d5c05d818e8033006c27b802e801b003c00680190016047c003801b0356023404d823505f2095c2c88ebf02c60d6c00a802902061fb41aa40298016006c0068019035608d417c825709ee) (q (ReplayFast.packedGroup 3 0xbc13d40038012002c01180050002000c9ac81428017001400a80af001e00341ae819106b6002c00b8006801b003c0068355015e06f400a8005032a4e6c3d886c5000209ec004811f2346001a006c009020e003400280010006072c00a8011054e05fc13b4011801a001400a80a12692063c361853b0f5a0062006c0af0002005416582d105e238ec3d486a100164d24003400b823e0026002804d0006036c1b28005001206cc03a80af0592000414682f108d200540ee86f90575002600280750002005405780b100a60bac0048119043e0d1424e846905a10026002804d0002000ca068086800b002c0048003000a) (ReplayFast.packedGroup 0 0x12047c0038001015e003c00d80090016008c000800f0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39070 : (runProg 6 (evenMask 217) (s39070,get4 s39070 0) p39070).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2504 := (m.upC 48 0 [32, 16] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3927 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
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
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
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
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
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
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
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
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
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
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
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
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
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
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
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
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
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
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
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
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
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
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [12] 0 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h12 h28 h64 h72 h76 h80 h103 h104 h106
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u71 := (R u104 (R u80 (R u72 Z388 72) 80) 104)
  have u70 := (R u104 (R u80 (R u72 Z394 72) 80) 104)
  have u68 := (R u104 (R u80 (R u72 Z397 72) 80) 104)
  have u88 := (R u104 (R u80 (R u72 Z399 72) 80) 104)
  have u16 := (R u80 Z777 80)
  have u92 := (R u28 Z1413 28)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u102 := (R u104 (R u103 (R u72 Z2060 72) 103) 104)
  have u100 := (R u104 (R u103 (R u72 Z2063 72) 103) 104)
  have u112 := (R u104 (R u103 (R u72 Z2065 72) 103) 104)
  have u120 := (R u104 (R u103 (R u72 Z2066 72) 103) 104)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s39070 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4182,(R (R Z6778 u64 64) u68 68),(R u1 Z3 1)⟩,⟨Z1167,(R Z5069 u120 120),Z1167,Z1167⟩,⟨Z2240,(R Z5427 u120 120),Z2240,Z2240⟩,⟨Z3046,Z5862,Z3046,Z3046⟩⟩,⟨⟨(R Z321 u8 8),Z4308,(R Z7320 u88 88),(R Z321 u8 8)⟩,⟨(R Z1410 u92 92),(R (R Z5148 u100 100) u102 102),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),(R Z5517 u120 120),(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩,⟨Z3297,(R (R Z6098 u64 64) u70 70),Z3297,Z3297⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4447,(R Z7685 u88 88),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1531 93),Z5241,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2616 113),(R (R Z5608 u100 100) u102 102),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3561,Z6374,Z3561,Z3561⟩⟩,⟨⟨Z989,(R Z4583 u100 100),Z989,Z989⟩,⟨Z1838,Z5334,Z1838,Z1838⟩,⟨(R (R Z2866 u40 40) u64 64),(R Z5714 u100 100),(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩,⟨Z3829,Z6574,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4207,(R Z6846 u68 68),(R u65 Z31 65)⟩,⟨Z1212,Z5087,Z1212,Z1212⟩,⟨(R u45 Z2301 45),Z5448,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3081,(R (R Z5960 u68 68) u71 71),Z3081,Z3081⟩⟩,⟨⟨(R u12 Z471 12),Z4347,(R Z7500 u64 64),(R u12 Z471 12)⟩,⟨(R u28 Z1428 28),Z5182,(R u28 Z1428 28),(R u28 Z1428 28)⟩,⟨(R u113 Z2512 113),(R Z5537 u112 112),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3337,(R Z6158 u71 71),Z3337,Z3337⟩⟩,⟨⟨(R (R u80 (R Z826 u76 76) 80) u112 112),Z4470,(R Z7762 u64 64),(R (R u80 (R Z826 u76 76) 80) u112 112)⟩,⟨(R u29 Z1569 29),(R Z5259 u102 102),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R (R Z2677 u100 100) u120 120),Z5641,(R (R Z2677 u100 100) u120 120),(R (R Z2677 u100 100) u120 120)⟩,⟨Z3635,Z6414,Z3635,Z3635⟩⟩,⟨⟨Z1005,(R Z4616 u102 102),Z1005,Z1005⟩,⟨(R u104 (R u103 Z2011 103) 104),Z5352,(R u104 (R u103 Z2011 103) 104),(R u104 (R u103 Z2011 103) 104)⟩,⟨(R Z2972 u42 42),(R Z5745 u112 112),(R Z2972 u42 42),(R Z2972 u42 42)⟩,⟨Z3873,Z6632,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4240 u120 120),(R (R Z6882 u64 64) u68 68),(R u65 Z71 65)⟩,⟨(R u28 Z1309 28),(R Z5106 u102 102),(R u28 Z1309 28),(R u28 Z1309 28)⟩,⟨(R u109 Z2324 109),(R (R Z5468 u100 100) u112 112),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6004 u68 68),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z524,Z4374,(R Z7560 u64 64),Z524⟩,⟨(R u29 Z1483 29),(R Z5199 u102 102),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u49 Z2530 49),(R Z5558 u102 102),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3434,Z6218,Z3434,Z3434⟩⟩,⟨⟨Z921,Z4506,Z7844,Z921⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5282 u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2751,(R Z5659 u120 120),Z2751,Z2751⟩,⟨Z3718,(R Z6466 u88 88),Z3718,Z3718⟩⟩,⟨⟨(R u93 Z1076 93),(R Z4699 u112 112),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u106 Z2177 106),(R (R Z5373 u100 100) u102 102),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u106 Z2992 106),(R (R (R Z5779 u100 100) u112 112) u120 120),(R u106 Z2992 106),(R u106 Z2992 106)⟩,⟨Z4124,Z6664,Z4124,Z4124⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u71 71),Z4266,(R Z7165 u71 71),(R (R Z139 u68 68) u71 71)⟩,⟨Z1360,Z5127,Z1360,Z1360⟩,⟨(R u45 Z2385 45),(R (R Z5499 u112 112) u120 120),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3211,(R Z6046 u70 70),Z3211,Z3211⟩⟩,⟨⟨(R u28 (R u12 Z568 12) 28),Z4410,(R Z7626 u64 64),(R u28 (R u12 Z568 12) 28)⟩,⟨(R u93 Z1499 93),Z5221,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2578 49),(R Z5588 u100 100),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3496,Z6272,Z3496,Z3496⟩⟩,⟨⟨Z962,(R Z4540 u120 120),Z962,Z962⟩,⟨(R Z1787 u39 39),Z5311,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u103 Z2827 103),Z5695,(R u103 Z2827 103),(R u103 Z2827 103)⟩,⟨Z3765,Z6541,Z3765,Z3765⟩⟩,⟨⟨Z1120,Z4723,Z1120,Z1120⟩,⟨Z2211,Z5407,Z2211,Z2211⟩,⟨Z3026,(R (R Z5810 u102 102) u112 112),Z3026,Z3026⟩,⟨(R Z4152 u100 100),(R Z6708 u64 64),(R Z4152 u100 100),(R Z4152 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4187,(R Z6800 u68 68),(R u1 Z14 1)⟩,⟨(R (R Z1195 u71 71) u88 88),Z5073,(R (R Z1195 u71 71) u88 88),(R (R Z1195 u71 71) u88 88)⟩,⟨Z2248,Z5431,Z2248,Z2248⟩,⟨Z3052,(R Z5866 u112 112),Z3052,Z3052⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z4315,(R Z7338 u88 88),(R (R Z325 u8 8) u39 39)⟩,⟨(R u28 Z1415 28),(R Z5155 u100 100),(R u28 Z1415 28),(R u28 Z1415 28)⟩,⟨(R u49 Z2497 49),Z5521,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R (R Z3315 u112 112) u120 120),(R Z6116 u71 71),(R (R Z3315 u112 112) u120 120),(R (R Z3315 u112 112) u120 120)⟩⟩,⟨⟨(R Z694 u16 16),(R Z4452 u112 112),Z7735,(R Z694 u16 16)⟩,⟨(R u93 Z1535 93),Z5245,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2646,(R Z5614 u100 100),Z2646,Z2646⟩,⟨Z3591,Z6382,Z3591,Z3591⟩⟩,⟨⟨Z993,(R Z4599 u102 102),Z993,Z993⟩,⟨Z1871,Z5338,Z1871,Z1871⟩,⟨(R u113 Z2921 113),(R (R Z5720 u102 102) u112 112),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3845,Z6582,Z3845,Z3845⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4213 u100 100),(R Z6851 u68 68),(R u1 Z36 1)⟩,⟨(R Z1222 u8 8),Z5091,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u45 Z2312 45),Z5452,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3089,(R Z5968 u68 68),Z3089,Z3089⟩⟩,⟨⟨Z502,(R Z4352 u112 112),(R Z7506 u88 88),Z502⟩,⟨(R u28 (R u12 Z1432 12) 28),(R Z5186 u112 112),(R u28 (R u12 Z1432 12) 28),(R u28 (R u12 Z1432 12) 28)⟩,⟨(R u113 Z2516 113),Z5541,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3352,Z6178,Z3352,Z3352⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4477 u102 102),(R Z7781 u64 64),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1583 93),Z5265,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2682 49),(R Z5645 u112 112),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3644,Z6428,Z3644,Z3644⟩⟩,⟨⟨(R u28 Z1009 28),(R Z4676 u112 112),(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨(R u109 (R u106 Z2110 106) 109),(R Z5359 u120 120),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R u106 Z2978 106),(R Z5749 u120 120),(R u106 Z2978 106),(R u106 Z2978 106)⟩,⟨Z3878,Z6640,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4246,(R (R Z7021 u64 64) u70 70),(R u1 Z90 1)⟩,⟨(R u28 Z1322 28),Z5112,(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨Z2329,(R Z5472 u100 100),Z2329,Z2329⟩,⟨Z3176,(R Z6012 u68 68),Z3176,Z3176⟩⟩,⟨⟨Z551,(R Z4381 u100 100),(R Z7573 u88 88),Z551⟩,⟨(R u93 Z1487 93),Z5206,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2550 113),Z5575,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3456,(R Z6232 u64 64),Z3456,Z3456⟩⟩,⟨⟨Z926,Z4511,Z926,Z926⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5299 u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2778,(R (R Z5667 u100 100) u112 112),Z2778,Z2778⟩,⟨Z3733,(R Z6474 u88 88),Z3733,Z3733⟩⟩,⟨⟨Z1091,(R Z4706 u112 112),Z1091,Z1091⟩,⟨(R u106 Z2183 106),(R Z5379 u100 100),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨Z3005,(R (R Z5783 u100 100) u120 120),Z3005,Z3005⟩,⟨Z4134,(R Z6672 u64 64),Z4134,Z4134⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4276 u100 100),(R Z7187 u64 64),(R u1 Z195 1)⟩,⟨(R u28 Z1370 28),(R Z5134 u120 120),(R u28 Z1370 28),(R u28 Z1370 28)⟩,⟨(R u45 Z2398 45),(R Z5503 u120 120),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R Z3235 u64 64),(R Z6062 u70 70),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u28 (R u12 Z575 12) 28),Z4416,(R (R Z7659 u64 64) u88 88),(R u28 (R u12 Z575 12) 28)⟩,⟨(R u29 Z1503 29),(R Z5225 u100 100),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2588 49),(R Z5594 u120 120),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3503,Z6280,Z3503,Z3503⟩⟩,⟨⟨Z970,Z4548,Z970,Z970⟩,⟨(R u103 Z1808 103),Z5315,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2831,(R Z5699 u112 112),Z2831,Z2831⟩,⟨Z3774,Z6548,Z3774,Z3774⟩⟩,⟨⟨(R (R Z1142 u70 70) u88 88),Z4730,(R (R Z1142 u70 70) u88 88),(R (R Z1142 u70 70) u88 88)⟩,⟨Z2219,(R Z5411 u112 112),Z2219,Z2219⟩,⟨Z3031,(R Z5814 u102 102),Z3031,Z3031⟩,⟨Z4166,(R (R Z6746 u68 68) u71 71),Z4166,Z4166⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4195,(R Z6812 u68 68),(R u65 Z21 65)⟩,⟨(R (R Z1199 u71 71) u88 88),Z5077,(R (R Z1199 u71 71) u88 88),(R (R Z1199 u71 71) u88 88)⟩,⟨Z2259,Z5437,Z2259,Z2259⟩,⟨(R u28 Z3061 28),(R Z5870 u120 120),(R u28 Z3061 28),(R u28 Z3061 28)⟩⟩,⟨⟨(R u1 Z421 1),Z4319,(R Z7361 u64 64),(R u1 Z421 1)⟩,⟨(R u28 (R u12 Z1419 12) 28),(R (R Z5161 u102 102) u120 120),(R u28 (R u12 Z1419 12) 28),(R u28 (R u12 Z1419 12) 28)⟩,⟨(R u49 Z2504 49),(R Z5527 u112 112),(R u49 Z2504 49),(R u49 Z2504 49)⟩,⟨Z3319,(R Z6132 u71 71),Z3319,Z3319⟩⟩,⟨⟨Z724,Z4458,(R Z7740 u64 64),Z724⟩,⟨(R u29 Z1555 29),(R Z5249 u102 102),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2651,(R (R Z5620 u102 102) u112 112),Z2651,Z2651⟩,⟨Z3614,Z6394,Z3614,Z3614⟩⟩,⟨⟨(R u28 Z997 28),(R (R Z4604 u102 102) u112 112),(R u28 Z997 28),(R u28 Z997 28)⟩,⟨Z1934,(R Z5342 u100 100),Z1934,Z1934⟩,⟨Z2946,(R Z5724 u102 102),Z2946,Z2946⟩,⟨Z3855,Z6590,Z3855,Z3855⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4220 u102 102),(R Z6865 u68 68),(R u1 Z40 1)⟩,⟨(R u29 Z1255 29),(R Z5097 u112 112),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2316 109),Z5458,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3100 u92 92),(R Z5980 u68 68),(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨(R Z506 u76 76),Z4362,Z7522,(R Z506 u76 76)⟩,⟨(R u29 Z1470 29),Z5190,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u113 Z2521 113),(R (R Z5547 u100 100) u120 120),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3372,Z6196,Z3372,Z3372⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4495 u112 112),(R Z7790 u64 64),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1593 93),(R (R Z5272 u100 100) u112 112),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2719 113),(R Z5649 u120 120),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3654,Z6436,Z3654,Z3654⟩⟩,⟨⟨(R (R Z1038 u68 68) u88 88),Z4684,(R (R Z1038 u68 68) u88 88),(R (R Z1038 u68 68) u88 88)⟩,⟨(R u106 Z2164 106),(R Z5363 u100 100),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u106 Z2984 106),(R (R (R Z5756 u100 100) u102 102) u112 112),(R u106 Z2984 106),(R u106 Z2984 106)⟩,⟨Z3882,(R Z6650 u64 64),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4251,(R (R Z7106 u64 64) u71 71),(R u1 Z100 1)⟩,⟨Z1350,Z5116,Z1350,Z1350⟩,⟨(R u45 Z2337 45),(R Z5478 u102 102),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3182 u64 64),(R Z6020 u68 68),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z557,(R Z4388 u102 102),Z7588,Z557⟩,⟨(R u93 Z1491 93),Z5210,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2554 113),(R Z5579 u112 112),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3463,Z6244,Z3463,Z3463⟩⟩,⟨⟨Z932,(R Z4519 u102 102),Z932,Z932⟩,⟨Z1712,(R (R Z5303 u112 112) u120 120),Z1712,Z1712⟩,⟨(R (R Z2784 u102 102) u120 120),(R Z5674 u102 102),(R (R Z2784 u102 102) u120 120),(R (R Z2784 u102 102) u120 120)⟩,⟨Z3756,(R Z6482 u88 88),Z3756,Z3756⟩⟩,⟨⟨Z1105,(R Z4711 u120 120),Z1105,Z1105⟩,⟨(R u106 Z2187 106),(R (R Z5385 u102 102) u112 112),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z3012,(R (R Z5802 u102 102) u112 112),Z3012,Z3012⟩,⟨Z4140,Z6680,Z4140,Z4140⟩⟩⟩,⟨⟨⟨Z264,(R Z4293 u112 112),Z7250,Z264⟩,⟨Z1386,(R Z5138 u100 100),Z1386,Z1386⟩,⟨(R u109 (R u103 Z2422 103) 109),Z5507,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3246,(R Z6076 u70 70),Z3246,Z3246⟩⟩,⟨⟨(R u28 (R u12 Z585 12) 28),Z4422,(R (R Z7672 u64 64) u88 88),(R u28 (R u12 Z585 12) 28)⟩,⟨(R u29 Z1507 29),(R Z5231 u120 120),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2602 113),(R Z5598 u100 100),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3527,Z6350,Z3527,Z3527⟩⟩,⟨⟨Z980,(R Z4567 u100 100),Z980,Z980⟩,⟨Z1821,(R Z5322 u112 112),Z1821,Z1821⟩,⟨Z2841,(R Z5703 u120 120),Z2841,Z2841⟩,⟨Z3799,Z6556,Z3799,Z3799⟩⟩,⟨⟨(R Z1146 u70 70),Z5058,(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z2223,Z5416,Z2223,Z2223⟩,⟨Z3035,(R Z5854 u112 112),Z3035,Z3035⟩,⟨(R Z4171 u112 112),(R Z6759 u68 68),(R Z4171 u112 112),(R Z4171 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4202,(R (R (R Z6828 u64 64) u68 68) u88 88),(R u65 Z26 65)⟩,⟨Z1205,(R Z5083 u112 112),Z1205,Z1205⟩,⟨(R u106 Z2271 106),Z5441,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u28 Z3072 28),Z5926,(R u28 Z3072 28),(R u28 Z3072 28)⟩⟩,⟨⟨Z455,Z4328,Z7390,Z455⟩,⟨(R u28 Z1424 28),(R Z5178 u112 112),(R u28 Z1424 28),(R u28 Z1424 28)⟩,⟨(R u113 Z2508 113),Z5531,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3328,(R Z6148 u71 71),Z3328,Z3328⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z4464,(R Z7753 u64 64),(R u80 (R u72 Z805 72) 80)⟩,⟨(R u29 Z1565 29),Z5255,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2663,(R Z5624 u102 102),Z2663,Z2663⟩,⟨Z3619,(R Z6402 u88 88),Z3619,Z3619⟩⟩,⟨⟨Z1001,(R Z4609 u102 102),Z1001,Z1001⟩,⟨(R u104 (R u103 Z2004 103) 104),(R Z5348 u120 120),(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,⟨Z2964,Z5741,Z2964,Z2964⟩,⟨Z3860,(R Z6598 u64 64),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4235 u112 112),(R (R Z6873 u64 64) u68 68),(R u1 Z44 1)⟩,⟨(R u93 Z1287 93),Z5101,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2320 109),Z5462,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3105,(R Z5992 u68 68),Z3105,Z3105⟩⟩,⟨⟨(R u12 Z517 12),Z4368,Z7547,(R u12 Z517 12)⟩,⟨(R u29 Z1474 29),Z5194,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u49 Z2525 49),(R (R Z5554 u102 102) u112 112),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3384,Z6208,Z3384,Z3384⟩⟩,⟨⟨Z904,(R Z4500 u120 120),(R Z7831 u64 64),Z904⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z5276 u100 100),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨Z2742,(R Z5653 u100 100),Z2742,Z2742⟩,⟨Z3677,(R Z6454 u88 88),Z3677,Z3677⟩⟩,⟨⟨Z1042,Z4692,Z1042,Z1042⟩,⟨(R u106 Z2173 106),(R Z5369 u120 120),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u106 Z2988 106),(R (R Z5760 u100 100) u102 102),(R u106 Z2988 106),(R u106 Z2988 106)⟩,⟨Z3886,Z6656,Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4257,(R Z7154 u71 71),(R u1 Z104 1)⟩,⟨(R Z1356 u92 92),(R Z5123 u120 120),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u109 (R u106 Z2362 106) 109),(R Z5495 u120 120),(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,⟨Z3206,(R (R Z6028 u64 64) u68 68),Z3206,Z3206⟩⟩,⟨⟨(R Z561 u76 76),(R Z4403 u112 112),Z7614,(R Z561 u76 76)⟩,⟨(R u93 Z1495 93),(R Z5217 u112 112),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2558 113),Z5584,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3489,Z6258,Z3489,Z3489⟩⟩,⟨⟨Z941,Z4532,Z941,Z941⟩,⟨(R u106 Z1758 106),(R Z5307 u120 120),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2796,(R Z5678 u102 102),Z2796,Z2796⟩,⟨Z3761,(R (R Z6490 u64 64) u88 88),Z3761,Z3761⟩⟩,⟨⟨Z1114,(R Z4718 u120 120),Z1114,Z1114⟩,⟨Z2198,(R Z5403 u112 112),Z2198,Z2198⟩,⟨Z3020,(R Z5806 u102 102),Z3020,Z3020⟩,⟨Z4146,Z6690,Z4146,Z4146⟩⟩⟩,⟨⟨⟨(R Z268 u8 8),(R Z4298 u120 120),Z7284,(R Z268 u8 8)⟩,⟨Z1406,(R Z5144 u120 120),Z1406,Z1406⟩,⟨(R (R Z2457 u16 16) u40 40),(R Z5511 u100 100),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨Z3261,(R Z6086 u70 70),Z3261,Z3261⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4435 u102 102),(R (R Z7681 u64 64) u88 88),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1527 93),Z5235,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2612 113),(R Z5604 u120 120),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3538,Z6362,Z3538,Z3538⟩⟩,⟨⟨Z984,(R (R Z4573 u100 100) u120 120),Z984,Z984⟩,⟨Z1828,Z5327,Z1828,Z1828⟩,⟨(R (R Z2861 u40 40) u64 64),Z5707,(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩,⟨Z3823,Z6564,Z3823,Z3823⟩⟩,⟨⟨Z1154,Z5062,Z1154,Z1154⟩,⟨Z2236,Z5420,Z2236,Z2236⟩,⟨Z3042,(R Z5858 u120 120),Z3042,Z3042⟩,⟨(R Z4176 u120 120),(R (R Z6767 u68 68) u88 88),(R Z4176 u120 120),(R Z4176 u120 120)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4183,(R Z6793 u68 68),(R u1 Z7 1)⟩,⟨Z1170,Z5070,Z1170,Z1170⟩,⟨Z2241,Z5428,Z2241,Z2241⟩,⟨Z3047,(R (R Z5863 u112 112) u120 120),Z3047,Z3047⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z4310,Z7323,(R (R Z322 u8 8) u39 39)⟩,⟨(R Z1411 u92 92),(R (R Z5152 u100 100) u112 112),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u49 Z2490 49),Z5518,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3303,(R Z6102 u71 71),Z3303,Z3303⟩⟩,⟨⟨Z671,(R Z4449 u112 112),(R (R Z7686 u64 64) u88 88),Z671⟩,⟨(R u93 Z1532 93),(R Z5242 u112 112),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2617 113),(R Z5611 u100 100),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3575,Z6376,Z3575,Z3575⟩⟩,⟨⟨Z990,(R Z4584 u100 100),Z990,Z990⟩,⟨(R Z1839 u40 40),(R Z5335 u112 112),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨Z2893,(R Z5715 u100 100),Z2893,Z2893⟩,⟨Z3830,Z6576,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4208,(R (R Z6847 u64 64) u68 68),(R u65 Z32 65)⟩,⟨Z1214,Z5088,Z1214,Z1214⟩,⟨(R u45 Z2303 45),(R Z5449 u112 112),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3083,(R Z5962 u68 68),Z3083,Z3083⟩⟩,⟨⟨Z491,(R Z4349 u112 112),(R Z7502 u88 88),Z491⟩,⟨(R u28 (R u12 Z1429 12) 28),(R (R Z5183 u112 112) u120 120),(R u28 (R u12 Z1429 12) 28),(R u28 (R u12 Z1429 12) 28)⟩,⟨(R u113 Z2513 113),(R Z5538 u120 120),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3339,(R Z6164 u71 71),Z3339,Z3339⟩⟩,⟨⟨Z830,Z4471,Z7776,Z830⟩,⟨(R u93 Z1580 93),Z5262,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R Z2678 u100 100),Z5642,(R Z2678 u100 100),(R Z2678 u100 100)⟩,⟨Z3639,Z6416,Z3639,Z3639⟩⟩,⟨⟨(R u28 Z1006 28),(R Z4619 u102 102),(R u28 Z1006 28),(R u28 Z1006 28)⟩,⟨(R u103 Z2015 103),(R Z5353 u100 100),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2973,(R Z5746 u112 112),Z2973,Z2973⟩,⟨Z3874,Z6634,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u70 70),Z4242,(R Z6952 u70 70),(R (R Z87 u68 68) u70 70)⟩,⟨(R u28 Z1311 28),Z5109,(R u28 Z1311 28),(R u28 Z1311 28)⟩,⟨(R u109 Z2325 109),(R (R Z5469 u100 100) u120 120),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6006 u68 68),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z525,Z4376,Z7564,Z525⟩,⟨(R u93 Z1484 93),(R Z5203 u112 112),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2531 49),(R Z5572 u112 112),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3451,Z6222,Z3451,Z3451⟩⟩,⟨⟨Z922,Z4507,Z7846,Z922⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5283 u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2754,Z5660,Z2754,Z2754⟩,⟨Z3719,(R Z6468 u88 88),Z3719,Z3719⟩⟩,⟨⟨(R u93 Z1077 93),(R Z4700 u112 112),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u106 Z2178 106),(R Z5376 u100 100),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z2994,(R (R Z5780 u100 100) u112 112),Z2994,Z2994⟩,⟨Z4126,Z6666,Z4126,Z4126⟩⟩⟩,⟨⟨⟨(R u12 Z150 12),Z4270,(R (R Z7169 u64 64) u71 71),(R u12 Z150 12)⟩,⟨(R u28 Z1363 28),(R Z5129 u102 102),(R u28 Z1363 28),(R u28 Z1363 28)⟩,⟨(R u45 Z2386 45),(R Z5500 u112 112),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R Z3232 u64 64),(R Z6050 u70 70),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u12 Z569 12),Z4411,(R Z7629 u64 64),(R u12 Z569 12)⟩,⟨Z1500,Z5222,Z1500,Z1500⟩,⟨(R u49 Z2579 49),(R Z5589 u102 102),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3498,Z6274,Z3498,Z3498⟩⟩,⟨⟨Z967,Z4543,Z967,Z967⟩,⟨(R Z1788 u39 39),Z5312,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2828,Z5696,Z2828,Z2828⟩,⟨Z3767,Z6542,Z3767,Z3767⟩⟩,⟨⟨Z1121,Z4724,Z1121,Z1121⟩,⟨Z2212,(R (R Z5408 u112 112) u120 120),Z2212,Z2212⟩,⟨Z3028,(R (R Z5811 u102 102) u120 120),Z3028,Z3028⟩,⟨(R Z4154 u102 102),(R Z6712 u64 64),(R Z4154 u102 102),(R Z4154 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4188,(R (R Z6805 u64 64) u68 68),(R u1 Z18 1)⟩,⟨(R Z1196 u88 88),Z5074,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u12 Z2249 12),Z5432,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3054,(R Z5867 u112 112),Z3054,Z3054⟩⟩,⟨⟨Z406,Z4316,(R Z7340 u88 88),Z406⟩,⟨(R u28 (R u12 Z1416 12) 28),(R Z5156 u100 100),(R u28 (R u12 Z1416 12) 28),(R u28 (R u12 Z1416 12) 28)⟩,⟨(R u49 Z2498 49),(R Z5522 u100 100),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨(R (R Z3316 u112 112) u120 120),(R Z6118 u71 71),(R (R Z3316 u112 112) u120 120),(R (R Z3316 u112 112) u120 120)⟩⟩,⟨⟨(R Z695 u16 16),(R Z4453 u120 120),Z7736,(R Z695 u16 16)⟩,⟨(R u93 Z1536 93),Z5246,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨Z2647,(R Z5615 u100 100),Z2647,Z2647⟩,⟨Z3595,Z6386,Z3595,Z3595⟩⟩,⟨⟨(R u28 Z994 28),(R Z4600 u102 102),(R u28 Z994 28),(R u28 Z994 28)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5339,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2933 113),(R (R Z5721 u102 102) u120 120),(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z3847,Z6584,Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4215 u100 100),(R (R Z6855 u64 64) u68 68),(R u1 Z37 1)⟩,⟨(R Z1224 u8 8),(R Z5092 u100 100),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u109 Z2313 109),Z5453,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3090,(R Z5974 u68 68),Z3090,Z3090⟩⟩,⟨⟨(R u106 Z503 106),(R Z4354 u120 120),(R Z7507 u88 88),(R u106 Z503 106)⟩,⟨(R u28 (R u12 Z1433 12) 28),(R Z5187 u120 120),(R u28 (R u12 Z1433 12) 28),(R u28 (R u12 Z1433 12) 28)⟩,⟨(R u113 Z2517 113),(R (R Z5542 u100 100) u102 102),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3353,Z6180,Z3353,Z3353⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4479 u102 102),Z7782,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1590 93),Z5266,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2708 113),(R Z5646 u112 112),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3645,Z6430,Z3645,Z3645⟩⟩,⟨⟨Z1019,(R Z4679 u120 120),Z1019,Z1019⟩,⟨(R u109 (R u106 Z2115 106) 109),Z5360,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨Z2979,Z5750,Z2979,Z2979⟩,⟨Z3879,Z6644,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4247,(R Z7022 u70 70),(R u1 Z91 1)⟩,⟨(R u28 Z1323 28),Z5113,(R u28 Z1323 28),(R u28 Z1323 28)⟩,⟨(R u45 Z2331 45),(R Z5475 u102 102),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3179 u64 64),(R Z6014 u68 68),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z554,(R Z4382 u100 100),(R Z7575 u88 88),Z554⟩,⟨(R u93 Z1488 93),Z5207,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2551 113),Z5576,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3458,Z6238,Z3458,Z3458⟩⟩,⟨⟨Z927,Z4512,Z927,Z927⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5300,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2781 u102 102) u120 120),(R (R Z5668 u100 100) u120 120),(R (R Z2781 u102 102) u120 120),(R (R Z2781 u102 102) u120 120)⟩,⟨Z3735,(R Z6476 u88 88),Z3735,Z3735⟩⟩,⟨⟨Z1095,(R Z4707 u112 112),Z1095,Z1095⟩,⟨(R u106 Z2184 106),(R Z5380 u100 100),(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨Z3006,(R (R Z5785 u100 100) u120 120),Z3006,Z3006⟩,⟨Z4135,Z6673,Z4135,Z4135⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4278 u102 102),(R Z7203 u88 88),(R u65 Z239 65)⟩,⟨Z1375,Z5135,Z1375,Z1375⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z5504 u120 120),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3237,(R Z6066 u70 70),Z3237,Z3237⟩⟩,⟨⟨(R u28 (R u12 Z579 12) 28),Z4418,(R Z7667 u88 88),(R u28 (R u12 Z579 12) 28)⟩,⟨(R u29 Z1504 29),(R Z5226 u102 102),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2589 49),Z5595,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3505,Z6284,Z3505,Z3505⟩⟩,⟨⟨Z971,Z4551,Z971,Z971⟩,⟨(R u103 Z1809 103),(R Z5317 u100 100),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u103 Z2832 103),(R Z5700 u112 112),(R u103 Z2832 103),(R u103 Z2832 103)⟩,⟨Z3793,Z6550,Z3793,Z3793⟩⟩,⟨⟨(R Z1143 u88 88),Z4731,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2220,(R Z5412 u120 120),Z2220,Z2220⟩,⟨Z3032,(R Z5815 u102 102),Z3032,Z3032⟩,⟨Z4167,(R Z6748 u68 68),Z4167,Z4167⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4196,(R (R Z6817 u64 64) u68 68),(R u65 Z22 65)⟩,⟨(R Z1200 u71 71),(R Z5078 u100 100),(R Z1200 u71 71),(R Z1200 u71 71)⟩,⟨(R u12 Z2260 12),(R Z5438 u112 112),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u28 Z3062 28),(R Z5871 u120 120),(R u28 Z3062 28),(R u28 Z3062 28)⟩⟩,⟨⟨(R u65 Z434 65),Z4320,Z7378,(R u65 Z434 65)⟩,⟨(R u28 (R u12 Z1421 12) 28),(R Z5162 u102 102),(R u28 (R u12 Z1421 12) 28),(R u28 (R u12 Z1421 12) 28)⟩,⟨(R u49 Z2505 49),(R Z5528 u120 120),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3320,(R Z6134 u71 71),Z3320,Z3320⟩⟩,⟨⟨(R Z747 u16 16),Z4459,Z7748,(R Z747 u16 16)⟩,⟨(R u29 Z1556 29),Z5252,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2652,(R (R Z5621 u102 102) u120 120),Z2652,Z2652⟩,⟨Z3615,Z6396,Z3615,Z3615⟩⟩,⟨⟨(R u28 Z998 28),(R (R Z4605 u102 102) u120 120),(R u28 Z998 28),(R u28 Z998 28)⟩,⟨Z1943,(R Z5343 u102 102),Z1943,Z1943⟩,⟨Z2947,(R Z5738 u112 112),Z2947,Z2947⟩,⟨Z3856,Z6592,Z3856,Z3856⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4231,(R Z6866 u68 68),(R u1 Z41 1)⟩,⟨Z1278,(R Z5098 u120 120),Z1278,Z1278⟩,⟨(R u109 Z2317 109),(R Z5459 u112 112),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3101 u92 92),(R (R Z5982 u68 68) u88 88),(R Z3101 u92 92),(R Z3101 u92 92)⟩⟩,⟨⟨Z512,Z4364,Z7524,Z512⟩,⟨(R u29 Z1471 29),Z5191,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2522,(R Z5548 u100 100),Z2522,Z2522⟩,⟨Z3373,Z6198,Z3373,Z3373⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4496 u112 112),Z7818,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1594 93),(R (R Z5273 u100 100) u120 120),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2720 113),Z5650,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3656,Z6440,Z3656,Z3656⟩⟩,⟨⟨(R (R Z1039 u68 68) u92 92),Z4687,(R (R Z1039 u68 68) u92 92),(R (R Z1039 u68 68) u92 92)⟩,⟨(R u106 Z2165 106),(R Z5364 u102 102),(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨Z2985,(R (R (R Z5757 u100 100) u102 102) u120 120),Z2985,Z2985⟩,⟨Z3883,(R Z6651 u64 64),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4252,(R (R Z7111 u71 71) u88 88),(R u1 Z101 1)⟩,⟨Z1353,(R Z5118 u102 102),Z1353,Z1353⟩,⟨(R u45 Z2338 45),(R Z5479 u102 102),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3195,(R Z6022 u68 68),Z3195,Z3195⟩⟩,⟨⟨Z558,Z4399,Z7590,Z558⟩,⟨(R u93 Z1492 93),Z5211,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2555 113),(R Z5580 u112 112),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3465,(R Z6246 u88 88),Z3465,Z3465⟩⟩,⟨⟨Z933,(R Z4520 u102 102),Z933,Z933⟩,⟨Z1735,(R Z5304 u112 112),Z1735,Z1735⟩,⟨(R Z2785 u102 102),(R (R Z5675 u102 102) u112 112),(R Z2785 u102 102),(R Z2785 u102 102)⟩,⟨Z3758,(R Z6484 u88 88),Z3758,Z3758⟩⟩,⟨⟨Z1107,(R Z4714 u120 120),Z1107,Z1107⟩,⟨(R u106 Z2188 106),(R (R Z5386 u102 102) u120 120),(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨Z3016,(R (R Z5803 u102 102) u120 120),Z3016,Z3016⟩,⟨Z4142,Z6682,Z4142,Z4142⟩⟩⟩,⟨⟨⟨Z265,(R Z4294 u112 112),(R Z7256 u64 64),Z265⟩,⟨Z1400,(R Z5139 u102 102),Z1400,Z1400⟩,⟨(R u109 (R u103 Z2423 103) 109),Z5508,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3258,(R Z6078 u70 70),Z3258,Z3258⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4426,(R Z7673 u88 88),(R (R u12 Z587 12) u16 16)⟩,⟨(R u29 Z1508 29),Z5232,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2603 113),(R Z5599 u102 102),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3528,Z6352,Z3528,Z3528⟩⟩,⟨⟨Z981,(R Z4568 u100 100),Z981,Z981⟩,⟨Z1822,(R Z5323 u120 120),Z1822,Z1822⟩,⟨Z2844,(R Z5704 u120 120),Z2844,Z2844⟩,⟨Z3800,Z6558,Z3800,Z3800⟩⟩,⟨⟨(R (R Z1147 u70 70) u88 88),Z5059,(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨Z2224,Z5417,Z2224,Z2224⟩,⟨Z3037,(R Z5855 u112 112),Z3037,Z3037⟩,⟨(R Z4172 u112 112),(R (R Z6763 u64 64) u68 68),(R Z4172 u112 112),(R Z4172 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4203,(R Z6839 u68 68),(R u65 Z27 65)⟩,⟨Z1206,(R Z5084 u120 120),Z1206,Z1206⟩,⟨(R (R (R Z2293 u76 76) u100 100) u112 112),Z5442,(R (R (R Z2293 u76 76) u100 100) u112 112),(R (R (R Z2293 u76 76) u100 100) u112 112)⟩,⟨(R Z3073 u64 64),(R (R Z5954 u68 68) u70 70),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z459,(R Z4332 u100 100),(R Z7391 u64 64),Z459⟩,⟨(R u28 (R u12 Z1425 12) 28),(R Z5179 u120 120),(R u28 (R u12 Z1425 12) 28),(R u28 (R u12 Z1425 12) 28)⟩,⟨(R u113 Z2509 113),(R Z5532 u100 100),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3331,(R Z6150 u71 71),Z3331,Z3331⟩⟩,⟨⟨(R u80 Z806 80),Z4466,Z7754,(R u80 Z806 80)⟩,⟨(R u29 Z1566 29),Z5256,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2669,(R Z5638 u112 112),Z2669,Z2669⟩,⟨Z3620,(R Z6404 u88 88),Z3620,Z3620⟩⟩,⟨⟨Z1002,(R Z4610 u102 102),Z1002,Z1002⟩,⟨(R u104 (R u103 Z2006 103) 104),Z5349,(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩,⟨Z2968,Z5742,Z2968,Z2968⟩,⟨Z3861,(R Z6599 u64 64),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4236 u112 112),(R Z6876 u68 68),(R u1 Z45 1)⟩,⟨(R u93 Z1293 93),Z5102,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2321 109),Z5463,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z5994 u68 68),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u12 Z518 12),Z4369,(R Z7551 u64 64),(R u12 Z518 12)⟩,⟨(R u29 Z1475 29),Z5195,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u49 Z2526 49),(R (R Z5555 u102 102) u120 120),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3385,Z6210,Z3385,Z3385⟩⟩,⟨⟨Z906,Z4502,Z7833,Z906⟩,⟨(R u80 Z1642 80),(R Z5279 u102 102),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2748,(R Z5654 u102 102),Z2748,Z2748⟩,⟨Z3701,(R Z6456 u88 88),Z3701,Z3701⟩⟩,⟨⟨(R u29 Z1044 29),(R (R Z4694 u112 112) u120 120),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u106 Z2174 106),Z5370,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u106 Z2989 106),(R (R Z5774 u100 100) u112 112),(R u106 Z2989 106),(R u106 Z2989 106)⟩,⟨Z3927,Z6658,Z3927,Z3927⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4258,(R Z7156 u71 71),(R u65 Z128 65)⟩,⟨(R Z1357 u92 92),Z5124,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u109 Z2365 109),Z5496,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3207,(R (R Z6030 u70 70) u71 71),Z3207,Z3207⟩⟩,⟨⟨(R Z562 u76 76),(R Z4404 u112 112),(R Z7617 u64 64),(R Z562 u76 76)⟩,⟨(R u93 Z1496 93),(R Z5218 u120 120),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2575,Z5585,Z2575,Z2575⟩,⟨Z3491,Z6266,Z3491,Z3491⟩⟩,⟨⟨Z957,(R Z4535 u112 112),Z957,Z957⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5308 u120 120),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2802,(R Z5679 u102 102),Z2802,Z2802⟩,⟨Z3762,(R (R Z6492 u64 64) u88 88),Z3762,Z3762⟩⟩,⟨⟨Z1117,(R Z4719 u120 120),Z1117,Z1117⟩,⟨Z2203,(R Z5404 u120 120),Z2203,Z2203⟩,⟨Z3021,(R (R (R Z5807 u102 102) u112 112) u120 120),Z3021,Z3021⟩,⟨Z4147,Z6696,Z4147,Z4147⟩⟩⟩,⟨⟨⟨(R Z270 u8 8),Z4302,Z7285,(R Z270 u8 8)⟩,⟨(R Z1407 u92 92),Z5145,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z5512 u102 102),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3263,(R Z6090 u70 70),Z3263,Z3263⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4436 u102 102),(R Z7682 u88 88),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1528 93),Z5236,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2613 113),Z5605,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3540,Z6364,Z3540,Z3540⟩⟩,⟨⟨Z985,(R (R Z4576 u100 100) u120 120),Z985,Z985⟩,⟨Z1832,Z5328,Z1832,Z1832⟩,⟨(R Z2862 u64 64),(R Z5711 u100 100),(R Z2862 u64 64),(R Z2862 u64 64)⟩,⟨Z3825,(R Z6566 u64 64),Z3825,Z3825⟩⟩,⟨⟨Z1155,(R Z5064 u102 102),Z1155,Z1155⟩,⟨Z2237,(R Z5422 u102 102),Z2237,Z2237⟩,⟨Z3043,(R Z5859 u120 120),Z3043,Z3043⟩,⟨Z4178,(R Z6770 u68 68),Z4178,Z4178⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4184,(R (R Z6794 u68 68) u88 88),(R u1 Z8 1)⟩,⟨Z1172,Z5071,Z1172,Z1172⟩,⟨Z2242,Z5429,Z2242,Z2242⟩,⟨Z3049,(R (R Z5864 u112 112) u120 120),Z3049,Z3049⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z4313,(R Z7331 u64 64),(R (R Z323 u8 8) u39 39)⟩,⟨Z1412,(R (R Z5153 u100 100) u120 120),Z1412,Z1412⟩,⟨(R u49 Z2492 49),Z5519,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R (R Z3311 u112 112) u120 120),(R Z6106 u71 71),(R (R Z3311 u112 112) u120 120),(R (R Z3311 u112 112) u120 120)⟩⟩,⟨⟨(R Z692 u16 16),(R Z4450 u112 112),(R (R Z7687 u64 64) u88 88),(R Z692 u16 16)⟩,⟨(R u93 Z1533 93),(R Z5243 u120 120),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2628,(R (R Z5612 u100 100) u112 112),Z2628,Z2628⟩,⟨Z3585,Z6378,Z3585,Z3585⟩⟩,⟨⟨(R u28 Z991 28),(R Z4587 u100 100),(R u28 Z991 28),(R u28 Z991 28)⟩,⟨(R Z1843 u40 40),(R Z5336 u120 120),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u49 Z2895 49),(R Z5716 u100 100),(R u49 Z2895 49),(R u49 Z2895 49)⟩,⟨Z3842,Z6578,Z3842,Z3842⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4211,(R Z6849 u68 68),(R u65 Z34 65)⟩,⟨Z1216,Z5089,Z1216,Z1216⟩,⟨(R u45 Z2304 45),(R Z5450 u120 120),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3084,(R Z5964 u68 68),Z3084,Z3084⟩⟩,⟨⟨(R u106 Z492 106),(R Z4350 u112 112),(R Z7503 u88 88),(R u106 Z492 106)⟩,⟨(R u28 (R u12 Z1430 12) 28),(R Z5184 u112 112),(R u28 (R u12 Z1430 12) 28),(R u28 (R u12 Z1430 12) 28)⟩,⟨(R u113 Z2514 113),Z5539,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3341,(R (R Z6168 u64 64) u71 71),Z3341,Z3341⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4472,Z7779,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1581 93),(R Z5263 u112 112),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2679 u100 100) u120 120),(R (R Z5643 u112 112) u120 120),(R (R Z2679 u100 100) u120 120),(R (R Z2679 u100 100) u120 120)⟩,⟨Z3641,Z6424,Z3641,Z3641⟩⟩,⟨⟨(R u28 Z1007 28),(R Z4620 u102 102),(R u28 Z1007 28),(R u28 Z1007 28)⟩,⟨(R u103 (R Z2029 u71 71) 103),(R Z5354 u102 102),(R u103 (R Z2029 u71 71) 103),(R u103 (R Z2029 u71 71) 103)⟩,⟨(R u106 Z2975 106),(R Z5747 u120 120),(R u106 Z2975 106),(R u106 Z2975 106)⟩,⟨Z3875,Z6636,Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z88,Z4243,(R (R Z6975 u70 70) u88 88),Z88⟩,⟨Z1316,(R Z5110 u112 112),Z1316,Z1316⟩,⟨(R u109 Z2326 109),(R Z5470 u100 100),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6008 u68 68),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z531,Z4377,(R Z7571 u88 88),Z531⟩,⟨(R u93 Z1485 93),(R Z5204 u120 120),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2532 49),(R Z5573 u120 120),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3452,Z6224,Z3452,Z3452⟩⟩,⟨⟨Z923,Z4508,(R Z7847 u64 64),Z923⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5284 u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2757,Z5661,Z2757,Z2757⟩,⟨Z3722,(R Z6470 u88 88),Z3722,Z3722⟩⟩,⟨⟨(R u93 Z1082 93),(R Z4703 u112 112),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u106 Z2179 106),(R (R Z5377 u100 100) u112 112),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z2999,(R (R Z5781 u100 100) u112 112),Z2999,Z2999⟩,⟨Z4131,Z6668,Z4131,Z4131⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z4273 u100 100),Z7181,(R u12 Z161 12)⟩,⟨(R u28 Z1368 28),Z5132,(R u28 Z1368 28),(R u28 Z1368 28)⟩,⟨(R u45 Z2394 45),(R Z5501 u112 112),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R Z3233 u64 64),(R Z6052 u70 70),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u28 (R u12 Z573 12) 28),Z4414,Z7630,(R u28 (R u12 Z573 12) 28)⟩,⟨(R u29 Z1501 29),Z5223,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2586 49),Z5592,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3500,Z6276,Z3500,Z3500⟩⟩,⟨⟨Z968,Z4546,Z968,Z968⟩,⟨Z1789,Z5313,Z1789,Z1789⟩,⟨(R u103 Z2829 103),Z5697,(R u103 Z2829 103),(R u103 Z2829 103)⟩,⟨Z3771,Z6544,Z3771,Z3771⟩⟩,⟨⟨Z1128,Z4726,Z1128,Z1128⟩,⟨Z2214,(R Z5409 u112 112),Z2214,Z2214⟩,⟨Z3029,(R (R Z5812 u102 102) u120 120),Z3029,Z3029⟩,⟨(R Z4155 u102 102),(R (R Z6722 u68 68) u70 70),(R Z4155 u102 102),(R Z4155 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4190,(R (R Z6806 u68 68) u88 88),(R u65 Z19 65)⟩,⟨(R (R Z1197 u71 71) u88 88),Z5075,(R (R Z1197 u71 71) u88 88),(R (R Z1197 u71 71) u88 88)⟩,⟨(R u12 Z2251 12),(R Z5433 u100 100),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u28 Z3056 28),(R Z5868 u112 112),(R u28 Z3056 28),(R u28 Z3056 28)⟩⟩,⟨⟨(R u1 Z408 1),Z4317,(R (R Z7342 u64 64) u88 88),(R u1 Z408 1)⟩,⟨(R u28 Z1417 28),(R Z5159 u102 102),(R u28 Z1417 28),(R u28 Z1417 28)⟩,⟨(R u49 Z2500 49),(R Z5523 u102 102),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3317,(R (R Z6122 u71 71) u88 88),Z3317,Z3317⟩⟩,⟨⟨Z696,(R Z4454 u120 120),Z7738,Z696⟩,⟨Z1553,Z5247,Z1553,Z1553⟩,⟨Z2649,(R Z5616 u100 100),Z2649,Z2649⟩,⟨Z3596,Z6388,Z3596,Z3596⟩⟩,⟨⟨Z995,(R (R Z4602 u102 102) u112 112),Z995,Z995⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5340,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2934 113),(R Z5722 u102 102),(R u113 Z2934 113),(R u113 Z2934 113)⟩,⟨Z3850,Z6586,Z3850,Z3850⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4216 u100 100),(R Z6863 u68 68),(R u1 Z38 1)⟩,⟨(R Z1227 u8 8),(R Z5093 u102 102),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u109 Z2314 109),(R Z5454 u100 100),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3092,(R Z5976 u68 68),Z3092,Z3092⟩⟩,⟨⟨(R u106 Z504 106),(R Z4356 u120 120),(R Z7509 u88 88),(R u106 Z504 106)⟩,⟨(R u28 Z1435 28),(R Z5188 u120 120),(R u28 Z1435 28),(R u28 Z1435 28)⟩,⟨(R u113 Z2518 113),(R Z5545 u100 100),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3357,(R Z6186 u88 88),Z3357,Z3357⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4492,(R Z7786 u64 64),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1591 93),Z5267,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2713 113),(R Z5647 u120 120),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3649,Z6432,Z3649,Z3649⟩⟩,⟨⟨(R (R (R Z1036 u68 68) u88 88) u92 92),(R Z4680 u120 120),(R (R (R Z1036 u68 68) u88 88) u92 92),(R (R (R Z1036 u68 68) u88 88) u92 92)⟩,⟨(R u109 (R u106 Z2116 106) 109),Z5361,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R u106 Z2982 106),Z5751,(R u106 Z2982 106),(R u106 Z2982 106)⟩,⟨Z3880,Z6646,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4248,(R Z7029 u70 70),(R u1 Z92 1)⟩,⟨Z1327,Z5114,Z1327,Z1327⟩,⟨(R u45 Z2332 45),(R (R Z5476 u102 102) u112 112),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3180 u64 64),(R Z6016 u68 68),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z555,(R Z4383 u100 100),(R Z7576 u88 88),Z555⟩,⟨(R u93 Z1489 93),Z5208,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2552 113),(R (R Z5577 u112 112) u120 120),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3460,Z6240,Z3460,Z3460⟩⟩,⟨⟨Z929,(R Z4515 u100 100),Z929,Z929⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5301,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2782 u120 120),(R Z5669 u100 100),(R Z2782 u120 120),(R Z2782 u120 120)⟩,⟨Z3739,(R Z6478 u88 88),Z3739,Z3739⟩⟩,⟨⟨Z1101,(R Z4708 u112 112),Z1101,Z1101⟩,⟨(R u106 Z2185 106),(R Z5381 u100 100),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨Z3009,(R Z5786 u100 100),Z3009,Z3009⟩,⟨Z4136,Z6674,Z4136,Z4136⟩⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u71 71),Z4290,Z7210,(R (R Z244 u70 70) u71 71)⟩,⟨Z1376,Z5136,Z1376,Z1376⟩,⟨(R u109 Z2420 109),(R Z5505 u120 120),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3242,(R Z6068 u70 70),Z3242,Z3242⟩⟩,⟨⟨(R u12 Z580 12),Z4419,(R Z7668 u88 88),(R u12 Z580 12)⟩,⟨(R u29 Z1505 29),Z5229,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2590 49),Z5596,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3506,Z6288,Z3506,Z3506⟩⟩,⟨⟨Z972,Z4552,Z972,Z972⟩,⟨(R Z1815 u100 100),(R Z5318 u102 102),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u103 Z2833 103),(R Z5701 u112 112),(R u103 Z2833 103),(R u103 Z2833 103)⟩,⟨Z3794,Z6552,Z3794,Z3794⟩⟩,⟨⟨(R (R Z1144 u70 70) u88 88),Z4732,(R (R Z1144 u70 70) u88 88),(R (R Z1144 u70 70) u88 88)⟩,⟨Z2221,(R Z5413 u120 120),Z2221,Z2221⟩,⟨Z3033,(R Z5816 u102 102),Z3033,Z3033⟩,⟨Z4168,(R (R Z6752 u68 68) u88 88),Z4168,Z4168⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4198,(R (R Z6822 u68 68) u88 88),(R u65 Z23 65)⟩,⟨Z1202,(R Z5079 u102 102),Z1202,Z1202⟩,⟨(R u12 Z2261 12),(R Z5439 u120 120),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3066,Z5872,Z3066,Z3066⟩⟩,⟨⟨(R u65 Z440 65),Z4322,(R Z7382 u64 64),(R u65 Z440 65)⟩,⟨(R u28 Z1422 28),(R Z5163 u102 102),(R u28 Z1422 28),(R u28 Z1422 28)⟩,⟨(R u113 Z2506 113),Z5529,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3321,(R Z6142 u71 71),Z3321,Z3321⟩⟩,⟨⟨(R Z748 u16 16),Z4462,Z7751,(R Z748 u16 16)⟩,⟨(R u29 Z1557 29),(R Z5253 u112 112),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2653,(R Z5622 u102 102),Z2653,Z2653⟩,⟨Z3617,(R Z6398 u64 64),Z3617,Z3617⟩⟩,⟨⟨Z999,(R (R Z4606 u102 102) u120 120),Z999,Z999⟩,⟨(R Z1945 u40 40),Z5346,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2953,(R Z5739 u120 120),Z2953,Z2953⟩,⟨Z3857,Z6594,Z3857,Z3857⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4232,(R (R Z6868 u64 64) u68 68),(R u1 Z42 1)⟩,⟨(R u93 Z1281 93),Z5099,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2318 109),(R Z5460 u120 120),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3102 u92 92),(R (R Z5984 u68 68) u88 88),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R u12 Z513 12),Z4366,(R Z7530 u64 64),(R u12 Z513 12)⟩,⟨(R u29 Z1472 29),Z5192,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u49 Z2523 49),(R Z5550 u100 100),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3375,Z6200,Z3375,Z3375⟩⟩,⟨⟨Z883,(R Z4498 u120 120),Z7825,Z883⟩,⟨(R u93 Z1595 93),(R Z5274 u100 100),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2731,Z5651,Z2731,Z2731⟩,⟨Z3672,Z6444,Z3672,Z3672⟩⟩,⟨⟨(R (R (R Z1040 u68 68) u88 88) u92 92),Z4688,(R (R (R Z1040 u68 68) u88 88) u92 92),(R (R (R Z1040 u68 68) u88 88) u92 92)⟩,⟨(R u106 Z2166 106),Z5367,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u106 Z2986 106),(R (R Z5758 u100 100) u102 102),(R u106 Z2986 106),(R u106 Z2986 106)⟩,⟨Z3884,(R Z6652 u64 64),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4254,(R (R (R Z7117 u64 64) u71 71) u88 88),(R u1 Z102 1)⟩,⟨(R Z1354 u92 92),Z5121,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u45 Z2339 45),(R Z5480 u102 102),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3198,(R Z6024 u68 68),Z3198,Z3198⟩⟩,⟨⟨(R Z559 u76 76),Z4400,(R Z7596 u64 64),(R Z559 u76 76)⟩,⟨(R u93 Z1493 93),(R Z5213 u102 102),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2556 113),(R Z5581 u120 120),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3467,(R Z6248 u88 88),Z3467,Z3467⟩⟩,⟨⟨Z934,Z4529,Z934,Z934⟩,⟨(R Z1736 u42 42),(R Z5305 u112 112),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R (R Z2786 u102 102) u120 120),(R (R Z5676 u102 102) u120 120),(R (R Z2786 u102 102) u120 120),(R (R Z2786 u102 102) u120 120)⟩,⟨Z3759,(R Z6486 u88 88),Z3759,Z3759⟩⟩,⟨⟨Z1108,(R Z4715 u120 120),Z1108,Z1108⟩,⟨Z2189,(R Z5388 u102 102),Z2189,Z2189⟩,⟨Z3017,(R Z5804 u102 102),Z3017,Z3017⟩,⟨Z4143,Z6684,Z4143,Z4143⟩⟩⟩,⟨⟨⟨Z266,(R Z4295 u112 112),Z7258,Z266⟩,⟨Z1402,Z5142,Z1402,Z1402⟩,⟨(R u109 Z2424 109),Z5509,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3259,(R Z6080 u70 70),Z3259,Z3259⟩⟩,⟨⟨Z618,(R Z4432 u100 100),(R Z7678 u88 88),Z618⟩,⟨(R u29 Z1509 29),Z5233,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2604 113),Z5602,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3531,(R Z6354 u88 88),Z3531,Z3531⟩⟩,⟨⟨Z982,(R (R Z4569 u100 100) u112 112),Z982,Z982⟩,⟨Z1826,Z5325,Z1826,Z1826⟩,⟨Z2847,Z5705,Z2847,Z2847⟩,⟨Z3816,Z6560,Z3816,Z3816⟩⟩,⟨⟨Z1148,Z5060,Z1148,Z1148⟩,⟨Z2225,Z5418,Z2225,Z2225⟩,⟨Z3038,(R Z5856 u112 112),Z3038,Z3038⟩,⟨(R Z4174 u120 120),(R Z6765 u68 68),(R Z4174 u120 120),(R Z4174 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4204,(R Z6841 u68 68),(R u65 Z28 65)⟩,⟨Z1208,Z5085,Z1208,Z1208⟩,⟨(R u45 Z2297 45),Z5443,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3079,(R (R Z5956 u68 68) u70 70),Z3079,Z3079⟩⟩,⟨⟨(R u12 Z460 12),(R Z4334 u102 102),(R Z7489 u88 88),(R u12 Z460 12)⟩,⟨(R u28 Z1426 28),Z5180,(R u28 Z1426 28),(R u28 Z1426 28)⟩,⟨(R u113 Z2510 113),(R Z5533 u102 102),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3333,(R Z6154 u71 71),Z3333,Z3333⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z4467,(R Z7758 u64 64),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u29 Z1567 29),Z5257,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R Z2675 u100 100) u120 120),(R Z5639 u120 120),(R (R Z2675 u100 100) u120 120),(R (R Z2675 u100 100) u120 120)⟩,⟨Z3632,Z6410,Z3632,Z3632⟩⟩,⟨⟨(R u28 Z1003 28),(R Z4611 u102 102),(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨(R u104 (R u103 Z2008 103) 104),Z5350,(R u104 (R u103 Z2008 103) 104),(R u104 (R u103 Z2008 103) 104)⟩,⟨(R Z2969 u42 42),(R (R Z5743 u112 112) u120 120),(R Z2969 u42 42),(R Z2969 u42 42)⟩,⟨Z3866,(R Z6600 u64 64),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4238 u120 120),(R (R Z6877 u64 64) u68 68),(R u65 Z69 65)⟩,⟨Z1304,Z5103,Z1304,Z1304⟩,⟨(R u109 Z2322 109),(R (R Z5464 u100 100) u102 102),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z5996 u68 68),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u12 Z519 12),Z4370,Z7552,(R u12 Z519 12)⟩,⟨(R u29 Z1476 29),Z5196,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u49 Z2528 49),(R Z5556 u102 102),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3388,Z6212,Z3388,Z3388⟩⟩,⟨⟨Z907,Z4503,Z7835,Z907⟩,⟨(R u80 Z1648 80),(R (R Z5280 u102 102) u112 112),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨Z2749,Z5657,Z2749,Z2749⟩,⟨Z3706,(R Z6458 u88 88),Z3706,Z3706⟩⟩,⟨⟨Z1065,(R (R Z4695 u112 112) u120 120),Z1065,Z1065⟩,⟨(R u106 Z2175 106),Z5371,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨Z2990,(R (R Z5775 u100 100) u120 120),Z2990,Z2990⟩,⟨Z4122,Z6660,Z4122,Z4122⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4262,(R (R Z7157 u64 64) u71 71),(R u65 Z129 65)⟩,⟨Z1358,Z5125,Z1358,Z1358⟩,⟨Z2382,Z5497,Z2382,Z2382⟩,⟨Z3208,(R Z6034 u70 70),Z3208,Z3208⟩⟩,⟨⟨(R Z563 u76 76),(R Z4406 u120 120),Z7618,(R Z563 u76 76)⟩,⟨(R u93 Z1497 93),Z5219,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2576 49),Z5586,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3493,Z6268,Z3493,Z3493⟩⟩,⟨⟨Z959,(R Z4536 u112 112),Z959,Z959⟩,⟨Z1765,(R Z5309 u120 120),Z1765,Z1765⟩,⟨Z2805,(R Z5693 u112 112),Z2805,Z2805⟩,⟨Z3763,Z6534,Z3763,Z3763⟩⟩,⟨⟨Z1118,(R Z4720 u120 120),Z1118,Z1118⟩,⟨Z2209,Z5405,Z2209,Z2209⟩,⟨Z3023,(R (R Z5808 u102 102) u112 112),Z3023,Z3023⟩,⟨Z4148,(R Z6700 u64 64),Z4148,Z4148⟩⟩⟩,⟨⟨⟨Z314,Z4306,(R Z7286 u64 64),Z314⟩,⟨(R Z1408 u92 92),Z5146,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),Z5515,(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨Z3291,(R Z6092 u70 70),Z3291,Z3291⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4445,(R Z7683 u88 88),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1529 93),(R Z5237 u100 100),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2614 113),Z5606,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3546,Z6366,Z3546,Z3546⟩⟩,⟨⟨Z986,(R Z4579 u100 100),Z986,Z986⟩,⟨Z1833,(R Z5330 u100 100),Z1833,Z1833⟩,⟨(R (R Z2864 u40 40) u64 64),(R (R Z5712 u100 100) u112 112),(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩,⟨Z3826,(R Z6567 u64 64),Z3826,Z3826⟩⟩,⟨⟨Z1158,Z5067,Z1158,Z1158⟩,⟨Z2238,Z5425,Z2238,Z2238⟩,⟨Z3044,Z5860,Z3044,Z3044⟩,⟨Z4179,(R Z6772 u68 68),Z4179,Z4179⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4186,(R Z6799 u68 68),(R u1 Z11 1)⟩,⟨Z1187,Z5072,Z1187,Z1187⟩,⟨Z2247,Z5430,Z2247,Z2247⟩,⟨Z3051,(R (R Z5865 u112 112) u120 120),Z3051,Z3051⟩⟩,⟨⟨(R (R Z324 u8 8) u39 39),Z4314,(R Z7336 u88 88),(R (R Z324 u8 8) u39 39)⟩,⟨(R u28 Z1414 28),(R Z5154 u100 100),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u49 Z2493 49),Z5520,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R (R Z3314 u112 112) u120 120),(R Z6114 u71 71),(R (R Z3314 u112 112) u120 120),(R (R Z3314 u112 112) u120 120)⟩⟩,⟨⟨(R Z693 u16 16),(R Z4451 u112 112),Z7734,(R Z693 u16 16)⟩,⟨(R u93 Z1534 93),Z5244,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2645,(R (R Z5613 u100 100) u120 120),Z2645,Z2645⟩,⟨Z3589,Z6380,Z3589,Z3589⟩⟩,⟨⟨Z992,(R Z4588 u100 100),Z992,Z992⟩,⟨(R Z1844 u40 40),Z5337,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u49 Z2907 49),(R Z5719 u102 102),(R u49 Z2907 49),(R u49 Z2907 49)⟩,⟨Z3843,Z6580,Z3843,Z3843⟩⟩⟩,⟨⟨⟨Z35,Z4212,(R Z6850 u68 68),Z35⟩,⟨Z1219,Z5090,Z1219,Z1219⟩,⟨(R u45 Z2305 45),Z5451,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3086,(R Z5966 u68 68),Z3086,Z3086⟩⟩,⟨⟨(R u106 Z495 106),(R Z4351 u112 112),(R Z7505 u88 88),(R u106 Z495 106)⟩,⟨(R u28 Z1431 28),(R Z5185 u112 112),(R u28 Z1431 28),(R u28 Z1431 28)⟩,⟨(R u113 Z2515 113),Z5540,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3351,Z6172,Z3351,Z3351⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4476 u100 100),Z7780,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1582 93),(R Z5264 u120 120),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R Z2680 u100 100) u120 120),(R Z5644 u112 112),(R (R Z2680 u100 100) u120 120),(R (R Z2680 u100 100) u120 120)⟩,⟨Z3642,Z6426,Z3642,Z3642⟩⟩,⟨⟨Z1008,(R Z4675 u112 112),Z1008,Z1008⟩,⟨(R Z2107 u42 42),(R Z5358 u112 112),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z2976,(R Z5748 u120 120),Z2976,Z2976⟩,⟨Z3877,Z6638,Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4244,(R Z7017 u70 70),(R u1 Z89 1)⟩,⟨(R u28 Z1321 28),(R Z5111 u120 120),(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨(R u109 Z2328 109),(R Z5471 u100 100),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3158,(R Z6010 u68 68),Z3158,Z3158⟩⟩,⟨⟨Z550,Z4380,(R Z7572 u88 88),Z550⟩,⟨(R u93 Z1486 93),Z5205,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2549 113),Z5574,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3455,Z6228,Z3455,Z3455⟩⟩,⟨⟨Z924,Z4510,Z924,Z924⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5298 u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2769,Z5662,Z2769,Z2769⟩,⟨Z3724,(R Z6472 u88 88),Z3724,Z3724⟩⟩,⟨⟨(R u93 Z1083 93),(R Z4704 u112 112),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u106 Z2182 106),(R (R Z5378 u100 100) u120 120),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3000,(R (R Z5782 u100 100) u112 112),Z3000,Z3000⟩,⟨Z4132,(R Z6670 u64 64),Z4132,Z4132⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z4274 u100 100),Z7183,(R Z164 u8 8)⟩,⟨(R u28 Z1369 28),(R Z5133 u112 112),(R u28 Z1369 28),(R u28 Z1369 28)⟩,⟨(R u45 Z2395 45),(R Z5502 u112 112),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R Z3234 u64 64),(R (R Z6054 u70 70) u88 88),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u12 Z574 12),Z4415,(R (R Z7651 u64 64) u88 88),(R u12 Z574 12)⟩,⟨(R u29 Z1502 29),Z5224,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2587 49),(R Z5593 u112 112),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3501,Z6278,Z3501,Z3501⟩⟩,⟨⟨Z969,Z4547,Z969,Z969⟩,⟨(R Z1791 u39 39),Z5314,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u103 Z2830 103),(R (R Z5698 u112 112) u120 120),(R u103 Z2830 103),(R u103 Z2830 103)⟩,⟨Z3773,Z6546,Z3773,Z3773⟩⟩,⟨⟨Z1139,Z4727,Z1139,Z1139⟩,⟨Z2217,(R Z5410 u112 112),Z2217,Z2217⟩,⟨Z3030,(R (R Z5813 u102 102) u120 120),Z3030,Z3030⟩,⟨(R Z4156 u102 102),(R (R Z6724 u68 68) u70 70),(R Z4156 u102 102),(R Z4156 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4194,(R Z6809 u68 68),(R u65 Z20 65)⟩,⟨(R (R Z1198 u71 71) u88 88),Z5076,(R (R Z1198 u71 71) u88 88),(R (R Z1198 u71 71) u88 88)⟩,⟨(R u12 Z2252 12),(R Z5434 u102 102),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3060,(R Z5869 u120 120),Z3060,Z3060⟩⟩,⟨⟨(R u1 Z420 1),Z4318,Z7355,(R u1 Z420 1)⟩,⟨(R u28 Z1418 28),(R (R Z5160 u102 102) u112 112),(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨(R u49 Z2502 49),Z5526,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3318,(R Z6130 u71 71),Z3318,Z3318⟩⟩,⟨⟨(R Z722 u70 70),(R Z4456 u120 120),Z7739,(R Z722 u70 70)⟩,⟨(R u29 Z1554 29),(R Z5248 u100 100),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2650,(R Z5619 u102 102),Z2650,Z2650⟩,⟨Z3613,Z6392,Z3613,Z3613⟩⟩,⟨⟨Z996,(R (R Z4603 u102 102) u112 112),Z996,Z996⟩,⟨Z1931,Z5341,Z1931,Z1931⟩,⟨Z2942,(R Z5723 u102 102),Z2942,Z2942⟩,⟨Z3854,Z6588,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4219 u102 102),(R Z6864 u68 68),(R u1 Z39 1)⟩,⟨Z1254,Z5096,Z1254,Z1254⟩,⟨(R u109 Z2315 109),(R Z5455 u102 102),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3095,(R Z5978 u68 68),Z3095,Z3095⟩⟩,⟨⟨(R u106 Z505 106),Z4358,(R (R Z7511 u64 64) u88 88),(R u106 Z505 106)⟩,⟨(R u29 Z1468 29),(R Z5189 u120 120),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u113 Z2519 113),(R (R Z5546 u100 100) u112 112),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3359,Z6194,Z3359,Z3359⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4494 u112 112),Z7789,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1592 93),(R (R Z5268 u100 100) u102 102),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2714 113),(R Z5648 u120 120),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3651,Z6434,Z3651,Z3651⟩⟩,⟨⟨(R (R Z1037 u88 88) u92 92),Z4683,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R u109 Z2121 109),Z5362,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2983,Z5752,Z2983,Z2983⟩,⟨Z3881,Z6648,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4250,(R Z7100 u71 71),(R u1 Z99 1)⟩,⟨Z1341,Z5115,Z1341,Z1341⟩,⟨(R u45 Z2333 45),(R (R Z5477 u102 102) u120 120),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3181 u64 64),(R Z6018 u68 68),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z556,(R Z4384 u100 100),(R (R Z7577 u64 64) u88 88),Z556⟩,⟨(R u93 Z1490 93),Z5209,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2553 113),(R Z5578 u112 112),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3462,Z6242,Z3462,Z3462⟩⟩,⟨⟨Z931,(R Z4516 u100 100),Z931,Z931⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5302,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2783 u102 102) u120 120),(R Z5671 u100 100),(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩,⟨Z3741,(R Z6480 u88 88),Z3741,Z3741⟩⟩,⟨⟨Z1102,(R Z4710 u120 120),Z1102,Z1102⟩,⟨(R u106 Z2186 106),(R Z5384 u102 102),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨Z3011,(R Z5787 u100 100),Z3011,Z3011⟩,⟨Z4138,Z6676,Z4138,Z4138⟩⟩⟩,⟨⟨⟨Z256,Z4292,(R Z7231 u88 88),Z256⟩,⟨Z1380,Z5137,Z1380,Z1380⟩,⟨(R u109 Z2421 109),Z5506,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3245,(R Z6074 u70 70),Z3245,Z3245⟩⟩,⟨⟨(R u28 (R u12 Z581 12) 28),Z4420,(R Z7669 u88 88),(R u28 (R u12 Z581 12) 28)⟩,⟨(R u29 Z1506 29),(R Z5230 u112 112),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2591 49),Z5597,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3521,(R Z6292 u64 64),Z3521,Z3521⟩⟩,⟨⟨Z979,(R (R Z4556 u100 100) u102 102),Z979,Z979⟩,⟨Z1820,Z5321,Z1820,Z1820⟩,⟨(R Z2835 u120 120),(R Z5702 u120 120),(R Z2835 u120 120),(R Z2835 u120 120)⟩,⟨Z3797,Z6554,Z3797,Z3797⟩⟩,⟨⟨(R (R Z1145 u70 70) u88 88),Z5057,(R (R Z1145 u70 70) u88 88),(R (R Z1145 u70 70) u88 88)⟩,⟨Z2222,(R Z5414 u120 120),Z2222,Z2222⟩,⟨Z3034,(R (R Z5853 u112 112) u120 120),Z3034,Z3034⟩,⟨(R Z4170 u112 112),(R Z6757 u68 68),(R Z4170 u112 112),(R Z4170 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4200,(R (R Z6823 u68 68) u88 88),(R u65 Z25 65)⟩,⟨Z1203,Z5082,Z1203,Z1203⟩,⟨(R u12 Z2262 12),Z5440,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨(R u28 Z3067 28),(R Z5875 u68 68),(R u28 Z3067 28),(R u28 Z3067 28)⟩⟩,⟨⟨(R u65 Z446 65),Z4326,Z7383,(R u65 Z446 65)⟩,⟨(R u28 (R u12 Z1423 12) 28),(R Z5164 u102 102),(R u28 (R u12 Z1423 12) 28),(R u28 (R u12 Z1423 12) 28)⟩,⟨(R u113 Z2507 113),Z5530,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3325,(R Z6146 u71 71),Z3325,Z3325⟩⟩,⟨⟨(R Z776 u71 71),Z4463,Z7752,(R Z776 u71 71)⟩,⟨(R u29 Z1564 29),(R Z5254 u120 120),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2654,(R Z5623 u102 102),Z2654,Z2654⟩,⟨Z3618,(R Z6400 u64 64),Z3618,Z3618⟩⟩,⟨⟨(R u28 Z1000 28),(R (R Z4608 u102 102) u120 120),(R u28 Z1000 28),(R u28 Z1000 28)⟩,⟨(R Z1948 u40 40),(R Z5347 u112 112),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2959,Z5740,Z2959,Z2959⟩,⟨Z3858,Z6596,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4234 u112 112),(R Z6869 u68 68),(R u1 Z43 1)⟩,⟨(R u93 Z1286 93),Z5100,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2319 109),Z5461,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3104 u92 92),(R Z5990 u68 68),(R Z3104 u92 92),(R Z3104 u92 92)⟩⟩,⟨⟨(R u12 Z515 12),Z4367,Z7532,(R u12 Z515 12)⟩,⟨(R u29 Z1473 29),Z5193,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2524 49),(R Z5553 u102 102),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3382,Z6206,Z3382,Z3382⟩⟩,⟨⟨Z894,(R Z4499 u120 120),(R Z7826 u64 64),Z894⟩,⟨Z1606,(R Z5275 u100 100),Z1606,Z1606⟩,⟨Z2734,Z5652,Z2734,Z2734⟩,⟨Z3675,(R Z6448 u64 64),Z3675,Z3675⟩⟩,⟨⟨(R (R (R Z1041 u68 68) u88 88) u92 92),Z4691,(R (R (R Z1041 u68 68) u88 88) u92 92),(R (R (R Z1041 u68 68) u88 88) u92 92)⟩,⟨(R u106 Z2170 106),(R Z5368 u112 112),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z2987,(R (R Z5759 u100 100) u102 102),Z2987,Z2987⟩,⟨Z3885,Z6654,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4255,(R (R Z7136 u64 64) u71 71),(R u1 Z103 1)⟩,⟨(R Z1355 u92 92),(R Z5122 u112 112),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u109 (R u106 Z2361 106) 109),(R Z5494 u112 112),(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨Z3205,(R (R Z6026 u64 64) u68 68),Z3205,Z3205⟩⟩,⟨⟨(R Z560 u76 76),(R Z4402 u112 112),Z7598,(R Z560 u76 76)⟩,⟨(R u93 Z1494 93),Z5216,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2557 113),(R Z5583 u120 120),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3488,Z6256,Z3488,Z3488⟩⟩,⟨⟨Z936,Z4531,Z936,Z936⟩,⟨(R Z1737 u42 42),(R Z5306 u112 112),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2787,(R Z5677 u102 102),Z2787,Z2787⟩,⟨Z3760,(R Z6488 u88 88),Z3760,Z3760⟩⟩,⟨⟨Z1111,(R Z4716 u120 120),Z1111,Z1111⟩,⟨Z2197,(R Z5389 u102 102),Z2197,Z2197⟩,⟨Z3018,(R Z5805 u102 102),Z3018,Z3018⟩,⟨Z4144,(R Z6688 u64 64),Z4144,Z4144⟩⟩⟩,⟨⟨⟨Z267,(R Z4296 u112 112),(R Z7277 u64 64),Z267⟩,⟨Z1403,(R Z5143 u112 112),Z1403,Z1403⟩,⟨(R (R Z2456 u40 40) u64 64),Z5510,(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨Z3260,(R Z6082 u70 70),Z3260,Z3260⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4433 u102 102),(R Z7680 u88 88),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1510 29),Z5234,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2605 113),(R Z5603 u112 112),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3536,(R Z6356 u88 88),Z3536,Z3536⟩⟩,⟨⟨Z983,(R (R Z4572 u100 100) u112 112),Z983,Z983⟩,⟨Z1827,Z5326,Z1827,Z1827⟩,⟨Z2853,Z5706,Z2853,Z2853⟩,⟨Z3818,Z6562,Z3818,Z3818⟩⟩,⟨⟨Z1152,Z5061,Z1152,Z1152⟩,⟨Z2235,Z5419,Z2235,Z2235⟩,⟨Z3041,(R Z5857 u120 120),Z3041,Z3041⟩,⟨(R Z4175 u120 120),(R Z6766 u68 68),(R Z4175 u120 120),(R Z4175 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4206,(R Z6842 u68 68),(R u65 Z30 65)⟩,⟨Z1210,Z5086,Z1210,Z1210⟩,⟨(R u45 Z2298 45),(R Z5445 u102 102),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3080,(R (R Z5958 u68 68) u71 71),Z3080,Z3080⟩⟩,⟨⟨Z465,(R Z4336 u102 102),Z7495,Z465⟩,⟨(R u28 (R u12 Z1427 12) 28),Z5181,(R u28 (R u12 Z1427 12) 28),(R u28 (R u12 Z1427 12) 28)⟩,⟨(R u113 Z2511 113),Z5536,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3335,(R Z6156 u71 71),Z3335,Z3335⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z4469,Z7761,(R u80 (R u72 Z817 72) 80)⟩,⟨(R u29 Z1568 29),(R Z5258 u100 100),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R Z2676 u120 120),Z5640,(R Z2676 u120 120),(R Z2676 u120 120)⟩,⟨Z3633,Z6412,Z3633,Z3633⟩⟩,⟨⟨(R u28 Z1004 28),(R Z4615 u102 102),(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨(R u104 (R u103 Z2009 103) 104),Z5351,(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,⟨(R Z2970 u42 42),(R Z5744 u112 112),(R Z2970 u42 42),(R Z2970 u42 42)⟩,⟨Z3868,Z6630,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4239 u120 120),(R (R Z6880 u64 64) u68 68),(R u65 Z70 65)⟩,⟨Z1307,Z5104,Z1307,Z1307⟩,⟨(R u109 Z2323 109),(R Z5467 u100 100),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6002 u68 68),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u12 Z522 12),Z4373,Z7559,(R u12 Z522 12)⟩,⟨(R u29 Z1477 29),Z5197,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2529 49),(R Z5557 u102 102),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3390,Z6214,Z3390,Z3390⟩⟩,⟨⟨Z920,Z4504,(R Z7836 u64 64),Z920⟩,⟨(R (R Z1654 u88 88) u92 92),(R (R Z5281 u102 102) u120 120),(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨Z2750,(R Z5658 u112 112),Z2750,Z2750⟩,⟨Z3716,(R Z6460 u88 88),Z3716,Z3716⟩⟩,⟨⟨(R u93 Z1070 93),(R (R Z4696 u112 112) u120 120),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u106 Z2176 106),Z5372,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u106 Z2991 106),(R Z5776 u100 100),(R u106 Z2991 106),(R u106 Z2991 106)⟩,⟨Z4123,Z6662,Z4123,Z4123⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4265,(R Z7158 u71 71),(R u65 Z130 65)⟩,⟨(R Z1359 u92 92),Z5126,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u45 Z2383 45),Z5498,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3209,(R Z6038 u70 70),Z3209,Z3209⟩⟩,⟨⟨(R u12 Z567 12),(R Z4408 u120 120),Z7625,(R u12 Z567 12)⟩,⟨(R u93 Z1498 93),Z5220,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2577 49),Z5587,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3495,Z6270,Z3495,Z3495⟩⟩,⟨⟨Z960,(R Z4539 u120 120),Z960,Z960⟩,⟨(R Z1786 u39 39),Z5310,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R Z2810 u39 39),(R Z5694 u120 120),(R Z2810 u39 39),(R Z2810 u39 39)⟩,⟨Z3764,Z6536,Z3764,Z3764⟩⟩,⟨⟨Z1119,Z4722,Z1119,Z1119⟩,⟨Z2210,Z5406,Z2210,Z2210⟩,⟨Z3025,(R (R Z5809 u102 102) u112 112),Z3025,Z3025⟩,⟨(R Z4151 u100 100),Z6704,(R Z4151 u100 100),(R Z4151 u100 100)⟩⟩⟩,⟨⟨⟨Z317,Z4307,Z7313,Z317⟩,⟨(R Z1409 u92 92),Z5147,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R Z5516 u112 112),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨Z3294,(R Z6094 u70 70),Z3294,Z3294⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4446,(R (R Z7684 u64 64) u88 88),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1530 93),(R Z5238 u102 102),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2615 113),Z5607,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3547,Z6368,Z3547,Z3547⟩⟩,⟨⟨Z988,(R Z4580 u100 100),Z988,Z988⟩,⟨Z1834,(R Z5331 u102 102),Z1834,Z1834⟩,⟨(R (R Z2865 u40 40) u64 64),(R (R Z5713 u100 100) u120 120),(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩,⟨Z3827,(R Z6568 u64 64),Z3827,Z3827⟩⟩,⟨⟨Z1164,(R Z5068 u112 112),Z1164,Z1164⟩,⟨Z2239,(R Z5426 u112 112),Z2239,Z2239⟩,⟨Z3045,Z5861,Z3045,Z3045⟩,⟨Z4180,(R Z6774 u68 68),Z4180,Z4180⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39070 ok39070)
