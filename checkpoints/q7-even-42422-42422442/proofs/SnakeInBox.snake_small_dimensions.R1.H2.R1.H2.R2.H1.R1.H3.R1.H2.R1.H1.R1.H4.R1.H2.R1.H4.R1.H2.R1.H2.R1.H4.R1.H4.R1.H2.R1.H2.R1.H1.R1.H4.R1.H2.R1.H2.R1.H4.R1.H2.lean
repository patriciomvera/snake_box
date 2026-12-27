import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1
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
private def s34363 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211591) (lf 7674737348549831868472) (lf 57349)) (node (lf 1466531) (lf 900827140072210486) (lf 1466531) (lf 1466531)) (node (lf 128106595131529) (lf 9298059818845317169180) (lf 128106595131529) (lf 128106595131529)) (node (lf 7047274567) (lf 1130517866820010022) (lf 7047274567) (lf 7047274567))) (node (node (lf 1188963496369373188) (lf 3391869) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 846771849111306380) (lf 94568201715736) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 663625) (lf 117659422523478) (lf 663625) (lf 663625)) (node (lf 139654017663150) (lf 6789068426640514777096) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 783705509597364358) (lf 810731499300347928) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 9076653869361651925142) (lf 963870385479794742) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14430150809) (lf 1144052855495180412) (lf 14430150809) (lf 14430150809)) (node (lf 140204310421687) (lf 1107963581577822222) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 12282175639) (lf 123156577935456) (lf 12282175639) (lf 12282175639)) (node (lf 466977) (lf 7822230218754297856024) (lf 466977) (lf 466977)) (node (lf 17114603743) (lf 1130537656016338952) (lf 17114603743) (lf 17114603743)) (node (lf 3449251) (lf 1153052356557783062) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1335435) (lf 3391829) (lf 8707755023276515573828) (lf 1335435)) (node (lf 8412490009117514285188) (lf 954873085252239432) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 44535388872717) (lf 109962706878536) (lf 44535388872717) (lf 44535388872717)) (node (lf 16577781927) (lf 891820483057057819) (lf 16577781927) (lf 16577781927))) (node (node (lf 6198790635083801870468) (lf 89620399390744) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1466419) (lf 900805697045331996) (lf 1466419) (lf 1466419)) (node (lf 102158438002440724053245970) (lf 1135007173199233078) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7986896979) (lf 882780298318970888) (lf 7986896979) (lf 7986896979))) (node (node (lf 14161191059) (lf 1008889885857701912) (lf 14161191059) (lf 14161191059)) (node (lf 101716973658265) (lf 1144030863249358932) (lf 101716973658265) (lf 101716973658265)) (node (lf 761939) (lf 7896161325630509187124) (lf 761939) (lf 761939)) (node (lf 16443580601) (lf 1107966880112705556) (lf 16443580601) (lf 16443580601))) (node (node (lf 31337759301641) (lf 116559775957059) (lf 31337759301641) (lf 31337759301641)) (node (lf 97926681115941660810297348) (lf 9371900836136794882072) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 17248821457) (lf 1130512367651176462) (lf 17248821457) (lf 17248821457)) (node (lf 3244303) (lf 936849882931986464) (lf 3244303) (lf 3244303)))) (node (node (node (lf 9463472261) (lf 3408225) (lf 8781587036667273412678) (lf 9463472261)) (node (lf 8486285992611741450374) (lf 1135019269370642508) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 130306960662733) (lf 1008905283852566580) (lf 130306960662733) (lf 130306960662733)) (node (lf 15906726059) (lf 1130538759688732742) (lf 15906726059) (lf 15906726059))) (node (node (lf 9887797112474035109892) (lf 100066498052150) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 93091568025198314593337380) (lf 138549740568700) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14295916741) (lf 819754099905314868) (lf 14295916741) (lf 14295916741)) (node (lf 13724936101521842143284) (lf 7674737322161552801800) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 83418980840616371656237060) (lf 810737553593761820) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 2056381) (lf 8264843990133075312664) (lf 2056381) (lf 2056381)) (node (lf 2056395) (lf 9371909859828724056118) (lf 2056395) (lf 2056395)) (node (lf 14020088513050675216444) (lf 9076689878363098628116) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 12416393353) (lf 109964250431560) (lf 12416393353) (lf 12416393353)) (node (lf 1035945575462789314) (lf 95669055619100) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1892547) (lf 140747420688404) (lf 1892547) (lf 1892547)) (node (lf 3326245) (lf 1044949469739221024) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2617368583) (lf 3457393) (lf 9076861048134287851600) (lf 2617368583)) (node (lf 8560118005452542083208) (lf 1135024764781297750) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 7449747471) (lf 963882481718313036) (lf 7449747471) (lf 7449747471)) (node (lf 139104127393965) (lf 1130534364192292972) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 112710479093893) (lf 123158389719136) (lf 112710479093893) (lf 112710479093893)) (node (lf 9002857884217955877012) (lf 116559910666324) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12618104422856248672278) (lf 1008916279371497544) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2023543) (lf 675616912067182604) (lf 2023543) (lf 2023543))) (node (node (lf 6641530511650192507012) (lf 1008913529384468508) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12685058205) (lf 954857689203769368) (lf 12685058205) (lf 12685058205)) (node (lf 15101304989) (lf 9372081014206750490710) (lf 15101304989) (lf 15101304989)) (node (lf 9445881521099734106302) (lf 1044917583901622294) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 14966513807) (lf 900827139937992756) (lf 14966513807) (lf 14966513807)) (node (lf 12101532530700077023300) (lf 1135002774078980124) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 7852564549) (lf 127550328406043) (lf 7852564549) (lf 7852564549)) (node (lf 3359035) (lf 140753863868448) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 548875) (lf 3391821) (lf 1153030368606601272) (lf 548875)) (node (lf 1315106069256880132) (lf 954870335600754742) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 15638012041) (lf 9298077833243826683932) (lf 15638012041) (lf 15638012041)) (node (lf 7449927719) (lf 1130537658029604902) (lf 7449927719) (lf 7449927719))) (node (node (lf 1188989885655097348) (lf 3506557) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 8707709974640019669132) (lf 900803498022076440) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6510223437) (lf 819754099771097140) (lf 6510223437) (lf 6510223437)) (node (lf 7449976913) (lf 8559955857719852957704) (lf 7449976913) (lf 7449976913))) (node (node (lf 114908697043081) (lf 819744752580083736) (lf 114908697043081) (lf 114908697043081)) (node (lf 1515577) (lf 918844284810657864) (lf 1515577) (lf 1515577)) (node (lf 1761433) (lf 8264961099116549947444) (lf 1761433) (lf 1761433)) (node (lf 17249001717) (lf 9076861011850404134926) (lf 17249001717) (lf 17249001717))) (node (node (lf 12282159251) (lf 139649252048963) (lf 12282159251) (lf 12282159251)) (node (lf 581699) (lf 7527091320773662916632) (lf 581699) (lf 581699)) (node (lf 2089183) (lf 1130484879725854732) (lf 2089183) (lf 2089183)) (node (lf 3383707) (lf 936838887815544864) (lf 3383707) (lf 3383707)))) (node (node (node (lf 7158066364012550996100) (lf 3408215) (lf 1153030369411907652) (lf 7158066364012550996100)) (node (lf 1324087979878400006) (lf 1135017068199903304) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 100344237589254090412032012) (lf 138550009200764) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7047274569) (lf 1130531062973005892) (lf 7047274569) (lf 7047274569))) (node (node (lf 7379454317793767399558) (lf 85771571191836) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 16308936883) (lf 1008892088102420508) (lf 16308936883) (lf 16308936883)) (node (lf 16309215443) (lf 963882481986748492) (lf 16309215443) (lf 16309215443)) (node (lf 16577880275) (lf 1062924286098145288) (lf 16577880275) (lf 16577880275))) (node (node (lf 1220629) (lf 1135014318682636312) (lf 1220629) (lf 1220629)) (node (lf 833265998702641304) (lf 1135030261064368224) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 778315) (lf 9371909858729212428340) (lf 778315) (lf 778315)) (node (lf 2105529) (lf 7674674278363839266836) (lf 2105529) (lf 2105529))) (node (node (lf 31338296188937) (lf 123156845822019) (lf 31338296188937) (lf 31338296188937)) (node (lf 117111747289221) (lf 9298167903037351002136) (lf 117111747289221) (lf 117111747289221)) (node (lf 843843) (lf 140754333843470) (lf 843843) (lf 843843)) (node (lf 3277079) (lf 891820483057057824) (lf 3277079) (lf 3277079)))) (node (node (node (lf 10000375941) (lf 3514795) (lf 8707908146763358076998) (lf 10000375941)) (node (lf 92919941079177) (lf 963886881576763476) (lf 92919941079177) (lf 92919941079177)) (node (lf 121509793800333) (lf 918834390816620598) (lf 121509793800333) (lf 121509793800333)) (node (lf 1941613) (lf 1062963868517138459) (lf 1941613) (lf 1941613))) (node (node (lf 95117487743115) (lf 109960827043907) (lf 95117487743115) (lf 95117487743115)) (node (lf 134702322573477) (lf 100067102031926) (lf 134702322573477) (lf 134702322573477)) (node (lf 16443416773) (lf 963869287981432884) (lf 16443416773) (lf 16443416773)) (node (lf 139104664576181) (lf 9076689871766028861448) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 99516339626131) (lf 878301993364799516) (lf 99516339626131) (lf 99516339626131)) (node (lf 1466539) (lf 95668787150872) (lf 1466539) (lf 1466539)) (node (lf 6510321741) (lf 7822338331533634011208) (lf 6510321741) (lf 6510321741)) (node (lf 9445872513900345131196) (lf 9002947938064399990804) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 18143888187405) (lf 123156980588640) (lf 18143888187405) (lf 18143888187405)) (node (lf 1035945575395639430) (lf 954857689472204828) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1925283) (lf 1130531059885998102) (lf 1925283) (lf 1925283)) (node (lf 3260711) (lf 1107999865461932064) (lf 3260711) (lf 3260711)))) (node (node (node (lf 4765048839) (lf 3228021) (lf 8781713156148537688168) (lf 4765048839)) (node (lf 1342130965958639626) (lf 1144031961552699459) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 6375923727) (lf 1008922876038611028) (lf 6375923727) (lf 6375923727)) (node (lf 1135037413930401964) (lf 1130538762238869612) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 7526974222789667537028) (lf 139647641436227) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 65424767508519) (lf 139649654849662) (lf 65424767508519) (lf 65424767508519)) (node (lf 14430134423) (lf 963882482120966220) (lf 14430134423) (lf 14430134423)) (node (lf 13798732086116386390102) (lf 1044912086343483404) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 7822230220957683957892) (lf 1144003926019784732) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16980091037) (lf 1144008873553674264) (lf 16980091037) (lf 16980091037)) (node (lf 16980353229) (lf 1130480481410842632) (lf 16980353229) (lf 16980353229)) (node (lf 17249067261) (lf 9076626829067826954262) (lf 17249067261) (lf 17249067261))) (node (node (lf 14899724430) (lf 963869287243235380) (lf 14899724430) (lf 14899724430)) (node (lf 110514274869385) (lf 7527082315773431414812) (lf 110514274869385) (lf 110514274869385)) (node (lf 16443580645) (lf 135247849324571) (lf 16443580645) (lf 16443580645)) (node (lf 3408193) (lf 1153035864822644772) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1204357) (lf 3359055) (lf 1153035866164822072) (lf 1204357)) (node (lf 125905692598437) (lf 1008913531129298998) (lf 125905692598437) (lf 125905692598437)) (node (lf 614411) (lf 9371900838335818137628) (lf 614411) (lf 614411)) (node (lf 16040927463) (lf 891813885987192859) (lf 16040927463) (lf 16040927463))) (node (node (lf 84122371432581) (lf 3408255) (lf 84122371432581) (lf 84122371432581)) (node (lf 131403384938639) (lf 1008889889079164952) (lf 131403384938639) (lf 131403384938639)) (node (lf 123709085524113) (lf 963869287847215156) (lf 123709085524113) (lf 123709085524113)) (node (lf 909393) (lf 675614713043927048) (lf 909393) (lf 909393))) (node (node (lf 114358941237388) (lf 918841536568459288) (lf 114358941237388) (lf 114358941237388)) (node (lf 3825639449) (lf 954875280852942924) (lf 3825639449) (lf 3825639449)) (node (lf 1745097) (lf 8265042163909842763828) (lf 1745097) (lf 1745097)) (node (lf 2105591) (lf 1153003977911222292) (lf 2105591) (lf 2105591))) (node (node (lf 14429905047) (lf 98967590559796) (lf 14429905047) (lf 14429905047)) (node (lf 1630403) (lf 9371765728147973521432) (lf 1630403) (lf 1630403)) (node (lf 1585320401457348640) (lf 1130512367516958732) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3326217) (lf 882796790993436704) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2483101701) (lf 3359067) (lf 8707908145663846449220) (lf 2483101701)) (node (lf 96218610196615) (lf 954875284275494988) (lf 96218610196615) (lf 96218610196615)) (node (lf 130306155323595) (lf 117659422490710) (lf 130306155323595) (lf 130306155323595)) (node (lf 15638257833) (lf 140754334285892) (lf 15638257833) (lf 15638257833))) (node (node (lf 9597722763) (lf 11544060048) (lf 9597722763) (lf 9597722763)) (node (lf 8929043885775664726162) (lf 11678318736) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1744981) (lf 1008922876307046484) (lf 1744981) (lf 1744981)) (node (lf 68727329415253) (lf 7231952413996934955016) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 15944596496389) (lf 1144021517937393688) (lf 15944596496389) (lf 15944596496389)) (node (lf 1007677) (lf 774704908015468568) (lf 1007677) (lf 1007677)) (node (lf 1810643) (lf 8265042165009354391606) (lf 1810643) (lf 1810643)) (node (lf 1024123) (lf 7305793440084505690132) (lf 1024123) (lf 1024123))) (node (node (lf 101715094462613) (lf 138551552737404) (lf 101715094462613) (lf 101715094462613)) (node (lf 8412670170696942895236) (lf 810740302372831260) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 106994141370981130044981282) (lf 1130494775867523092) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3440925) (lf 1098986069003108384) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13221666949) (lf 3309923) (lf 1153049061244076102) (lf 13221666949)) (node (lf 128104447402121) (lf 1135023665269669972) (lf 128104447402121) (lf 128104447402121)) (node (lf 8707800064226900869260) (lf 1144014372185554998) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8389501005) (lf 1130537660848177232) (lf 8389501005) (lf 8389501005))) (node (node (lf 112711552835723) (lf 112163273441356) (lf 112711552835723) (lf 112711552835723)) (node (lf 134702591025317) (lf 117659288076374) (lf 134702591025317) (lf 134702591025317)) (node (lf 9003002017000365523092) (lf 918834391219273782) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16443547861) (lf 1153035862943596552) (lf 16443547861) (lf 16443547861))) (node (node (lf 99516339658901) (lf 918841536836894748) (lf 99516339658901) (lf 99516339658901)) (node (lf 1548349) (lf 918826693161484312) (lf 1548349) (lf 1548349)) (node (lf 8389369941) (lf 9298113888429124780108) (lf 8389369941) (lf 8389369941)) (node (lf 2089087) (lf 9076861015148939018260) (lf 2089087) (lf 2089087))) (node (node (lf 85837127663780156267462668) (lf 138550143377532) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 40136939708425) (lf 1144008873822109724) (lf 40136939708425) (lf 40136939708425)) (node (lf 1876069) (lf 137999849668640) (lf 1876069) (lf 1876069)) (node (lf 3391797) (lf 1108013059601661984) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13355786375) (lf 3162487) (lf 1153052362329145452) (lf 13355786375)) (node (lf 11745452171) (lf 1135030264486920288) (lf 11745452171) (lf 11745452171)) (node (lf 12322920488879407054862) (lf 1135030262674980960) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 1040495) (lf 140753461166107) (lf 1040495) (lf 1040495))) (node (node (lf 148435076464646) (lf 878287699444989976) (lf 148435076464646) (lf 148435076464646)) (node (lf 93696104730989123407855654) (lf 954862086713409588) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16577650839) (lf 963886880167477332) (lf 16577650839) (lf 16577650839)) (node (lf 16577880279) (lf 8707754992490189996044) (lf 16577880279) (lf 16577880279))) (node (node (lf 47832446984211) (lf 11678318755) (lf 47832446984211) (lf 47832446984211)) (node (lf 1040447) (lf 918829991696367640) (lf 1040447) (lf 1040447)) (node (lf 1826911) (lf 882780298318929928) (lf 1826911) (lf 1826911)) (node (lf 141304291885280) (lf 9002893895968383074326) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 6509830173) (lf 1008905279020490804) (lf 6509830173) (lf 6509830173)) (node (lf 15638012103) (lf 7379517370382741323804) (lf 15638012103) (lf 15638012103)) (node (lf 15906676933) (lf 1130504672546062372) (lf 15906676933) (lf 15906676933)) (node (lf 3547567) (lf 8707908129171172032550) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204359) (lf 3490127) (lf 9076861034940148318264) (lf 1204359)) (node (lf 125906229502117) (lf 1144014371850010678) (lf 125906229502117) (lf 125906229502117)) (node (lf 1679437) (lf 9298167905236374257692) (lf 1679437) (lf 1679437)) (node (lf 16577847527) (lf 1130533261190987832) (lf 16577847527) (lf 16577847527))) (node (node (lf 92919001391241) (lf 3539327) (lf 92919001391241) (lf 92919001391241)) (node (lf 1071952929991475342) (lf 94568470151196) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 123159329734800) (lf 918834391085056054) (lf 123159329734800) (lf 123159329734800)) (node (lf 860241) (lf 8559964864919107715080) (lf 860241) (lf 860241))) (node (node (lf 1543675923) (lf 963859940656201752) (lf 1543675923) (lf 1543675923)) (node (lf 12416639157) (lf 1144026465202847820) (lf 12416639157) (lf 12416639157)) (node (lf 1843353) (lf 7896125296833490157620) (lf 1843353) (lf 1843353)) (node (lf 17248985321) (lf 936830091722489876) (lf 17248985321) (lf 17248985321))) (node (node (lf 13745439023113) (lf 107214598930486) (lf 13745439023113) (lf 13745439023113)) (node (lf 46734412161093) (lf 8265060162915189489688) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101321425) (lf 1130537656284774412) (lf 15101321425) (lf 15101321425)) (node (lf 3260685) (lf 1107976775717404704) (lf 3260685) (lf 3260685)))) (node (node (node (lf 4630618117) (lf 3490139) (lf 1153052359644790852) (lf 4630618117)) (node (lf 127004935774343) (lf 1008918473160097859) (lf 127004935774343) (lf 127004935774343)) (node (lf 130305886871693) (lf 819754099502661684) (lf 130305886871693) (lf 130305886871693)) (node (lf 7449976939) (lf 1130531063107223622) (lf 7449976939) (lf 7449976939))) (node (node (lf 909820592747806859) (lf 13087654032) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 64325255864357) (lf 112161461502028) (lf 64325255864357) (lf 64325255864357)) (node (lf 64327135043605) (lf 1144031964640034902) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727329169461) (lf 7305793433487435923464) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 46732801187861) (lf 107213927710748) (lf 46732801187861) (lf 46732801187861)) (node (lf 94905178124558540946620442) (lf 7379400274593406222360) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1827019) (lf 9298077847537477845046) (lf 1827019) (lf 1827019)) (node (lf 2056435) (lf 1153029266679037972) (lf 2056435) (lf 2056435))) (node (node (lf 12416393367) (lf 98967724777524) (lf 12416393367) (lf 12416393367)) (node (lf 6912925767) (lf 954855490448949276) (lf 6912925767) (lf 6912925767)) (node (lf 1876163) (lf 1130531059751780372) (lf 1876163) (lf 1876163)) (node (lf 3195173) (lf 1044943972181000224) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1543577607) (lf 3260777) (lf 8707908152260916215888) (lf 1543577607)) (node (lf 128105521160329) (lf 1144030862041055299) (lf 128105521160329) (lf 128105521160329)) (node (lf 5436432455) (lf 1008916278968844360) (lf 5436432455) (lf 5436432455)) (node (lf 130307900154029) (lf 1130534363923857512) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 95118293082253) (lf 117657408553027) (lf 95118293082253) (lf 95118293082253)) (node (lf 6936804533563976614036) (lf 98967724621876) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 52232641372183) (lf 1135007173333450806) (lf 52232641372183) (lf 52232641372183)) (node (lf 139104664461493) (lf 1153051256106614792) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 99516339626117) (lf 963856087936163868) (lf 99516339626117) (lf 99516339626117)) (node (lf 4094074909) (lf 95669055586328) (lf 4094074909) (lf 4094074909)) (node (lf 8389369885) (lf 9371954907919625748556) (lf 8389369885) (lf 8389369885)) (node (lf 115457101795695841518534718) (lf 828744798566613014) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 120958896808084) (lf 139651064381566) (lf 120958896808084) (lf 120958896808084)) (node (lf 57729796874309) (lf 918829991964803100) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047258149) (lf 108856349032475) (lf 7047258149) (lf 7047258149)) (node (lf 3506487) (lf 140753326932000) (lf 3506487) (lf 3506487)))) (node (node (node (lf 11208417415) (lf 3449251) (lf 11208417415) (lf 11208417415)) (node (lf 130303739125925) (lf 1144052852273938499) (lf 130303739125925) (lf 130303739125925)) (node (lf 5436448841) (lf 100067236479030) (lf 5436448841) (lf 5436448841)) (node (lf 140203773452463) (lf 140754334695542) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 96216999387271) (lf 107213927677976) (lf 96216999387271) (lf 96216999387271)) (node (lf 100617327796375) (lf 1144013271063314484) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798001593970114710) (lf 1135024765519495254) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17114783927) (lf 1153052355886694412) (lf 17114783927) (lf 17114783927))) (node (node (lf 10268893331) (lf 109964250382408) (lf 10268893331) (lf 10268893331)) (node (lf 17114325175) (lf 1135002773810544664) (lf 17114325175) (lf 17114325175)) (node (lf 778327) (lf 1130517864806744072) (lf 778327) (lf 778327)) (node (lf 3293443) (lf 8707800033984021921814) (lf 3293443) (lf 3293443))) (node (node (lf 352291) (lf 1135014320561684532) (lf 352291) (lf 352291)) (node (lf 128107132035269) (lf 8264961085922410414108) (lf 128107132035269) (lf 128107132035269)) (node (lf 15369543845) (lf 140754334023716) (lf 15369543845) (lf 15369543845)) (node (lf 3260741) (lf 7674728341350577111096) (lf 3260741) (lf 3260741)))))) (node (node (node (node (node (lf 155653) (lf 3293511) (lf 8560181064089500958776) (lf 155653)) (node (lf 1351717) (lf 918834384642531382) (lf 1351717) (lf 1351717)) (node (lf 15638077641) (lf 7822338307344378200092) (lf 15638077641) (lf 15638077641)) (node (lf 7047274535) (lf 1130531060959739942) (lf 7047274535) (lf 7047274535))) (node (node (lf 1188989884648439812) (lf 3416479) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1062952877763674276) (lf 95667713343512) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 794705) (lf 123156980662368) (lf 794705) (lf 794705)) (node (lf 139654017630382) (lf 7231790284410349322248) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 79724190736521) (lf 810737553325326360) (lf 79724190736521) (lf 79724190736521)) (node (lf 9076626847213796245654) (lf 1008906381753581622) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1843415) (lf 7379517383576880857140) (lf 1843415) (lf 1843415)) (node (lf 140204310323383) (lf 140747018076174) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 14429659287) (lf 123156577386563) (lf 14429659287) (lf 14429659287)) (node (lf 1441185969646010400) (lf 7896017195049270280216) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 1843423) (lf 1130538755527983112) (lf 1843423) (lf 1843423)) (node (lf 3482023) (lf 828752495148040224) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1597579) (lf 3424597) (lf 8781541999571487998020) (lf 1597579)) (node (lf 8412526037914533249156) (lf 963880284506996808) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 59928820162573) (lf 112161730134092) (lf 59928820162573) (lf 59928820162573)) (node (lf 15503777959) (lf 1130512371275055172) (lf 15503777959) (lf 15503777959))) (node (node (lf 7379382255801213173892) (lf 83572547936280) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 3691421747) (lf 918820095554846748) (lf 3691421747) (lf 3691421747)) (node (lf 14430150867) (lf 1144014372453990454) (lf 14430150867) (lf 14430150867)) (node (lf 16577896691) (lf 891787497707929608) (lf 16577896691) (lf 16577896691))) (node (node (lf 12013723795) (lf 1008913529116033048) (lf 12013723795) (lf 12013723795)) (node (lf 12416622761) (lf 1008923973939626070) (lf 12416622761) (lf 12416622761)) (node (lf 761931) (lf 9298113875234985246772) (lf 761931) (lf 761931)) (node (lf 2007225) (lf 140747420729364) (lf 2007225) (lf 2007225))) (node (node (lf 18143619751945) (lf 116561320181844) (lf 18143619751945) (lf 18143619751945)) (node (lf 97926681115943859833552900) (lf 8265105198911463276568) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1153045214564942032) (lf 1130531059349127182) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3195157) (lf 1044936275599491104) (lf 3195157) (lf 3195157)))) (node (node (node (lf 10000343173) (lf 3440993) (lf 9002947965552190685254) (lf 10000343173)) (node (lf 8486322021408760414342) (lf 1144026463994478659) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 121510062301325) (lf 1135006073419169844) (lf 121510062301325) (lf 121510062301325)) (node (lf 16040943819) (lf 140750776483867) (lf 16040943819) (lf 16040943819))) (node (node (lf 1207006482449645572) (lf 100065222352950) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 93091568025198314593337364) (lf 139649252196478) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16443416787) (lf 900818893198131252) (lf 16443416787) (lf 16443416787)) (node (lf 16980549875) (lf 8560181037701221892104) (lf 16980549875) (lf 16980549875))) (node (node (lf 86321931657363) (lf 878300893853155356) (lf 86321931657363) (lf 86321931657363)) (node (lf 1564851) (lf 9297861658262689251352) (lf 1564851) (lf 1564851)) (node (lf 1126021967398977738) (lf 9298167919530025418806) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 14020088513050138345532) (lf 1153030366190682132) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 828746454143238280) (lf 112161864310860) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 963880284776317062) (lf 810742501396086812) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1892515) (lf 140747421474836) (lf 1892515) (lf 1892515)) (node (lf 3162407) (lf 1062963868517138464) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4764852231) (lf 3482023) (lf 1153051260938453072) (lf 4764852231)) (node (lf 1044936279962468488) (lf 1135024762163740739) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 7449698375) (lf 1008918477992099916) (lf 7449698375) (lf 7449698375)) (node (lf 1135037413930598604) (lf 1130537662727225452) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 112711552835717) (lf 138549405024380) (lf 112711552835717) (lf 112711552835717)) (node (lf 9002857885867424645268) (lf 117659422294102) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12618104422856248573974) (lf 1135017068938100808) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 69826975260759) (lf 882782497342226444) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 7822122132367603810436) (lf 1134996726765027356) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16980091061) (lf 963864888458526744) (lf 16980091061) (lf 16980091061)) (node (lf 14832804045) (lf 9372081019704308629600) (lf 14832804045) (lf 14832804045)) (node (lf 9445881521099733975230) (lf 1062931982679539734) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 12751913102) (lf 918833285130903604) (lf 12751913102) (lf 12751913102)) (node (lf 114912455614661) (lf 1144009973333737500) (lf 114912455614661) (lf 114912455614661)) (node (lf 7852564517) (lf 138004279394336) (lf 7852564517) (lf 7852564517)) (node (lf 3506491) (lf 140753998102560) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440973) (lf 8560226100085774745656) (lf 77978150488493595035746308)) (node (lf 10773348927598900822020) (lf 963870381587324982) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8560226109437932765320) (lf 9371864809538799108124) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7986798663) (lf 1130538757541249062) (lf 7986798663) (lf 7986798663))) (node (node (lf 92918464454791) (lf 3539325) (lf 92918464454791) (lf 92918464454791)) (node (lf 1062952877763625100) (lf 918817896531591192) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 6510223433) (lf 900818893063913524) (lf 6510223433) (lf 6510223433)) (node (lf 909421) (lf 8707529810309797806088) (lf 909421) (lf 909421))) (node (node (lf 79724123619464) (lf 900803493190197272) (lf 79724123619464) (lf 79724123619464)) (node (lf 3825655861) (lf 1008916277358231624) (lf 3825655861) (lf 3825655861)) (node (lf 15101239497) (lf 9297978767246163886132) (lf 15101239497) (lf 15101239497)) (node (lf 16577896681) (lf 675621310113693716) (lf 16577896681) (lf 16577896681))) (node (node (lf 14429642899) (lf 139651064332414) (lf 14429642899) (lf 14429642899)) (node (lf 614467) (lf 7896026202248525037592) (lf 614467) (lf 614467)) (node (lf 1843297) (lf 1130485979237498892) (lf 1843297) (lf 1843297)) (node (lf 3178761) (lf 1044925280483049504) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1089541) (lf 3424599) (lf 8560226106682844512324) (lf 1089541)) (node (lf 1324114368157466630) (lf 1135017070347386952) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 100344827939109294114947084) (lf 98967724818484) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7047258185) (lf 1130533261996294212) (lf 7047258185) (lf 7047258185))) (node (node (lf 7379454317793767399556) (lf 107212853870620) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 12282388627) (lf 1134992877669023772) (lf 12282388627) (lf 12282388627)) (node (lf 14430134419) (lf 1008918478260535372) (lf 14430134419) (lf 14430134419)) (node (lf 16577880243) (lf 1098953083653980168) (lf 16577880243) (lf 16577880243))) (node (node (lf 15944596496403) (lf 1143997876691820568) (lf 15944596496403) (lf 15944596496403)) (node (lf 516157) (lf 1144037460319125600) (lf 516157) (lf 516157)) (node (lf 680011) (lf 9298167918430513791028) (lf 680011) (lf 680011)) (node (lf 1908921) (lf 8560117993903508357140) (lf 1908921) (lf 1908921))) (node (node (lf 10330428900450345598996) (lf 123158389948512) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 8412670172896167502018) (lf 9371954879332323426328) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 876611) (lf 81366008160276) (lf 876611) (lf 876611)) (node (lf 3424537) (lf 936856480001851424) (lf 3424537) (lf 3424537)))) (node (node (node (lf 11074117765) (lf 3539297) (lf 8781695123058330501190) (lf 11074117765)) (node (lf 128104447402149) (lf 1008922875703066708) (lf 128104447402149) (lf 128104447402149)) (node (lf 130305886822541) (lf 954863187835650102) (lf 130305886822541) (lf 130305886822541)) (node (lf 8389501035) (lf 1130533262801600592) (lf 8389501035) (lf 8389501035))) (node (node (lf 112709673787531) (lf 109964250185800) (lf 112709673787531) (lf 112709673787531)) (node (lf 134702322573461) (lf 109962706681928) (lf 134702322573461) (lf 134702322573461)) (node (lf 14295802005) (lf 1008905284255219764) (lf 14295802005) (lf 14295802005)) (node (lf 16980549861) (lf 1153030365385375752) (lf 16980549861) (lf 16980549861))) (node (node (lf 117108525670547) (lf 900805692213452828) (lf 117108525670547) (lf 117108525670547)) (node (lf 2056371) (lf 810740302104395800) (lf 2056371) (lf 2056371)) (node (lf 8389402717) (lf 9298167929425630068808) (lf 8389402717) (lf 8389402717)) (node (lf 9445872513900345000124) (lf 1153035863748902932) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 85837127537679366701088780) (lf 123156980039747) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1646665) (lf 963864888726962204) (lf 1646665) (lf 1646665)) (node (lf 1990851) (lf 1130534358420930582) (lf 1990851) (lf 1990851)) (node (lf 3309863) (lf 140751447654432) (lf 3309863) (lf 3309863)))) (node (node (node (lf 9597689991) (lf 3277173) (lf 9076861061328427384936) (lf 9597689991)) (node (lf 11745468587) (lf 1144031966183538774) (lf 11745468587) (lf 11745468587)) (node (lf 7449665551) (lf 1135023665605214292) (lf 7449665551) (lf 7449665551)) (node (lf 9298226494919463764140) (lf 140754334613612) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 7527046280383705464964) (lf 139651064135806) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 65424767508503) (lf 819754097892048948) (lf 65424767508503) (lf 65424767508503)) (node (lf 14967038151) (lf 1008918478394753100) (lf 14967038151) (lf 14967038151)) (node (lf 13798732086116386390070) (lf 1062926485121400844) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 7822230220957885309060) (lf 1144000075715338268) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1135011022027194524) (lf 810743600639279128) (lf 1135011022027194524) (lf 1135011022027194524)) (node (lf 14832738461) (lf 1130485978969063432) (lf 14832738461) (lf 14832738461)) (node (lf 141304359002337) (lf 7674728322658879438870) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 122058542596238) (lf 963869282075697204) (lf 122058542596238) (lf 122058542596238)) (node (lf 14027399367) (lf 7822230220953321111580) (lf 14027399367) (lf 14027399367)) (node (lf 15638241477) (lf 135248185573408) (lf 15638241477) (lf 15638241477)) (node (lf 3440961) (lf 8707908128071660404772) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1335429) (lf 3408207) (lf 8707908139066776682552) (lf 1335429)) (node (lf 99517145063557) (lf 1135007172595253302) (lf 99517145063557) (lf 99517145063557)) (node (lf 15772262603) (lf 8265105201110486532124) (lf 15772262603) (lf 15772262603)) (node (lf 16577798375) (lf 1130512370469748792) (lf 16577798375) (lf 16577798375))) (node (node (lf 92918464454789) (lf 3441023) (lf 92918464454789) (lf 92918464454789)) (node (lf 131404458745999) (lf 1134990678645768216) (lf 131404458745999) (lf 131404458745999)) (node (lf 123159329734856) (lf 1008905284121002036) (lf 123159329734856) (lf 123159329734856)) (node (lf 7315726417) (lf 6789077433839769534472) (lf 7315726417) (lf 7315726417))) (node (node (lf 114358941237384) (lf 954852741401444376) (lf 114358941237384) (lf 114358941237384)) (node (lf 1405154423445291032) (lf 963882480107700300) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 1745049) (lf 9298059832039456702516) (lf 1745049) (lf 1745049)) (node (lf 17249001657) (lf 828743699054985236) (lf 17249001657) (lf 17249001657))) (node (node (lf 7896026202252887867526) (lf 98967589773364) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1663171) (lf 7822320290746845429784) (lf 1663171) (lf 1663171)) (node (lf 12986944728738600452128) (lf 1130531059214909452) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3178765) (lf 891803990382395424) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4630585349) (lf 3391835) (lf 1153049061109858372) (lf 4630585349)) (node (lf 127005338443943) (lf 963882476215304259) (lf 127005338443943) (lf 127005338443943)) (node (lf 114912724082829) (lf 123156980629600) (lf 114912724082829) (lf 114912724082829)) (node (lf 15638241449) (lf 936857579513495579) (lf 15638241449) (lf 15638241449))) (node (node (lf 13624254603) (lf 11543904323) (lf 13624254603) (lf 13624254603)) (node (lf 1482805) (lf 98967321968692) (lf 1482805) (lf 1482805)) (node (lf 64327135158341) (lf 1144030865128407124) (lf 64327135158341) (lf 64327135158341)) (node (lf 68727329415221) (lf 7305739390291907379208) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 29139004497941) (lf 92369916755996) (lf 29139004497941) (lf 29139004497941)) (node (lf 516147) (lf 783712107270209560) (lf 516147) (lf 516147)) (node (lf 1810635) (lf 9371846809433940754486) (lf 1810635) (lf 1810635)) (node (lf 1040507) (lf 7674728321559367811092) (lf 1040507) (lf 1040507))) (node (node (lf 10268893333) (lf 139649520787582) (lf 10268893333) (lf 10268893333)) (node (lf 8412670172895966150788) (lf 819747501627588636) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892581) (lf 1130504671472320532) (lf 1892581) (lf 1892581)) (node (lf 3490077) (lf 1107993268392067104) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13221798021) (lf 3342691) (lf 9076861042636729712710) (lf 13221798021)) (node (lf 101716168319113) (lf 1135023662652096579) (lf 101716168319113) (lf 101716168319113)) (node (lf 8707854109071898132620) (lf 918844286421270600) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 68726792429645) (lf 1130538760359821392) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 86321394720901) (lf 116559172468820) (lf 86321394720901) (lf 86321394720901)) (node (lf 103915996881045) (lf 123156846215264) (lf 103915996881045) (lf 103915996881045)) (node (lf 1761367) (lf 954863188238303286) (lf 1761367) (lf 1761367)) (node (lf 16443547829) (lf 8707908112678497615880) (lf 16443547829) (lf 16443547829))) (node (node (lf 117108525703317) (lf 954852741669879836) (lf 117108525703317) (lf 117108525703317)) (node (lf 499765) (lf 1008898685709058072) (lf 499765) (lf 499765)) (node (lf 6241820701) (lf 9371900864724097204300) (lf 6241820701) (lf 6241820701)) (node (lf 14093884496544902529118) (lf 1153052356423565332) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 121506572181645) (lf 138550143057987) (lf 121506572181645) (lf 121506572181645)) (node (lf 57729796874311) (lf 810743600907714588) (lf 57729796874311) (lf 57729796874311)) (node (lf 7315726437) (lf 138001057775648) (lf 7315726437) (lf 7315726437)) (node (lf 3424565) (lf 140753058463776) (lf 3424565) (lf 3424565)))) (node (node (node (lf 10134610055) (lf 3252619) (lf 9076897092324469669996) (lf 10134610055)) (node (lf 15772016811) (lf 1144037459110920259) (lf 15772016811) (lf 15772016811)) (node (lf 12322920488879407022094) (lf 1144037461929738336) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 8523735147) (lf 140754334629998) (lf 8523735147) (lf 8523735147))) (node (node (lf 9731956875) (lf 92369916723224) (lf 9731956875) (lf 9731956875)) (node (lf 93696104730989123407855638) (lf 963869285968166964) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804116164759) (lf 1135023666007867476) (lf 135804116164759) (lf 135804116164759)) (node (lf 16577880247) (lf 8707908114877520871436) (lf 16577880247) (lf 16577880247))) (node (node (lf 10256632912558071889926) (lf 98967322124340) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 8523341879) (lf 954858788715397144) (lf 8523341879) (lf 8523341879)) (node (lf 6510338135) (lf 1130511267736879112) (lf 6510338135) (lf 6510338135)) (node (lf 3187075) (lf 7674737329858134196246) (lf 3187075) (lf 3187075))) (node (node (lf 6509830169) (lf 1008913530995081268) (lf 6509830169) (lf 6509830169)) (node (lf 13490512009) (lf 7527091322972686172188) (lf 13490512009) (lf 13490512009)) (node (lf 15906676901) (lf 1130534359360454692) (lf 15906676901) (lf 15906676901)) (node (lf 3178821) (lf 9076861025044543668262) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1335431) (lf 3162451) (lf 1153052358839484472) (lf 1335431)) (node (lf 125905692565637) (lf 1144014369366499382) (lf 125905692565637) (lf 125905692565637)) (node (lf 42336231399437) (lf 9371954881531346681884) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040911047) (lf 1130534360702631992) (lf 16040911047) (lf 16040911047))) (node (node (lf 110511187435657) (lf 107212852977692) (lf 110511187435657) (lf 110511187435657)) (node (lf 1071961176664260750) (lf 95667981778972) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 123159329702032) (lf 954863188104085558) (lf 123159329702032) (lf 123159329702032)) (node (lf 1657385143260479568) (lf 8707538817509052563464) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 5570207763) (lf 963853888912908312) (lf 5570207763) (lf 5570207763)) (node (lf 101717107875993) (lf 963886878154211412) (lf 101717107875993) (lf 101717107875993)) (node (lf 1646745) (lf 8265060178308352278580) (lf 1646745) (lf 1646745)) (node (lf 2105589) (lf 1044916484389994516) (lf 2105589) (lf 2105589))) (node (node (lf 31337759301653) (lf 109962706837576) (lf 31337759301653) (lf 31337759301653)) (node (lf 55531042086981) (lf 9298077831044803428376) (lf 55531042086981) (lf 55531042086981)) (node (lf 17248821471) (lf 1130538755796418572) (lf 17248821471) (lf 17248821471)) (node (lf 3293453) (lf 140748628738080) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2483200005) (lf 3539291) (lf 9076897070334237114436) (lf 2483200005)) (node (lf 100617059360903) (lf 1008918479804039244) (lf 100617059360903) (lf 100617059360903)) (node (lf 121510062301381) (lf 900818892795478068) (lf 121510062301381) (lf 121510062301381)) (node (lf 7315742795) (lf 1130533262130511942) (lf 7315742795) (lf 7315742795))) (node (node (lf 1155085) (lf 98966986424372) (lf 1155085) (lf 1155085)) (node (lf 64325255864341) (lf 116559508013140) (lf 64325255864341) (lf 64325255864341)) (node (lf 12544308438262509879364) (lf 1135030262943416416) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 13724936101522781798452) (lf 7674728314962298044424) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 83417800140907063963435012) (lf 95668451639324) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1564861) (lf 7526974227183351070744) (lf 1564861) (lf 1564861)) (node (lf 2056415) (lf 9371864823832450269238) (lf 2056415) (lf 2056415)) (node (lf 2056427) (lf 7674737328758622568468) (lf 2056427) (lf 2056427))) (node (node (lf 101715094446217) (lf 98967723991092) (lf 101715094446217) (lf 101715094446217)) (node (lf 5839052807) (lf 1008898685977493532) (lf 5839052807) (lf 5839052807)) (node (lf 1876131) (lf 1130533258775068692) (lf 1876131) (lf 1876131)) (node (lf 3227941) (lf 1098987168514752544) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2617319431) (lf 3309929) (lf 8781695128555888640080) (lf 2617319431)) (node (lf 828755251310133384) (lf 1144030866671910996) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 6376005703) (lf 1135017068535447624) (lf 6376005703) (lf 6376005703)) (node (lf 139104127590605) (lf 1130537662458789992) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 112710479126669) (lf 117660831580246) (lf 112710479126669) (lf 112710479126669)) (node (lf 9002857885867424759972) (lf 100067236249654) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 65426780905495) (lf 1144014372588208182) (lf 65426780905495) (lf 65426780905495)) (node (lf 139104664330421) (lf 1153052355618258952) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 117108525670533) (lf 963877533110681628) (lf 117108525670533) (lf 117108525670533)) (node (lf 8389107765) (lf 810742501127651352) (lf 8389107765) (lf 8389107765)) (node (lf 15101305045) (lf 9372081008709192351820) (lf 15101305045) (lf 15101305045)) (node (lf 141304358953199) (lf 882787994900365334) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 120958896808076) (lf 819754099167117364) (lf 120958896808076) (lf 120958896808076)) (node (lf 44535120437257) (lf 954858788983832604) (lf 44535120437257) (lf 44535120437257)) (node (lf 7852630117) (lf 138001997414432) (lf 7852630117) (lf 7852630117)) (node (lf 3178809) (lf 1108016358136594464) (lf 3178809) (lf 3178809)))) (node (node (node (lf 13355901063) (lf 3187075) (lf 13355901063) (lf 13355901063)) (node (lf 103915460010125) (lf 1144052856904466556) (lf 103915460010125) (lf 103915460010125)) (node (lf 6510223437) (lf 109962841129032) (lf 6510223437) (lf 6510223437)) (node (lf 139654017663206) (lf 5534689829625983565832) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 11745239183) (lf 95667712450584) (lf 11745239183) (lf 11745239183)) (node (lf 135801968418967) (lf 900819990696493110) (lf 135801968418967) (lf 135801968418967)) (node (lf 15101255893) (lf 1144031964774252630) (lf 15101255893) (lf 15101255893)) (node (lf 16577781975) (lf 882783596853854222) (lf 16577781975) (lf 16577781975))) (node (node (lf 100615582834835) (lf 112161460944931) (lf 100615582834835) (lf 100615582834835)) (node (lf 1564847) (lf 1144009973065302040) (lf 1564847) (lf 1564847)) (node (lf 8523604055) (lf 1130531058946473992) (lf 8523604055) (lf 8523604055)) (node (lf 3318163) (lf 1153035863883120662) (lf 3318163) (lf 3318163))) (node (node (lf 1351843) (lf 1144013272338382900) (lf 1351843) (lf 1351843)) (node (lf 114912455598217) (lf 9297978754052024352796) (lf 114912455598217) (lf 114912455598217)) (node (lf 9003074085041038983332) (lf 1130504672680280102) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3293509) (lf 8560172056890246201400) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 548869) (lf 3342663) (lf 9002902921859335503928) (lf 548869)) (node (lf 1315079680977813508) (lf 954863187500105782) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 14027399305) (lf 7896125283639350624284) (lf 14027399305) (lf 14027399305)) (node (lf 7986864231) (lf 1130533259983028262) (lf 7986864231) (lf 7986864231))) (node (node (lf 9740205143286557491204) (lf 3441021) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1062944631225090188) (lf 810731505474502680) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 53331750395977) (lf 138550143451260) (lf 53331750395977) (lf 53331750395977)) (node (lf 1144045712696983726) (lf 7305577260705321746440) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 114908697059469) (lf 810731500307120152) (lf 114908697059469) (lf 114908697059469)) (node (lf 9076653869361651826838) (lf 1135007171320184886) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101255833) (lf 7527091336166825705524) (lf 15101255833) (lf 15101255833)) (node (lf 140204310192311) (lf 1153035863346249742) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 100615582834823) (lf 123158389915744) (lf 100615582834823) (lf 100615582834823)) (node (lf 1597507) (lf 9297969744653746339864) (lf 1597507) (lf 1597507)) (node (lf 17114587351) (lf 140754333794312) (lf 17114587351) (lf 17114587351)) (node (lf 3514795) (lf 882795691481792544) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1335443) (lf 3473749) (lf 9002902928456405270596) (lf 1335443)) (node (lf 8412526040113556504708) (lf 1008916278633300040) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 59928551661581) (lf 116559776645204) (lf 59928551661581) (lf 59928551661581)) (node (lf 9076870068535266164902) (lf 936856480001851419) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7379454313395251101828) (lf 107212585435160) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 12282405043) (lf 954848892573876252) (lf 12282405043) (lf 12282405043)) (node (lf 16309199059) (lf 1008916279237279816) (lf 16309199059) (lf 16309199059)) (node (lf 16443662547) (lf 936823494652723208) (lf 16443662547) (lf 16443662547))) (node (node (lf 14161207443) (lf 1134996726496591896) (lf 14161207443) (lf 14161207443)) (node (lf 12416622745) (lf 1135024763506229334) (lf 12416622745) (lf 12416622745)) (node (lf 761883) (lf 9371900851529957670964) (lf 761883) (lf 761883)) (node (lf 2105577) (lf 7231952420594004721684) (lf 2105577) (lf 2105577))) (node (node (lf 31338296188949) (lf 117659288232022) (lf 31338296188949) (lf 31338296188949)) (node (lf 112713432342661) (lf 9298122867041077215256) (lf 112713432342661) (lf 112713432342661)) (node (lf 942181) (lf 1130533258372415502) (lf 942181) (lf 942181)) (node (lf 3277077) (lf 1107986671322202144) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11074084997) (lf 3473761) (lf 9076734941847163109446) (lf 11074084997)) (node (lf 8486322024707295297670) (lf 963886879429279828) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 130306155323533) (lf 1144013272673927220) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040943787) (lf 140754334302278) (lf 16040943787) (lf 16040943787))) (node (node (lf 1207006483456303108) (lf 107214598701110) (lf 1207006483456303108) (lf 1207006483456303108)) (node (lf 101716973740197) (lf 11678351504) (lf 101716973740197) (lf 101716973740197)) (node (lf 14295916693) (lf 918833291707646004) (lf 14295916693) (lf 14295916693)) (node (lf 16443662549) (lf 8707754990291166740488) (lf 16443662549) (lf 16443662549))) (node (node (lf 99516071190675) (lf 819744752848519196) (lf 99516071190675) (lf 99516071190675)) (node (lf 1564843) (lf 9371648634557661675544) (lf 1564843) (lf 1564843)) (node (lf 1810525) (lf 9371954895824997842998) (lf 1810525) (lf 1810525)) (node (lf 141304224719085) (lf 8560226080294565445652) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 237595) (lf 116559910174787) (lf 237595) (lf 237595)) (node (lf 1035937878814244998) (lf 819749700650844188) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1990891) (lf 140754333892628) (lf 1990891) (lf 1990891)) (node (lf 3211559) (lf 1071971067906097184) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2617434119) (lf 3178869) (lf 9076870055333542608976) (lf 2617434119)) (node (lf 1044936279962452104) (lf 1135024766928781398) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 5033746447) (lf 1135019267558703180) (lf 5033746447) (lf 5033746447)) (node (lf 1135037413930598572) (lf 1108015258624950299) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 112711552966797) (lf 138548129792067) (lf 112711552966797) (lf 112711552966797)) (node (lf 1499191) (lf 123156980432992) (lf 1499191) (lf 1499191)) (node (lf 103367511432038389123694614) (lf 1144024268192858184) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 69826975260727) (lf 891789696731185164) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 7822230220957885309074) (lf 1134992876326379548) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12684992669) (lf 1008900884732313624) (lf 12684992669) (lf 12684992669)) (node (lf 16980353237) (lf 137998641618964) (lf 16980353237) (lf 16980353237)) (node (lf 9445881521099197104318) (lf 1098960780235374614) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 14899396750) (lf 954862087988478004) (lf 14899396750) (lf 14899396750)) (node (lf 13490512069) (lf 6715425576528734748700) (lf 13490512069) (lf 13490512069)) (node (lf 6778560549) (lf 138004547862560) (lf 6778560549) (lf 6778560549)) (node (lf 3350935) (lf 7674674287159932289060) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1106053) (lf 3457357) (lf 8707800052675719594040) (lf 1106053)) (node (lf 99517413531813) (lf 1008906383028650038) (lf 99517413531813) (lf 99517413531813)) (node (lf 1663051) (lf 7896161312436369653788) (lf 1663051) (lf 1663051)) (node (lf 7986798631) (lf 140754334040102) (lf 7986798631) (lf 7986798631))) (node (node (lf 110510650499207) (lf 3359103) (lf 110510650499207) (lf 110510650499207)) (node (lf 96218744414351) (lf 954846693550620696) (lf 96218744414351) (lf 96218744414351)) (node (lf 114912724066449) (lf 918833291573428276) (lf 114912724066449) (lf 114912724066449)) (node (lf 7449944145) (lf 9002677715489687502856) (lf 7449944145) (lf 7449944145))) (node (node (lf 936828446616682632) (lf 900827138058944536) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 31339772813337) (lf 1135017066924834888) (lf 31339772813337) (lf 31339772813337)) (node (lf 1843413) (lf 9371765743541136310324) (lf 1843413) (lf 1843413)) (node (lf 2023669) (lf 6789077440436839301140) (lf 2023669) (lf 2023669))) (node (node (lf 12282159239) (lf 11678351523) (lf 12282159239) (lf 12282159239)) (node (lf 680003) (lf 8264961083723387158552) (lf 680003) (lf 680003)) (node (lf 1585320401457348688) (lf 1130494775330652172) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3211529) (lf 1107975676205760544) (lf 3211529) (lf 3211529)))) (node (node (node (lf 872488965) (lf 3473751) (lf 8707800059272789360708) (lf 872488965)) (node (lf 10847144912192639614982) (lf 1144024269602144328) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 100344827939107644646129676) (lf 100067236446262) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1621353597059760200) (lf 1130534361507938372) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 1006739467) (lf 11275624592) (lf 1006739467) (lf 1006739467)) (node (lf 16308953267) (lf 1144000076923781148) (lf 16308953267) (lf 16308953267)) (node (lf 16309182611) (lf 1135019267827138636) (lf 16309182611) (lf 16309182611)) (node (lf 9224480056519836713138) (lf 1107960283042938888) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 29139004465171) (lf 1144003925751349272) (lf 29139004465171) (lf 29139004465171)) (node (lf 499763) (lf 1144052853481914492) (lf 499763) (lf 499763)) (node (lf 104576584825608356753915930) (lf 9372080995515052818484) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1153056760913526968) (lf 8781478922788425629716) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 10330428900450345598984) (lf 138550009159804) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 7822338331541218279556) (lf 9372080980121890029592) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 942147) (lf 137998641659924) (lf 942147) (lf 942147)) (node (lf 3375389) (lf 1044942872669356064) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13221601413) (lf 3162467) (lf 9003056051943247773766) (lf 13221601413)) (node (lf 101716168335497) (lf 1008922871206674499) (lf 101716168335497) (lf 101716168335497)) (node (lf 8707854109071898132676) (lf 963870387090407478) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 68726792478797) (lf 1071971067906097179) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 95118293049483) (lf 112159850332195) (lf 95118293049483) (lf 95118293049483)) (node (lf 103916265447589) (lf 112161729937484) (lf 103916265447589) (lf 103916265447589)) (node (lf 16443416725) (lf 1135006073821823028) (lf 16443416725) (lf 16443416725)) (node (lf 16980549845) (lf 8560226073697495678984) (lf 16980549845) (lf 16980549845))) (node (node (lf 117110136283283) (lf 900827138327379996) (lf 117110136283283) (lf 117110136283283)) (node (lf 2056363) (lf 819747501359153176) (lf 2056363) (lf 2056363)) (node (lf 6510321693) (lf 9371954905720602493000) (lf 6510321693) (lf 6510321693)) (node (lf 9445872513899808129212) (lf 8707908119275567382548) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 85837127663781805736280084) (lf 123158389964896) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 44535120453701) (lf 1008900885000749084) (lf 44535120453701) (lf 44535120453701)) (node (lf 1990819) (lf 140754333909014) (lf 1990819) (lf 1990819)) (node (lf 3326247) (lf 1062977062656868384) (lf 3326247) (lf 3326247)))) (node (node (node (lf 10134560903) (lf 3309941) (lf 1153052362060709992) (lf 10134560903)) (node (lf 11611234443) (lf 1135030262339436640) (lf 11611234443) (lf 11611234443)) (node (lf 12322920488879407054918) (lf 1008923975550238806) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 1135037413527748780) (lf 1130537662861443182) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 7527046286980775231620) (lf 734172511369134104) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 65424633159703) (lf 900818891184865332) (lf 65424633159703) (lf 65424633159703)) (node (lf 16577650887) (lf 1135019267961356364) (lf 16577650887) (lf 16577650887)) (node (lf 13798700558169410289718) (lf 1107962482066194444) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 1237015) (lf 1144021518205829148) (lf 1237015) (lf 1237015)) (node (lf 1564735) (lf 819750799894036504) (lf 1564735) (lf 1564735)) (node (lf 16980353181) (lf 1130494775062216712) (lf 16980353181) (lf 16980353181)) (node (lf 17249067233) (lf 8560172038198548529174) (lf 17249067233) (lf 17249067233))) (node (node (lf 2214830105) (lf 963877534721294388) (lf 2214830105) (lf 2214830105)) (node (lf 128107132035271) (lf 9297969746852769595420) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638241445) (lf 138005219033120) (lf 15638241445) (lf 15638241445)) (node (lf 3506497) (lf 9076861023945032040484) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1597573) (lf 3440975) (lf 8781695115361749106744) (lf 1597573)) (node (lf 125906229469349) (lf 1135007169977540662) (lf 125906229469349) (lf 125906229469349)) (node (lf 13758980235) (lf 9298122869240100470812) (lf 13758980235) (lf 13758980235)) (node (lf 15638257863) (lf 1130517868027969592) (lf 15638257863) (lf 15638257863))) (node (node (lf 110510650499205) (lf 3473791) (lf 110510650499205) (lf 110510650499205)) (node (lf 855780147877691534) (lf 1143997877900525592) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1008921229187940496) (lf 1135006073687605300) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 893033) (lf 7231799291609604079624) (lf 893033) (lf 893033))) (node (node (lf 114358941221000) (lf 954846689523949592) (lf 114358941221000) (lf 114358941221000)) (node (lf 101717107974313) (lf 1008918476381487180) (lf 101717107974313) (lf 101717107974313)) (node (lf 1843401) (lf 9371846808334429126708) (lf 1843401) (lf 1843401)) (node (lf 2023657) (lf 882786895388737556) (lf 2023657) (lf 2023657))) (node (node (lf 1253401) (lf 107214464712756) (lf 1253401) (lf 1253401)) (node (lf 1728707) (lf 8265042148516679974936) (lf 1728707) (lf 1728707)) (node (lf 1585320401457250336) (lf 1130533258238197772) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3195149) (lf 936839987327189024) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1409392645) (lf 3440987) (lf 9076861041537218084932) (lf 1409392645)) (node (lf 100616656707719) (lf 963882483530252364) (lf 100616656707719) (lf 100616656707719)) (node (lf 130305886871749) (lf 138550143418492) (lf 130305886871749) (lf 130305886871749)) (node (lf 15638012073) (lf 1130517868967493702) (lf 15638012073) (lf 15638012073))) (node (node (lf 11476787339) (lf 13087637648) (lf 11476787339) (lf 11476787339)) (node (lf 31339638579221) (lf 100066833596470) (lf 31339638579221) (lf 31339638579221)) (node (lf 46734814781461) (lf 1008923975818674262) (lf 46734814781461) (lf 46734814781461)) (node (lf 68727329300565) (lf 7674674271766769500168) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 46731190542357) (lf 107213659275292) (lf 46731190542357) (lf 46731190542357)) (node (lf 516123) (lf 6641530511643681980440) (lf 516123) (lf 516123)) (node (lf 2056413) (lf 7822338321638029361206) (lf 2056413) (lf 2056413)) (node (lf 2072827) (lf 8560172037099036901396) (lf 2072827) (lf 2072827))) (node (node (lf 101715094462601) (lf 139649520484419) (lf 101715094462601) (lf 101715094462601)) (node (lf 1630279) (lf 900812294920405020) (lf 1630279) (lf 1630279)) (node (lf 1925349) (lf 1130512368053829652) (lf 1925349) (lf 1925349)) (node (lf 3522845) (lf 140750642249760) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1105927) (lf 3178857) (lf 1153051260267364422) (lf 1105927)) (node (lf 128105521160357) (lf 1135023667417153620) (lf 128105521160357) (lf 128105521160357)) (node (lf 8707854107422429315212) (lf 954873083440300104) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104127639757) (lf 140754334384208) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 95117487743109) (lf 116557896908867) (lf 95117487743109) (lf 95117487743109)) (node (lf 134702859460773) (lf 138550009004156) (lf 134702859460773) (lf 134702859460773)) (node (lf 65426781003847) (lf 963870387493060662) (lf 65426781003847) (lf 65426781003847)) (node (lf 16443416757) (lf 1153049057083326472) (lf 16443416757) (lf 16443416757))) (node (node (lf 99516071190661) (lf 954870333855924252) (lf 99516071190661) (lf 99516071190661)) (node (lf 499741) (lf 1134999475275661336) (lf 499741) (lf 499741)) (node (lf 8389369933) (lf 9298122895628379537484) (lf 8389369933) (lf 8389369933)) (node (lf 14093884496544902398014) (lf 1153055654958497812) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 103364630315148) (lf 138551552753788) (lf 103364630315148) (lf 103364630315148)) (node (lf 44535120453641) (lf 819750800162471964) (lf 44535120453641) (lf 44535120453641)) (node (lf 7852597349) (lf 107756703186971) (lf 7852597349) (lf 7852597349)) (node (lf 3359031) (lf 1099008059235991584) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11208351879) (lf 3277175) (lf 1153056760375722092) (lf 11208351879)) (node (lf 8633859947400709554314) (lf 1144037463741677664) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12322920488879004368910) (lf 1144052855092527228) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 8523735143) (lf 1130538762775740532) (lf 8523735143) (lf 8523735143))) (node (node (lf 96216999387275) (lf 94568939978776) (lf 96216999387275) (lf 96216999387275)) (node (lf 105015777091751) (lf 1008905282241953844) (lf 105015777091751) (lf 105015777091751)) (node (lf 122609976533143) (lf 1144030865262624852) (lf 122609976533143) (lf 122609976533143)) (node (lf 17114783975) (lf 1153049057351761932) (lf 17114783975) (lf 17114783975))) (node (node (lf 84023517546404981246148614) (lf 100066833752118) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12819292335) (lf 963865987970154520) (lf 12819292335) (lf 12819292335)) (node (lf 794719) (lf 891787497707888648) (lf 794719) (lf 794719)) (node (lf 3195139) (lf 1153030366324899862) (lf 3195139) (lf 3195139))) (node (node (lf 303139) (lf 1135006073083625524) (lf 303139) (lf 303139)) (node (lf 128106595147913) (lf 7822239228152575868956) (lf 128106595147913) (lf 128106595147913)) (node (lf 16443547845) (lf 1130537657895387172) (lf 16443547845) (lf 16443547845)) (node (lf 3195205) (lf 1153052357631524902) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1597575) (lf 3293523) (lf 7674737355146901635140) (lf 1597575)) (node (lf 125906229436549) (lf 918844288233209928) (lf 125906229436549) (lf 125906229436549)) (node (lf 59928551710733) (lf 9372080982320913285148) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040911015) (lf 1130537659237564472) (lf 16040911015) (lf 16040911015))) (node (node (lf 110512261177481) (lf 112163272884259) (lf 110512261177481) (lf 110512261177481)) (node (lf 1071961176664227982) (lf 810733704497758236) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1008921229187940496) (lf 963870387358842934) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 7986913395) (lf 1153003977105915912) (lf 7986913395) (lf 7986913395))) (node (node (lf 10134659219) (lf 963877532842246168) (lf 10134659219) (lf 10134659219)) (node (lf 12416639145) (lf 1008922874427998292) (lf 12416639145) (lf 12416639145)) (node (lf 1008923978503880856) (lf 9298077846437966217268) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 17248985273) (lf 1062930883167911956) (lf 17248985273) (lf 17248985273))) (node (node (lf 18143619768329) (lf 112161729380419) (lf 18143619768329) (lf 18143619768329)) (node (lf 46734412128261) (lf 9371864807339775852568) (lf 46734412128261) (lf 46734412128261)) (node (lf 15101305041) (lf 140754333827084) (lf 15101305041) (lf 15101305041)) (node (lf 3162383) (lf 882806686598234144) (lf 3162383) (lf 3162383)))) (node (node (node (lf 4630683653) (lf 3318163) (lf 8560226107782356140102) (lf 4630683653)) (node (lf 127005875364007) (lf 1135019267223158860) (lf 127005875364007) (lf 127005875364007)) (node (lf 130306155323589) (lf 918833291304992820) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040960235) (lf 1130534361642156102) (lf 16040960235) (lf 16040960235))) (node (node (lf 42333143932939) (lf 98965710725172) (lf 42333143932939) (lf 42333143932939)) (node (lf 64324987297813) (lf 117659019640918) (lf 64324987297813) (lf 64324987297813)) (node (lf 12544200348022960848916) (lf 1144037462198173792) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 13724936101522781667380) (lf 8707745983091911983112) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 83418980840616371656237074) (lf 95667981148188) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 1548467) (lf 7822122132363240767512) (lf 1548467) (lf 1548467)) (node (lf 1728715) (lf 9298113876334496874550) (lf 1728715) (lf 1728715)) (node (lf 2072701) (lf 8560181044298291658772) (lf 2072701) (lf 2072701))) (node (node (lf 10268876937) (lf 100067236405302) (lf 10268876937) (lf 10268876937)) (node (lf 98531217821732469624815622) (lf 1134999475544096796) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1925351) (lf 1130534358286712852) (lf 1925351) (lf 1925351)) (node (lf 3260709) (lf 1107994367903711264) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4764803079) (lf 3285391) (lf 1153049061915164752) (lf 4764803079)) (node (lf 1044936279962468516) (lf 1008923970718318659) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 7449747527) (lf 1144024267790205000) (lf 7449747527) (lf 7449747527)) (node (lf 139104127590573) (lf 1130538761970434152) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 112711552868493) (lf 123156242235488) (lf 112711552868493) (lf 112711552868493)) (node (lf 9002857885867424759956) (lf 109962840899656) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12618104422856248672326) (lf 918844286823923784) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 134705544077493) (lf 7305577262904345001996) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 117110136348821) (lf 1008895937198424092) (lf 117110136348821) (lf 117110136348821)) (node (lf 8389107741) (lf 819749700382408728) (lf 8389107741) (lf 8389107741)) (node (lf 15101305037) (lf 9371909876321398472788) (lf 15101305037) (lf 15101305037)) (node (lf 141304358887647) (lf 891795194289324054) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 990895282651824268) (lf 819754092724666420) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 57729259970569) (lf 963865988238589980) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315693637) (lf 114357464334368) (lf 7315693637) (lf 7315693637)) (node (lf 3211577) (lf 140753461166112) (lf 3211577) (lf 3211577)))) (node (node (node (lf 13356032135) (lf 3219847) (lf 13356032135) (lf 13356032135)) (node (lf 130304812884133) (lf 702645114417414168) (lf 130304812884133) (lf 130304812884133)) (node (lf 663629) (lf 112161864384588) (lf 663629) (lf 663629)) (node (lf 1144045712696983726) (lf 666607513789169672) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 11745222795) (lf 95668451606552) (lf 11745222795) (lf 11745222795)) (node (lf 7010591510958326464662) (lf 918834389206007862) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14430150857) (lf 1135030263077634144) (lf 14430150857) (lf 14430150857)) (node (lf 16577781943) (lf 891790796242812942) (lf 16577781943) (lf 16577781943))) (node (node (lf 118207768879251) (lf 112163273637964) (lf 118207768879251) (lf 118207768879251)) (node (lf 17114325167) (lf 6715425574329711493144) (lf 17114325167) (lf 17114325167)) (node (lf 1040479) (lf 1130533257969762312) (lf 1040479) (lf 1040479)) (node (lf 3350935) (lf 8707908120375079010326) (lf 3350935) (lf 3350935))) (node (node (lf 1368227) (lf 1144013269854871604) (lf 1368227) (lf 1368227)) (node (lf 15638012101) (lf 9371765730346996776988) (lf 15638012101) (lf 15638012101)) (node (lf 1892455) (lf 1130511269750145062) (lf 1892455) (lf 1892455)) (node (lf 3342661) (lf 9002893914660080746552) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 548871) (lf 3457353) (lf 9076689898154307928120) (lf 548871)) (node (lf 1315106070263537698) (lf 954863182198366262) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 128107132035209) (lf 8265060165114212745244) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449927751) (lf 1130534359494672422) (lf 7449927751) (lf 7449927751))) (node (node (lf 1188989885655097350) (lf 3473789) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 1062952877763674252) (lf 819738704729260056) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 5436448841) (lf 139649655079038) (lf 5436448841) (lf 5436448841)) (node (lf 7449976937) (lf 7674512142180183867400) (lf 7449976937) (lf 7449976937))) (node (node (lf 114908697059465) (lf 878300893584719896) (lf 114908697059465) (lf 114908697059465)) (node (lf 9076653868811560468630) (lf 1144014370574942262) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1761481) (lf 7822239241346715402292) (lf 1761481) (lf 1761481)) (node (lf 9372058511608756486326) (lf 1153049057485979662) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 118209782161559) (lf 138549740724348) (lf 118209782161559) (lf 118209782161559)) (node (lf 565315) (lf 9371756720948718764056) (lf 565315) (lf 565315)) (node (lf 1827031) (lf 1130481581190922252) (lf 1827031) (lf 1827031)) (node (lf 3547567) (lf 891802890870751264) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597587) (lf 3359063) (lf 9076689904751377694788) (lf 1597587)) (node (lf 1368103) (lf 1008916280780783688) (lf 1368103) (lf 1368103)) (node (lf 100344827939109294114947140) (lf 123156846411872) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1908841) (lf 1130517868833275972) (lf 1908841) (lf 1908841))) (node (node (lf 7379454317793297612932) (lf 89620667826204) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 12148170899) (lf 963856091828633628) (lf 12148170899) (lf 12148170899)) (node (lf 14295916691) (lf 954875282731991116) (lf 14295916691) (lf 14295916691)) (node (lf 16443662515) (lf 1044909887320227848) (lf 16443662515) (lf 16443662515))) (node (node (lf 945853788350218387) (lf 1134990677303123992) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 12416524441) (lf 1144031962760986710) (lf 12416524441) (lf 12416524441)) (node (lf 778323) (lf 9298122882434240004148) (lf 778323) (lf 778323)) (node (lf 17248886969) (lf 7305739396888977145876) (lf 17248886969) (lf 17248886969))) (node (node (lf 31337759285257) (lf 123156846370912) (lf 31337759285257) (lf 31337759285257)) (node (lf 125908377247941) (lf 9371909843336049639448) (lf 125908377247941) (lf 125908377247941)) (node (lf 827459) (lf 1130534357884059662) (lf 827459) (lf 827459)) (node (lf 3162391) (lf 140749836845088) (lf 3162391) (lf 3162391)))) (node (node (node (lf 13221568645) (lf 3490145) (lf 1153035867104346182) (lf 13221568645)) (node (lf 101716168335525) (lf 963886874261880899) (lf 101716168335525) (lf 101716168335525)) (node (lf 130306960629957) (lf 900819992307105846) (lf 130306960629957) (lf 130306960629957)) (node (lf 9224444023324234301610) (lf 1130531063778312272) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 86321394720907) (lf 109962102702152) (lf 86321394720907) (lf 86321394720907)) (node (lf 99517816152213) (lf 98967590404148) (lf 99517816152213) (lf 99517816152213)) (node (lf 14832803989) (lf 954862088726675508) (lf 14832803989) (lf 14832803989)) (node (lf 16443662517) (lf 9002902895471056437256) (lf 16443662517) (lf 16443662517))) (node (node (lf 117108257235091) (lf 819740898585133084) (lf 117108257235091) (lf 117108257235091)) (node (lf 2056383) (lf 94569275523096) (lf 2056383) (lf 2056383)) (node (lf 6510321749) (lf 9372080996614564446262) (lf 6510321749) (lf 6510321749)) (node (lf 9445872513900345131228) (lf 8707800032884510294036) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1286173) (lf 116561320198228) (lf 1286173) (lf 1286173)) (node (lf 8486466154191170060422) (lf 918828892453175324) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1925315) (lf 1130517865746268182) (lf 1925315) (lf 1925315)) (node (lf 3227943) (lf 1098992666072973344) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4764917767) (lf 3195253) (lf 1153052360450097232) (lf 4764917767)) (node (lf 1400875) (lf 1144031964036055126) (lf 1400875) (lf 1400875)) (node (lf 7449862215) (lf 1144026466813460556) (lf 7449862215) (lf 7449862215)) (node (lf 1067481769849749676) (lf 1108015258960576620) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 6346382602072256233604) (lf 138551552508028) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 31339772698647) (lf 138550143221884) (lf 31339772698647) (lf 31339772698647)) (node (lf 14430134471) (lf 954875282866208844) (lf 14430134471) (lf 14430134471)) (node (lf 69826975031351) (lf 936825693675978764) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 7822230218758660702340) (lf 1135014318951071772) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16980091053) (lf 1135001674298916888) (lf 16980091053) (lf 16980091053)) (node (lf 14832803997) (lf 138005084799003) (lf 14832803997) (lf 14832803997)) (node (lf 9408965512754617893054) (lf 1107967979624333334) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 14899724438) (lf 954870335466537012) (lf 14899724438) (lf 14899724438)) (node (lf 128106595147973) (lf 7379508363183486566428) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906709733) (lf 138004682096672) (lf 15906709733) (lf 15906709733)) (node (lf 3375425) (lf 8560181053094384680996) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1138821) (lf 3490125) (lf 8781587028970692018232) (lf 1138821)) (node (lf 95119098552453) (lf 1008906378532118582) (lf 95119098552453) (lf 95119098552453)) (node (lf 630859) (lf 9298113862040845713436) (lf 630859) (lf 630859)) (node (lf 6912794663) (lf 1130511270958104632) (lf 6912794663) (lf 6912794663))) (node (node (lf 110512261111943) (lf 3383707) (lf 110512261111943) (lf 110512261111943)) (node (lf 131403384971407) (lf 963853892805378072) (lf 131403384971407) (lf 131403384971407)) (node (lf 123709085556881) (lf 954862088592457780) (lf 123709085556881) (lf 123709085556881)) (node (lf 909417) (lf 1153002877594271752) (lf 909417) (lf 909417))) (node (node (lf 936828446616682632) (lf 918817891968114712) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 3825655833) (lf 1144024266179592264) (lf 3825655833) (lf 3825655833)) (node (lf 15101239449) (lf 7822320306140008218676) (lf 15101239449) (lf 15101239449)) (node (lf 17249001705) (lf 8707538824106122330132) (lf 17249001705) (lf 17249001705))) (node (node (lf 14429642887) (lf 11678351427) (lf 14429642887) (lf 14429642887)) (node (lf 1614019) (lf 9297978751853001097240) (lf 1614019) (lf 1614019)) (node (lf 12986944728738600452128) (lf 1130504670935449612) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3293449) (lf 140748494503968) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1409359877) (lf 3490135) (lf 1153035866970128452) (lf 1409359877)) (node (lf 100617059377319) (lf 954875276826345539) (lf 100617059377319) (lf 100617059377319)) (node (lf 114912724082885) (lf 109962841096264) (lf 114912724082885) (lf 114912724082885)) (node (lf 15638257865) (lf 1130537660042870852) (lf 15638257865) (lf 15638257865))) (node (node (lf 2885787659) (lf 13087604880) (lf 2885787659) (lf 2885787659)) (node (lf 16308920467) (lf 11544101008) (lf 16308920467) (lf 16308920467)) (node (lf 8929188018558074372242) (lf 1144026467081896012) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2007157) (lf 140746615422984) (lf 2007157) (lf 2007157))) (node (node (lf 46731190509587) (lf 1143997876692082712) (lf 46731190509587) (lf 46731190509587)) (node (lf 499739) (lf 756690509505986584) (lf 499739) (lf 499739)) (node (lf 1827037) (lf 7896107283534492270646) (lf 1827037) (lf 1827037)) (node (lf 2056315) (lf 9002839851673342902292) (lf 2056315) (lf 2056315))) (node (node (lf 84122774184073) (lf 138550008840259) (lf 84122774184073) (lf 84122774184073)) (node (lf 8412634141899923931268) (lf 94569275555868) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 548899) (lf 1130493676355878932) (lf 548899) (lf 548899)) (node (lf 3391773) (lf 1062957271447273504) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11074183301) (lf 3260771) (lf 9076843028238220197958) (lf 11074183301)) (node (lf 128105521160359) (lf 1008922877850550356) (lf 128105521160359) (lf 128105521160359)) (node (lf 8117504253868195217548) (lf 1135007172930797622) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8389501029) (lf 1130534362313244752) (lf 8389501029) (lf 8389501029))) (node (node (lf 112710479093899) (lf 112159850332227) (lf 112710479093899) (lf 112710479093899)) (node (lf 101716973625493) (lf 116559776448596) (lf 101716973625493) (lf 101716973625493)) (node (lf 134704470204565) (lf 1144013273076580404) (lf 134704470204565) (lf 134704470204565)) (node (lf 16980549813) (lf 8707800026287440527368) (lf 16980549813) (lf 16980549813))) (node (node (lf 86321931657349) (lf 918820090991370268) (lf 86321931657349) (lf 86321931657349)) (node (lf 1126004373065187498) (lf 900812294651969560) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 6241820749) (lf 7896161338824648720460) (lf 6241820749) (lf 6241820749)) (node (lf 9335178535360133824700) (lf 9003056024455457079316) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 85837127663781805736280076) (lf 138550143057955) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 57729259987013) (lf 1135001674567352348) (lf 57729259987013) (lf 57729259987013)) (node (lf 8929278100447367282850) (lf 137999715434528) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3309867) (lf 1071984262045827104) (lf 3309867) (lf 3309867)))) (node (node (node (lf 11208302727) (lf 3342709) (lf 9076870070726705397868) (lf 11208302727)) (node (lf 15772000427) (lf 1135030259721961539) (lf 15772000427) (lf 15772000427)) (node (lf 12322848423588385046542) (lf 1144031964371599446) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 1957999) (lf 1130538762373087342) (lf 1957999) (lf 1957999))) (node (node (lf 1171471) (lf 702645109250031640) (lf 1171471) (lf 1171471)) (node (lf 93694038668630720082395158) (lf 918833289694380084) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14430036119) (lf 1144026467216113740) (lf 14430036119) (lf 14430036119)) (node (lf 17114783987) (lf 1153029266142167052) (lf 17114783987) (lf 17114783987))) (node (node (lf 47832447000599) (lf 11544101027) (lf 47832447000599) (lf 47832447000599)) (node (lf 516151) (lf 900815593186852888) (lf 516151) (lf 516151)) (node (lf 9298167940976408625308) (lf 1130504670667014152) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 17249050849) (lf 8707745990788493377558) (lf 17249050849) (lf 17249050849))) (node (node (lf 53328528777241) (lf 1008905283517022260) (lf 53328528777241) (lf 53328528777241)) (node (lf 114912455614601) (lf 9371756723147742019612) (lf 114912455614601) (lf 114912455614601)) (node (lf 16443613413) (lf 17181925408) (lf 16443613413) (lf 16443613413)) (node (lf 3522881) (lf 8707800042780114944038) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1138823) (lf 3457359) (lf 8781713129760258621496) (lf 1138823)) (node (lf 99517413499013) (lf 1135014320695902262) (lf 99517413499013) (lf 99517413499013)) (node (lf 1053954476615417994) (lf 9371909845535072895004) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15638257831) (lf 1130531062167699512) (lf 15638257831) (lf 15638257831))) (node (node (lf 92919001325701) (lf 3506559) (lf 92919001325701) (lf 92919001325701)) (node (lf 1071961176664260774) (lf 92369446895644) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 114912656949392) (lf 1144013272942362676) (lf 114912656949392) (lf 114912656949392)) (node (lf 893009) (lf 7674521149379438624776) (lf 893009) (lf 893009))) (node (node (lf 1204243) (lf 954870333587488792) (lf 1204243) (lf 1204243)) (node (lf 101717107974297) (lf 1135019265948090444) (lf 101717107974297) (lf 101717107974297)) (node (lf 15101141145) (lf 7822338320538517733428) (lf 15101141145) (lf 15101141145)) (node (lf 2023609) (lf 891794094777696276) (lf 2023609) (lf 2023609))) (node (node (lf 18143619768341) (lf 100067102187574) (lf 18143619768341) (lf 18143619768341)) (node (lf 1613893) (lf 7822338305145354944536) (lf 1613893) (lf 1613893)) (node (lf 1585320401323032608) (lf 1130534357749841932) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3244301) (lf 1044926379994693664) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2483134469) (lf 3473755) (lf 1153051260133146692) (lf 2483134469)) (node (lf 127005875314855) (lf 1008918477656555596) (lf 127005875314855) (lf 127005875314855)) (node (lf 112713566560397) (lf 139649655046270) (lf 112713566560397) (lf 112713566560397)) (node (lf 1049465172316979368) (lf 1044943972181000219) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 13624270987) (lf 11678277776) (lf 13624270987) (lf 13624270987)) (node (lf 31339638464533) (lf 109962438246472) (lf 31339638464533) (lf 31339638464533)) (node (lf 64327135158293) (lf 1135024765385277526) (lf 64327135158293) (lf 64327135158293)) (node (lf 68727329300533) (lf 8560117987306438590472) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 46732801155093) (lf 94568940011548) (lf 46732801155093) (lf 46732801155093)) (node (lf 1007679) (lf 6715317487938654404632) (lf 1007679) (lf 1007679)) (node (lf 1827027) (lf 7896125297933001785398) (lf 1827027) (lf 1827027)) (node (lf 2089211) (lf 9002893894868871446548) (lf 2089211) (lf 2089211))) (node (node (lf 10268893321) (lf 139651064365182) (lf 10268893321) (lf 10268893321)) (node (lf 5839069255) (lf 918826693429919772) (lf 5839069255) (lf 5839069255)) (node (lf 1990885) (lf 1130517865612050452) (lf 1990885) (lf 1990885)) (node (lf 3178789) (lf 936857579513495584) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1006706695) (lf 3211625) (lf 1153052359779008582) (lf 1006706695)) (node (lf 128104447385737) (lf 1144030864524427348) (lf 128104447385737) (lf 128104447385737)) (node (lf 8707854109071898083468) (lf 963880282695057480) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104127639725) (lf 1130533264412213352) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 112709673787525) (lf 116561319952468) (lf 112709673787525) (lf 112709673787525)) (node (lf 134702322458773) (lf 139649520631934) (lf 134702322458773) (lf 134702322458773)) (node (lf 47834326425623) (lf 1008906383766847542) (lf 47834326425623) (lf 47834326425623)) (node (lf 139104664461525) (lf 9076861008551869251592) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 117110136316053) (lf 963859940924637212) (lf 117110136316053) (lf 117110136316053)) (node (lf 1024061) (lf 1144006674530418712) (lf 1024061) (lf 1024061)) (node (lf 6241755165) (lf 9371909871923351961676) (lf 6241755165) (lf 6241755165)) (node (lf 14093884496544365527102) (lf 738672804677025814) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 120956816359564) (lf 139649654702147) (lf 120956816359564) (lf 120956816359564)) (node (lf 57729259986953) (lf 900815593455288348) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047258181) (lf 138001863180320) (lf 7047258181) (lf 7047258181)) (node (lf 3424567) (lf 1108015258624950304) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13355835527) (lf 3342711) (lf 1153056760509939822) (lf 13355835527)) (node (lf 95119232770189) (lf 1144052854756982908) (lf 95119232770189) (lf 95119232770189)) (node (lf 1712209) (lf 98967724851252) (lf 1712209) (lf 1712209)) (node (lf 140203773485231) (lf 140754334679156) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 9731956871) (lf 94568201084952) (lf 9731956871) (lf 9731956871)) (node (lf 101717107859607) (lf 1135006071808557108) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804116066455) (lf 1008923975952891990) (lf 135804116066455) (lf 135804116066455)) (node (lf 17114783959) (lf 9076861010750892507148) (lf 17114783959) (lf 17114783959))) (node (node (lf 10256777044238889312262) (lf 109962438402120) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 1564855) (lf 1008901984243941400) (lf 1564855) (lf 1564855)) (node (lf 8523620447) (lf 1130512367248523272) (lf 8523620447) (lf 8523620447)) (node (lf 3219847) (lf 8560226081394077073430) (lf 3219847) (lf 3219847))) (node (node (lf 319523) (lf 1135006070465912884) (lf 319523) (lf 319523)) (node (lf 14027399365) (lf 7896026204447548293148) (lf 14027399365) (lf 14027399365)) (node (lf 16443547813) (lf 1130538757407031332) (lf 16443547813) (lf 16443547813)) (node (lf 3227973) (lf 7305793459875714990136) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1204363) (lf 3375445) (lf 8560181070686570725444) (lf 1204363)) (node (lf 6641602578041397330052) (lf 954873077803057219) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 59928820162629) (lf 98967590600756) (lf 59928820162629) (lf 59928820162629)) (node (lf 16577781959) (lf 140754334187576) (lf 16577781959) (lf 16577781959))) (node (node (lf 110512261243017) (lf 123158389325859) (lf 110512261243017) (lf 110512261243017)) (node (lf 8781505959233624260750) (lf 819740903752515612) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5839167571) (lf 1008906383632629814) (lf 5839167571) (lf 5839167571)) (node (lf 7852679251) (lf 828737101985218568) (lf 7852679251) (lf 7852679251))) (node (node (lf 12013707411) (lf 1008895936929988632) (lf 12013707411) (lf 12013707411)) (node (lf 12416639129) (lf 1135023663994601556) (lf 12416639129) (lf 12416639129)) (node (lf 778333) (lf 9371864822732938641460) (lf 778333) (lf 778333)) (node (lf 2007273) (lf 1098959680723746836) (lf 2007273) (lf 2007273))) (node (node (lf 31338296188951) (lf 116559776604244) (lf 31338296188951) (lf 31338296188951)) (node (lf 97926681079912863791333380) (lf 9298113859841822457880) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 17248821469) (lf 137998239006734) (lf 17248821469) (lf 17248821469)) (node (lf 3211535) (lf 891813885987192864) (lf 3211535) (lf 3211535)))) (node (node (node (lf 4630814725) (lf 3375457) (lf 8707800060372300988486) (lf 4630814725)) (node (lf 6715398561535624495238) (lf 1135019264605519939) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 114912724033677) (lf 954862088324022324) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906726091) (lf 1130537660177088582) (lf 15906726091) (lf 15906726091))) (node (node (lf 1206980094170578948) (lf 107214464483380) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 93089501971846011145191444) (lf 123156577779808) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 12544308438262509879316) (lf 1144052855360962684) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 13724904574675183108148) (lf 1153029265873731592) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 83418980840614172431630340) (lf 107214061928476) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1548459) (lf 7895909108658213191704) (lf 1548459) (lf 1548459)) (node (lf 2056403) (lf 9371900852629469298742) (lf 2056403) (lf 2056403)) (node (lf 14020088513050675347548) (lf 9002902902068126203924) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 12416393365) (lf 107214598946870) (lf 12416393365) (lf 12416393365)) (node (lf 127008023044231) (lf 1144006674798854172) (lf 127008023044231) (lf 127008023044231)) (node (lf 1990887) (lf 1130537656821645332) (lf 1990887) (lf 1990887)) (node (lf 3309861) (lf 140750776483872) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1543626759) (lf 3408241) (lf 8781713142954398154832) (lf 1543626759)) (node (lf 1044928033423917192) (lf 1008923977362178134) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 5436399631) (lf 954875282463555660) (lf 5436399631) (lf 5436399631)) (node (lf 130307497500845) (lf 140754334580840) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 95118293049477) (lf 123154966773827) (lf 95118293049477) (lf 95118293049477)) (node (lf 9002839869819446395028) (lf 112161864155212) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12617996332616565440534) (lf 954873083842953288) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 9298262528114529304756) (lf 1153002877862707212) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 117110136283269) (lf 1008892084880957468) (lf 117110136283269) (lf 117110136283269)) (node (lf 12685058221) (lf 918828892184739864) (lf 12685058221) (lf 12685058221)) (node (lf 16980386013) (lf 9372081013107238862932) (lf 16980386013) (lf 16980386013)) (node (lf 9445881521099734106334) (lf 936831191234117654) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 12819030159) (lf 878301994975412276) (lf 12819030159) (lf 12819030159)) (node (lf 57729796874249) (lf 1008901984512376860) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315693605) (lf 138002668584992) (lf 7315693605) (lf 7315693605)) (node (lf 3326265) (lf 1108019656671526944) (lf 3326265) (lf 3326265)))) (node (node (node (lf 1122313) (lf 3375485) (lf 1122313) (lf 1122313)) (node (lf 130303739076749) (lf 92369178460184) (lf 130303739076749) (lf 130303739076749)) (node (lf 6510223433) (lf 116559910895700) (lf 6510223433) (lf 6510223433)) (node (lf 131407344877742) (lf 6051198663690790535176) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 11745222791) (lf 107214061895704) (lf 11745222791) (lf 11745222791)) (node (lf 9076653869361651925158) (lf 954863186225037366) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1761493) (lf 1144037462332391520) (lf 1761493) (lf 1761493)) (node (lf 16577650871) (lf 1044913185855111182) (lf 16577650871) (lf 16577650871))) (node (node (lf 10268893319) (lf 116561320149076) (lf 10268893319) (lf 10268893319)) (node (lf 2089151) (lf 7527082313574408159256) (lf 2089151) (lf 2089151)) (node (lf 15101321431) (lf 1130534357481406472) (lf 15101321431) (lf 15101321431)) (node (lf 3416479) (lf 9076861016248450646038) (lf 3416479) (lf 3416479))) (node (node (lf 1400995) (lf 1144021519816441908) (lf 1400995) (lf 1400995)) (node (lf 13490495625) (lf 8265042150715703230492) (lf 13490495625) (lf 13490495625)) (node (lf 7986815079) (lf 1130512369261789222) (lf 7986815079) (lf 7986815079)) (node (lf 3162439) (lf 1153029269094957112) (lf 3162439) (lf 3162439)))))))
set_option maxRecDepth 524288 in
private def p34363 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x46c608c817487e318541c883f1236147061c482ed237247348e08802a3ab112c1d74449889210dc2a147fb8dde173a121c1fd04851dee3bd87faa30b2194438c87b10e102260fb805b010f18348c24001810e000404451d3870e00cc1d051d18c7a19fa0d8c1b12251472e1c791caa2eb09cc1a747f5a2ea1fd28e7c1f70c1a0bb411651cb80a2472a8e6c1f70c1e08b289ac61722693e261c08f88a3970ff41d8517b83ee0684173917b010d47261bf91c78b12079a8e2c85b0c5921ce17382bb0fb621ca8e1c00d003a17d426483b0a38320f43e551bf8ba618b27f4c7291fd145ae1c883e922d5441e03e9106a37b17d4264916c909b0e3c42651bb85da21ca8dcc60b09b60ef28dbd19d00ba216c04291b5907a1e3a8d9c1b700da029a182c61f00e20f1a181c30306860c128d7c041020646428adc1f522b521ce0fb91ae8f4307dc11580f10f8e21cc3d051b189de0f1a8d7c60300ca08b21e0c391078146b60fb811903360b9c11681750f921ea642e87a8a357096420480a8a35301dc1e242e38426057c16fc2e3067a0b7a874c07d21d1469e27683c0a34b0d5c1a98c948ec31be43b051a390f621c437551a19fc23e3c15e8f22a33f04740b0466d803e033c84b46698cda16d4334519d8c0218b28cdc5f90449039e05880e6a333160c0f4500f86ea0bf2806d00b201e1a1c806420983ea00dc104519783ce465608e8166a32702c40805191816203aa857d0af0a8509160fe86210489463e17988930faf21e43eb518d871e17d41d98567099e07628c5c0b101d1462625286ac90cf21f4433518783fe09b4014518585d208b28c1c01b0b9d46061c48069077921ae42e886aa28b06dc8a2517f80a2058a8bec1fd0c3a173a8bdc22d22f31a0c3c55177824a13a425747b981061ee48bac87d0f1945ce3418854a2e30f7c1e98d76a2df387415b8dbe904721e4411516d871e0ffc8b5c047076122062e787390d52150a3bfc8810efe45a642085908e7f152c39f439f870e0e7a8b3c87b0ffd45961748c46a2c707d41044f0d834606740d48f0c8e7f1cc439f46a58e721a928b0c3870bae0f641cf515f8f2e1eea8aec67f04d60d3a352c6a50a85456e15b85d90076082a3edc3130f8621ec3ed51598db61d2a8abc11d02c545560f3915386fe0dec3405151881e1524214514f830645362c381eaa29716241bf8764a1230ddc8485149908e21243f651478a8e16323a6c7350aca1b343a746a38ad21d320b5c7350e961d3435185ef0b9d05960b2801102d502ae1b281d4815302ac00680a8a28b01b4054477780a20eb23bac00b0eee1dd28a1c643082d0f2603d83c8a2831cdc37787630a6e1ab289fc5930eae44f6446883e8f5721e43d543c9872213dc30f83c8a2770df43b351398bd60eaa89bc5ed049618da89ac1fd05ee093c12151338bb208223e0c3910f8143ce14890f30c460e440c883c88ec30de43b05131855a0d3a897c2a505fd44b602881668fbb447c3ee512b90f62152894c11d03251d9e39b8766a2370e4488d5127871e07ec0298028a24b0b2416a834e8f4721f43d1477b8ef621b2891c5f900a60eba890c83d0ff5447e43e87b8a23b0c2c5a5511b89de0fac1e1511987da445e30a91128f8313bc1f583c68efb1df43e0511587220f0a889c3910789444630d8623052d441e1c89106a21f083c014510d8be6199a847c5770e6619c42398757102f423c40b510b8c7a19ea884c737048a18743108766a20f188c1e2510583fa0912881c5610f6544061b2907aa1ff15d42a6846f0b262046408888f107d43f60ad814b005143ee135829aa0f7159c83d50f987220f2287bd0e30b2543d61c88623079143ce0fe8623048943c625184d08f2f21cc3cb50ef911e204209fc13f0ff21e9642e87a4a1db1cd43a650eb90fa1fd2874c6230485439e41f8827911e209a872c7af10811e0e3c18816a1c74224420482f909220ba3c0c78110551f6641788490fb143862b48454a10315ac84050df8fa621e43d850d98ada436286ec26b21651d8639b8760800f001c00085d7073e18b486dc7f510fa215a86cc36903b5435e31e8664a1ab1f4c43c8884a1a7186433d50d184d60a5a867c26b0cbe084414150cd8b7e171433d50cb8b6616d433d50c98f0a2222863c0bb0c9242f2430c78310c14316399857d0ce21d4a861c32d05e5430607081daa17f07fc100834ea1771ccc2be83710ce242ec1c150bd84d60a1a85dd0830ead42e639a83670cc21d3a849c731212542561b79094a16f427c1c150b58fd21ebe44187aea16708341af8280a16303fc0f450af824a079a3e8c8830fa142b61c983950a8542ae24f84bea153127c27050a781c6085c14450a5854a428a600c35706aa3002851c26b06be0d3a850c1c50ab2073284fd0890fd142761b0909b82a2076284cca8903da2a8284bc1db03ae0d840b3509585460bca849c5590e8142460c081e6909b17d41d847ef8f6e1a0e43d87c28d031a042de86828f0f1e1c3f747738ee621342d8508f90c62252846c11d0051422e1098260a113220c440488d911e22323c4c88d112a1e243c1887f102e1d0c843c52308e142161af8282a107223444787e6a10303943d9c36503b51e163c287b2a0ff120c83ec5750b2541ee0a981d8a0f307142a6835503e207322cbc413089916562cb851f0b29) (ReplayFast.packedGroup 6 0x41ca961c0ad0f414b0620287fea57f208c41852bd8bee088a957c03f079e4abc10552bb8b66444a95cc35f21794ade06e845082fb05f4093528b820604249458f08a56b01b40da80a6a56717b411052b18d3241aa957d11f10ae4672949c46125254ab6056803700be072405f87fd8f3a1e4a3bec7fd0efa082a955c43f20c14aa683090350bd621e2950d2a120d54a9e1c08fd6a54b011414252a38ffe41aa950c68f20dd4a7e30b85ed253b090c1208223214a088294dc5f904454a661a28286a52f17e41105295a516414a0b9c2e702e54a4e912906ea52311ac829528f8e4a41d2946c45f1e114a2e22f9060a5130ddc1a75287808e1004052528582a20d842b581d88fff1a648304457807e0e8410584b10ffd1146228853308ad4a0e307806925031a0c11552038bae480c909510585221874882522b823a48aa8a8c29122a1131e1bb8300898b131c26241738232066c0b9527f8b221f3c420527d823a44b293dc621048149e61569188a4ef09cc2e75271837a49c293ac4cf076549ce2de86628f3b1e740785161883e4582938c4b102c549be1bc834ea4db4334383526b8abe1d1a934c7af20f1499e19f81daa1d30194874526590361eb2931c61b21f149861bf925f8b1207a292ec5d70c59496e42a919ca4b3053409352578baa18b2909c039242549562f083a0a4a7132c1d85251808e17ac1d7524f8a72168a926c1e306ee0dec11f524b86ee078a924c2a7024d491e28983b0a48b15ac0eb52438a7a113a920c58303c948fe2ea822ca47b133c426523b80e2445291cc071221148de12886170c6d48d62c481eaa463105405c521780c2483a909c42122c147ee2f883aea3f318cc38a871f0d5a173a8fac6110c6e1db486551e9818e00a28e0c06d036e028a8dcc377233146de2b081d6a2b316043b6855d0b45454630e8240a267188c1e351098c2a0f1a860c54d0b211e263988788a16342b490947a180c21e8284ac3d7236d423e3019216911f0ff48fc488380b647d243ec483211d21ee0fe910890f30e3c918487580ae483a431c05b23f5217602d822a90a701a48e04851871246e2427c06923d121260fa9132908f1cd48ac483d88f645420e6c1c5039920ee2b590c0840f07d4103420583ea0812105c1f50415073e0e281ce83a307140e841cb838a072a1d1c387074520e61859094845307dc11443bd87120ef23f8c37b21611d6639987588eab1ccc3aa47538e661d4a3a0c7310e811d0e39887428eaf1ccc3ab47b58fe21ed23f1c8490fc520664248846901f212440c47e59092203a3efc7e50fbd1e463f287908ef320f43bc400b907a002a401c83d10051e6e41e879a901b218c406480790c6201a3e9c8790fa51f3e44187ce9013220c404481b911e206a3eac88f0fa920de42e88748f2b21f43ca44a190f612822d8c8530b6120d642885b09067213c2d8452d907614b2418c8350a59207641b852c903720c429647e3907214b23e7c8330a59128640d84a08ef3207425043398fc60ce2134c7cf04d1002e3bc800aa467186c1e051ab838246aa8e6c069239946a61c891a8a33707ec8cd51898e7246228bbc39522ed450e1c991428d471cd43514777871e1dda88dc07b223544e61c791388f8301ec3e051378c2e44da356c7390d5909d60ff82748ebf1cdc3af47638e6e1d8a3b2c7370ec909060fe8240882f0e4c20b422583f60892111c1fb044508860fd8220847f07f411f43ad871e0eb21d9c38f0765191e39d86468e971cd43a547498e6a1d223a3c7350e8d0f1e1c883c68563080415844af872a12ba10fc1fb043d1d3e39a874ea1270d7484943af871e0eba1d5c38f075513de30f84f6a26b01e489a514b8e6e452a891c38f224542e62b490b8a46310fc1d7522f86920d1417f522d82f200a2915c0f300510a2e3668770845b180c0fb917304590a16142833f051548a61f4911287870e4426983c2a44f01c4912c61b22250c161f9839109da0c12895c63d0cc51f0e30087c3225646728eac5f123a942961ba90a4a447187433d47ff8566059a3e6c7e50f991f0e0fb83890f861ffc11683bd05ca48862698192a43f0dec0f4521d882a114a90dc04707fe46ca89dc5852275486605b8100a27f15dc89f5217810e45ce8b9862c8cdb15ac33651a78c3e469a90ac8411043220c41052138d4a150c09284aea1eb01f487a521189720e861c383a0a3af07dc11650e983ee180c8eb4fe983fa43a27c4cfe91f1120ae296882b10f220d2874c2f721d1483e301822aa41b02cc2a1520b80ee43e2904c8410b19481e2ea919ca40b00cc3c7c85b107a1e3c0415203a1b646728f8c1bb23e148068bc8080a3ff1f342d887e510a50fc603d83f0898b13142a144f7872201ec27b83c6a35b01948d643c58c2a0e4403883c4a3fb184431b51fb834e0aec8fa51f9808e17ac8b68513014d47de2f084b90d7d47d617487db010d1e7643d879ca3e706f48f8c043014d472e2f591caa3df1f3435f87e510dd472e26591ca8fc3223c3f08338845707dc11551ed8b8a19fa8f5c4b9187d47a617391cca3cf06f402180a2a3cb18d405151e3823205ca8f0c3910c2a0fd41e251df83fa43a28eec6ff0605476e0d780a687630e3c1d851d98ace075a7f2c5b50cfd3e267c48fe48f4f21ec3d351d785ce08b28eac38f009a4752043c1f7010d)) (q (ReplayFast.packedGroup 6 0x11847f98f0900ae1e4c3c587a71fae06740bb82e725811e4e0609035017e3b5c1e8905307ba41ac1f88f7f00663c2402b8792818305cc2308ff3017e3b5c784805701823bdc8e584cb20d647147f6803110ea020c1e583df25561dda43ac78b0d0621d28e2c17300a2132c0608ef71e1217e49519075087e4a52060d2e520d605cc02891c5247a41cc2ea84611fe6180c05f8ed71e1202b402b84cb07620eb42fc84191fda03043e2822a818302fc76b802d0f2a447c06092d70416071c80c82b3037e05928e2c3cb238947b62df91eca38b11847f980bf1dae3c24972906b0c06471496e878aa5cb472c0b9528b809608820b9cf51017e3b5c9459019034e11847f9802f1e12015c040878b0d0608ac78480bf1dae015c2308ff31ea200bc9459019034e02040b98f7f0c1e180c82983f120d505ce3c587a702e54a2e7a8928b25ca41aa610c5f918414b9e27790f8a5cb11847f980bf1dae00bc7848057040a485c3e591b50102020c0cc83df07ae3dfc83090530c361f02967c04f25bd115e2f2845688c3118496746a78d4e0ac2971c5f900a64a72908c5d10bf217dc9089034a5c301e417b8242a593013c2fb82d704451186102861d08c2414c03e87ff07d6444a954c82909b9494e02683aca0eb0f94929446188c240d405f8f0908be41841fb90750b42124c24d843f0215118630080bf1dae0f5c78480571cca399c01985d701061e343c5845f08ca11a4875916720c20e7c1de841908c202ec83a85a10216126227ac4f521f14a9e2ec8208a54717e402983b2a54302cc8a142758c8a09d294fc0bf1dae0f2c1e892c90c6d4a462a18121095d47c61eb919ca38b00b4837c05701053fa61238fe89843014c1d847938f760202390c4eb09ce150a102c2052541181e8da91c488cf02fc9588ed688c3175c94843f989961dda1f6c5e522c5093e2f583f910f108161f6906f017e3b5c734846120a6017412791f107a23bdc81a802d23963d44233878d0f16447c34186091fe601d43c98fed041208142f182b70e41119e8e58f51017e3b5c77b802d25620202127d06f08c2414c30380bf1dae017423390350bd6093c7f9845d045641843e583f9236a21e4041802d1ded093e233903520de118482980bf1dae01741f68e6900ea1e4c127845d20c11e4e0298792849f17ac1fc88791dee02fc76b8fed0062020c3c6911f050a08241028c210bc6093c8399019056e3d4489ac051247921e6026887888cf41bc23090530c0e02fc76b805d07da399473380330106118c233845d0f1a1e2c875911f0d06459c3d38609077a3fcc89a8fed0bca0824948c3a1073e153c24f91e38856203440e513580ea185c05f8ed700ba39a43c9824b009e090c7a882e5226a3dfc0cc91e2a26b44d488cd2a7203121762f182088f27092c94f46098c1208aa230d06f07da4ab4348906087db41bc05f8ed71e120fb4341885d1fe61184235906120a601f488c43ed87da406497080bf1dae015c837878b0f26020c04092e31dee02b49518f5125524a42951d2e31dee0f2c05f8ed725ca40d41e892a320a54b9697085eb00a20ebc20c80c2a5c747c482980bf1dae4a8e1f892a2a5c302fc76b802b006200bc7f68f5125bf09542f692db859e088a1f6c0bf1dae0fb4019802f206a472c7a843ed87da41ba42ec60910b94b5e15c92d687db118423592db07da418296dc0bf1dae015c837846b25b6414c7bf9117034201f40408ff30f16182496ec68310b94b6e235905325b301ec88b52ad8c2a4ab296bc5e304151c8683987212031191e2098646a5ab0a9418047dd8fba0c4a1f6c3ed20a547c605f8ed723e20f440269034a5a702fc76b92d183523f5a964c5eb20694b168bc822aa5831cac80c52b183463f5a956c3ed23514aa605f8ed703320fc47bf5211a42241ca951c7bb1efd4a4e05f8ed70342066480c82cf1ea14a2e3939074a3e302fc76b83cb07aa0f449545193817e3b5c3ddc19d1fad02fe05f8041254e40640e087bb20a601c41f980a30212040c83092931e111eee05f8041254e40640e087bb0c02183c8358ff3081209648b9c06f014d1eee05f92a720321eec835928b23551eee05f8041254e40640e087bb00de01ac7f98f09242e1f1488f869920c2101408480a904a63fb48b983cf206a10fc1d684cb1ea200ec4245173a58a1eec0378ff300d63c248b992168f7702fc02092a720320704960928b01451e860819192817f1e849539019049a3fcc05f8f7f00ca0964835860304a63fb477b8037250221223d0cef7254e40640e087bb20c2101405481071e1202b48f8807100de414c7f9860f0f414a36395906aa3e31eec83092a72032070420280a91fae041c78480bf1efe3bdc8f880a71ea201149568fec8f774a9c80c81c10f764a34053840925614a3677b8047008a40d414292d08f7701c4035928d20a502fe05f840508124a8a05fcef72592486c81a803900da4a9c80c81c123e202a48d98f51008a3fb414285e504121eec3cb92d120c2041c7848fd7015a072405f52d188ee10842288c22a5934a9c80c825304b209347f6906b1fe6176430182090f6e1a0c90b8f090ffe101408392c92236414a967d28f20d54b3638f9072a5971024022825723654b26034806d036e028c01580451fda458c940d2810f6d4b1e277923aa58b175c2ea9035237a) (q (ReplayFast.packedGroup 6 0x1d02972c80509c14b7e2498114a59b035496652dd82ee0c0a969c20d05b14b4644691c4a59b032401452c1841a096a958c2a505b94aae29c8452a53f17c41d852958fc62222949c23505f9495615192548fb31f64179528f86ce1dbc2af874aa51b1d0c3f2c7e5084d49b62078426a4ab1ae47f6c35b1fda1d02923c87f21de11c28c9c365232548f64468756a473129c093521181f20a528e2c6710ead464e2b087fea2f708348a987450505454e10682daa2a3036486c51278d5e0b72892c0d903a944662078470a20b04a416f50f380ea00a23c8c5b70f211e263c48756a1ab2224846c8190b1941ce30c926ca0d7160c8484e6586f63992830c61f0781414e40b846ca06b15f42078fd6a03302ec32482869fe704cc0e64feda1aa0b0a7ebc757102e11c27bfc34905053d460ae81d89e131b3c3a54ef78fc6225a76bc823097539a6366874a9ccf1b9c3aa4e6581f64662427c0fb053520be86591fc900b20bc44b47e58fca2222401c4170a851ffe06c81da8fbb0a043d3c26f0cc51e462e28662899f013c10f4467845e0a5217ac56103b50a4e03d91148413179410442778bda0114110420587ea48e20d8d2d705721f720b8c057010100ae947802a818304740d98192817f01cc846402b8182081405f8ed70056015402c805b00ba3dfc7f990f320a500ae835802b20a6081406083f10d3205c209dc11f056100ae83580bf1dae18041eb8467005600cc017802d206a3d4477b81b1027606fc14941b1a0d6180405f8ed707ae119c0158033206a00bc7a8802d1dee09dc1de885510b61a0c8da81b100010a4e17a8fed0bf202fc76b906b07ae180409d84cb059e0a4a13bc2f51fda17e405f8ed720d60f5c300880510061e4442d813b059e09dc265829385264a8a13bc0bf1dae0654000413b85ea3fb42fc906b0276030410280bf1cd2495c83982d7099e4a8c149826300ea09da149c22501ca059213bc0b10bf20e3c0fd8029023e05140a38225254609ec13b80dd069e0a4c08044d980ea4412233d06b017e3b5c1eb84d90f161a0c233920f1fe5119e17a8fed0276091c88c41b189a60bd47f6813b017e3b5c3ff884f1efe06c412387a6836302fc09d8ff304c6473417281b108cd213e09d80bf1dae06840b79019239a091c7f947ff818201d40398ff31efe05bc8e644d9817e020c76b42f58276030405f820305ea01d412f42f5817e3b5c83582f520a60f5c02e84d91dee1ee601887b9254d136605f820320d604ec06082050162097c1488101020a1ffa17ac2030276030410280bf0c3601dc87c826504be441426c82f50b0e079a26cc191220905c61f590608277136410280c102ee3fcc0b880bf1dae04ec7f6803100b61eee04187a38f1a447c8b144d982763fb42ec906b0bc64b32230c5810ec505c60608205017e3b5c1e583f120a60f5c0b8906a87e301dc9124171840a184494f413b840a02fc76b817102760f2c912905307ae41ac30885ed0c6d04ee0b882050276414c30d922503bf141c87c413b82760fc4946413b817e3b5c26c8f51005e0fc483585ed040a03040bb8ff300b639a480c8461034e02143c687a30f76004408b8123044608840ef82b306be04ea3ddc205018205dc7f9860f017e3b5c02d84d91ea200bc80c81a7010a1e2c8b383bd09a61a0c8e682e50f1a43ac23083f120d605c40c987bb206a1f6c96647bb8bda014c3dd47db897249523ddc3fd248d13661f8906b040a05c405f8ed7018205dc7f9805b009e4b7c80c8461023a13643c592d30f76021226cc205018205dc7f9860f017e4b7476b43f1817e3b5c1f887db109e3d4402792c9059e41cc11185d509b1213e1f88205018205dc7f9860f017e3b5c02d802f258a02123edc3f1040a03040bb8ff30c1e05c405f8ed700b639a423087db1ea200bc042878d236a43ac3d1885b2422495c8398e650bae40d4029822304420acc16482d51cce077c4274e67817e3b5c01780c11cd2449c0ef811702773f5c1a7813b04ee072477b4e65817e3b5c1f884610fb63d440179094909f003c05a912504451f6e0b880c1017e3b5c964811d20e6175484a87bb806600b481a8ef70162449a1f8c0bf1dae0fc43d3d2d120310fc605f8ed707e20b3c9588f5087e306548c98f7f07e2119e2338f5087e305c405f8ed7040a03040bb8ff300b6013c08e82230ba21f0a0b8c0bf1dae03040398f7f0f760fc483581710ffd13662fc903509af00cc84a4171817e3b5c060807720a60fc483583d7040a05dc7f9860f071201cc7bf805b01de19bc7328e6708ee1e9c3e591cd00021e343c59167077a136426b81710fb640d41fb80f7156d1f6e875805b03ee00cc2eb877507420e7c208854f08e21e0c40e47a7817e3b5c8da8085006600b481a8ef70f2717e41fb887888c3081406081771fe6183c7bf80bf1dae016c8bd901887e3081406081771fe601dc82980731efe00342f6822305664a4c3959019109e0b9c3ed417780ea45420b9c6030c5903060bb80bf1dae3c2402b80c1206a00cc041878b0d0611847f9817305ca08a20b9c3f10f261e9c0f48173023a05dc05f8ed71e12015c06090350066020c3c5868308c23fcc2c3819300f6414c43ac60f04551e9e0b981b30f27078c1f8d153040905de10280bf1dae030481a83dd20d618441e8905307960f0426983f11efe) (ReplayFast.packedGroup 6 0x79a43dc87b00ea497a7f2c5b31fc9512e03c81eaa89309bc1a754478a8a42b293bc349067e49daa22c349067e0b6aa21c0fd005151060a28028a87f079c8578192a87b15443a1543b85521ab29cdd39b0fb550e601781a7212950de16d82dd009e0882a1ac9a71356173aa19c2a90d8e450289dc6f7227550c61538028a85f1b4c396542d86be428c85f82a90b9d50ae2b581dca8031abc17047038e065002a14c23101fe0a627a8c56b06c23d4441d81d90fe219b4a13c1490051509614b9425053549de85f9277069d509603a8242a847076c0ec8049232150861b78cd6a83f0aa41a753eba7d60b82a0ec34f217e09bc2e7540f86be503aa0dc1e703d201cc0805419809a0ecaa0bc01f032550560358446a82701bc11f5411a7924e548a5540f85060b16162834ea81b219435f540b8b120dfc3b3540982ba0772a03d089280b0d5c98654038cf2173aa00c7010b9d4f862b393e0a7ff09bc32353fd86de42da9fdc78707054fe61b280e5050d4fde077925ea7eb19dc32353f38df24f229f8c3611ea14c36328930ca7df085413253ed8b9e1bf411e82fea7d70d2414446fd8de61bf42e744c7854a131a9f4c36103b14f161068264a27f1ccc89f5237880e48da9c8c05b27214abe2f292aea4070f4c901466d801e19b299cc5f526714ebe2b990a8a6ef17549bb45e38bc64eba215c47b08554d5e0f79356810300bc0404ff386b23fca8a9c35f22a51de6030822a89430e343bc4269871a12820fcc1f904d121ce0cd88729ccf0dcc73353c186c64f129dcc35d27814ba603893b890eb01a443a51a78aa24ba23edc03d0fb513d630d84f48fff0d943ff4f518ace3d4283ac05120e921461c891a68597019c428411f8596047a93ac5f524e94a5e0299296a66715b4999427784ae09da928c40124a144ce03e9132a337014c8cd53e786fa19e411990d0a7cb15249f1c4890b254f860ec81db016243f29efc15b03b9449e1ae85590f5e42240e6912721254f762a8813506ba0732807c22f201d399e2bd8e66a7b716041bc8762a6730eac2b59338a7b315dc2c853d781b24c429eac0db265d4f4e37c8300a18315cc86053d189064f3a96ec58906fe1d9c18f818125ba111a9e7c1f30b294f362c893cba27a1d52233c37508cd4f262c4837f0ec514b6207854f0a594f1e0c0837705f94f163678748a7870d2419e820d050543ce14b829b016243ca7bfc35f064608347bf9152a78315640e753bf8ad6076a91ac6610d451fee37a87fa888f0dfc91a4435886a111c2a153bd8bde4df29ddc19109b14d162bc849f268a137a353c0310bb2425208fc11f0d4d483e02d920ea7730fbc9c74457a1d6447c22b527580a249d29dbc3fb008e029a1e2c40107894ed60378251111d4ece036811d035e064a9d8c61b0cf54ebe15e820a845b0b9c11653ad887a198a3bec5e5007e1df29d5c0dd0cc54ea605180a5038209723bec7db057a1df21f6c03f07d9460e00e9182a74f4e9c542813515394e9e09c813714f94e962eb839ea6f70f8c9bd53a387c64e8287bd0f70e854e8621e9122a733012c9cc539f8e0a0c1a9cec7230e521d2a9cdc77b23ed4e662f9827f04414e5e36782e0a72b186433f53938e560b729c8c1a105ce05c48bc8228a71f042402080a48f77179401f87ba8a2f145c28283c0a71b15641ae87428837106c40d53718be2011c1fd9370a7171bfc18053898ed21d2a361c6c30e954e1e36186aca403016c9008608a70b0e0c9c1d14920fd457e8af80c2a703184433d537f80ba0ef29bec63d22f94dee2f89370a6f316f433353778bfe18b29bac21705014dce2f883f726e310f41d7536d8e3e4db29b7c2e913b54db6392874aa6d70adc1748c38810301640cc8080a6d302b406153678fea020a8d8c059033246c29b2c12b00154d8e2768300a6c30174303c6010bae181c04148478aca0d8c42352e38c4601f4971432982ba054c194535f846208cc87c535d86de0bbc1c187eb8fae1faa9adc73b0c86150a9acc1ff03fa0a529abc54d1fe54d5686c804926394d4e0f881f314f94d460c5818f00514d3e138829aa69b0e3c1c9844c8857152421546c98d921b642e7534b86ee161c0c881e6a6930ddc0c081e2a68f161c0c181e4a68b11bc9a1c78310594d062c3818303cd4cfe1bb818d03c54cf68728590a67743942c953398bea44d41d8933781c20772815c49b08a13b368158ecd07a240f294ac73125294cd631f8416a6670da43a553038ada4c0a98ec56d26394cc60a882dea4230cfc19d823124214c8e2b69322853b1bdc2c2876285330a741a28298a65f054c8ec531186c24c42996c49f10354cae1178302a52b4a543a15329845e4c9e9178296a64b16043b6837d0ec94c8e0a8931ca643036c86c531f8abe16043b585a2a63b0da40ec531986d24c6486c531b91261d5298cc4450d454c5e06d81d6a62b02ec0ea531380ea08fa97bd2f711091e263388788a62305440ea530f8be60882893c129224d4c362aa8742a6171aa42575309865a0bba983c6f90ec54c1619f833b067a08bc14b875b05fd4c0e1b490eca603206497fc4830b194bf609484bc8857103c21552fb8ede3c2297cd2f310fd4bde41184bea5eb1f9c979c88d23894bc611d900ea5df0dc43aa51c58afa4712976c48f10054bae44b881908f61632974c35b0d72)))) (q (q (ReplayFast.packedGroup 6 0x75aad3c2ab201d56969aa9442ab471f9cad0c88d2a5d567e1ab87429103187c440500f863a403aaced31d26aa059aacdd0892619566665d8651195548d61b39234ab2f083cac246c386ce1b0aacac367069d564e117831b278d54ee0928542a14354ec8505591850218f4ac7c5f30cc5437e1ac90df2a7151ee1bf8737217e51ec876558d803e0064080558b8df21d9aac4c4130a850bce18682f2a8f7195ca3d44378ac6150c21b84d0ab0f1924142558581c60a02ac1c3670cc23c2485c5511855a0bfa868c22f06ea4342356c3712a2112b625686acab031c44ac0535d85464d72ac0c71b0d5955feab08756aafb126c7e5557b86f6170c2e4867b2a1d47968f2825aa94b0dec8ba94a5069d4d76185935caaf31c6c85c55778b86172433d5575803e00440745573803e03a27f6c6b90aa204dc7f655718cde1d4aa85c57b2a1555be36690b8aadb0c2c6a1556b86b64c32ab4d5392192469aab0c35d2ac1559e18894e11fe555961079563812e0992ab0c8911132557e3cd93faaabb07ec0fe825c9cd31594734555b8ce233fa86fc13921bd556610780e30509555e02080e8aaab05bc8c7555385560c02aa8c36f06e23512aa7c31d05fd55363fd954b8ad2196c3658746a9130de4a4455498c2a173a160c6af0581551e19e8300aa8b1b343a355438ed24fcaa72c37729c9550631a8262aa7f119c1a4900ea84f509c3d8479b86ba1e6a147c34f016b0a3c05a518f86e61b9c8c78e66a5bb1be496e4241a692060412093c6a3130aac1a746c58d8a4622160c203058154f632484508f371ebc84490a10576424a0fcc79b03f11b4636886c5280554ee15e9092aa730d642a98139039954de3f4953586de0e0a863c35d0ab21ebc84493b9218e1d0a94dc053253554ce0358100a1bf437c1615531802200640504f09850e0a0c02592bc8d830d8c78446bd8d9e15a4a9345a58d82169435e552f86e24712a01c677280554b60c68446aa5717641055529801a058aa93c36329d21d3aa92d1572a19548e16e804f05b55486021825aaa3f005c00680eaaa3b0d8c36d85650e9d546e2b184550a7a1342a8cc67114e9545ea86804505b1545613880cf24614416357910484ef09dc16f52f1831a4bc210ec21d05bd544e03c8298aa2304f43ab550f83fe07f414b550d85b253bc110550b8dce1d62a84c2a50da61b1c9f651758e7645d2a83c18d031200a2a82d50100f20a52a0fc739283d540e024804b05bd540614d82950c3a090aa7fc56927130d8c3679388a9fb0dfca2a4275801a040205ac0b504e953ee2b6930328f618f48a554f98d9e1da499954f78c921d22a7ac5690d461954a3d5415a82a028a99bc56b06c24cdaa13c7ab035520ee9f883610ad64a1441d866d284e4fa2855c6af025242aaa4ec377293928de51b8a3b005153ce2bd86e71cce127c0b792e4a9e342b42b58a3aa51753bc94582d8a60f0de498354ef85b217dc16e54ed86ee0bfa949c37725254a261529288a9d706ac094931ca9d30b6c2f99436a8f30554a3c54e7a13e424aa4dc2a5293553962c3819103d509061208300a8b30334a2c8028a9c7162485654e1a16a0e0aa6fc49d1f9553761358282a9b3154ca6c4fd78afa3f5aa6dc55306aa536609a81cca9af01ac0378294830b061497854d586920b24141547b8e6a4f248a585890c3251eaa69c5c10b8e19eaa54c35f042e52a2a68c015004e058a33ec61d0cf91b661af86d90cba1d22a67c539019a02e2a66c35d214112a625486f10d8e50eaa63d4c70cf550968599424a9973e6c1748fa6a99319c47ee54c78e7618f4a074ec1879e3b02a34c35d28d1531615282fca82b01b4a0a549386ba524aa61c16f1ecd53060f3807303d152fe1af815901be0752a5ec87f111a399aa5dc53703cd52e61a48280a96f010405142418c4201d412054b5895e150a163c2c7069d52ce3ea87aca9630d7c10b815905b152be15286f905fd52163b89484a95b12bc9ad54ab80da064aa33c35d28cd52a60208280a94f01bc12154a58e72173a122c26504ba01bc12254a380860b7a949c18d252550b61be942ca9430dec851549f81be0a02a4ec6ff29370644180549982da079aa04c5672811525e2aa84230e85520e1529465214a1ce4a41549586de0c3c1c15493a142424ca00c12928015246a47819290f716241bf887aa91f0a9c08e82d8a91b0d24170548b86ae1d02a44c7050ecd521e1aa8bcca90b1a047ee5483854a42941ba873b27d9520636a815705bd51fe30c8706a85b19e433b942ca8fb1b4c10a82dea8f742b40b5547984260b7aa3bc65b0e9d51d61be8679052e1884a055473868a0a22a38c66f0dc2502aa37c1b903cd050611782fe827b4fec44c40038282000c09e514f86f6453aa36c2012861426e1af837b2622426c06680df0a5e14d43f8945d005151ae86493b8a8d342243d7855927721d0c05d864925714aae29792aaa8cf42243d7835f0ab2449c9dc874320330d2480c54498e765122a32c35f04321b4c16d522d82fe48b2a31c6af05bd50ae072942aa7ef0dfc9fb546182f248e2a2fc5590e85517615390a2a8af15641ae94570399510e07f9442a8b7085c0aa82dea66f056499b545984ba01bc1325457a192424aa2ac1e90162506aa29c2190511514603c8240a89f1624848544d82920564014525f8326) (ReplayFast.packedGroup 6 0x92443a8e028453095c124825301d65a243418e171c0608a49638dc88c4b1a2c72b422980ca0b9c11440eb81d60ef629d834703cd03ae124937b10ae43ac07585fd0c065a4cb3e40ebad121a0cb48822b2d220924129968926f6215c87591670e760d341a083470e6e0d2c0fd92c71bfe0ef4269968d0c4a0bfc9d980eb1b6259ec3428dfd036e1f6ca558e09004e17dca5246258e761cdc86940eb84924ecc6d882531bf6095c9bd885710ce43ac0228e0b0c4a06dca0b9697013a0ffc2028dfd1c0200f49099161274a3634702841904fe03aab4bc1b7008a1cdc8e096971bfa175c01e83a1096214747328680ad2f30848de84b11c12175434e82bb0d7d5a562778292ad270d2c1a3824904a60c1417f83910e761ce40fd967b0b9e37f42fb8e090fb636c427793b2ad23092412992c72d220e046ed80691ba15a4670980691bf55a3e70080691c695a363478e06ad1714ec1a381e8a58f0fcc963568990aa094c124825726f65a0670b83811bc559ee39d873903f60e3c2fc85cea6f7011439d873903f659ec1c8925d0bf2173c30d86950d1e1a64730937b1c9d49761c8873b0e7207ecb4085cf0bfa186c92e96878d1e38b2b42c68f1cc15a062f985f72d02180cb41c6951c095a0634a92571cc559eeb3d967d24ae5a0471f871b1c895a0692b96691c5e59fe38d8e30acfb18043018dfeacf7011439d873903f60e3c2fc85cf0bfa1a5492b83ff237a0ebc731843d0d323942b3cc68f1c7959de70c93711c2959d671c8e2907a235eab39c5d70baa38bab38c60f0ef21fbc1f6566f8b3a1c82b36d417283559ae244865121ed59a62eb83cf23394e6e15d939aa487158c92184d0accf4524a9a5665826a509ca6c542d8e6e50b297dc3630abe4beab31c13503de5334b30d0e52181597e1af90a3289219fa8edc06d0086476a3e3c77926d21e5c3e3565d81b611424bac975061625cab2dc06b014559660168082acaf00c4041565580b6020a415c82b09c946063079180aca70af4794477b8ef60e8a2d2c77b0b49594643585a4ac9f0dfc0f3564d9cca19fab25c7af2c93210483f55cbab964bba9e5c5772795591e2458b08aa530064a94564581ba0a12b21d2150b1d4fae1af820d27d5438e2ac858d21c6424aa9ec8410f5e42249dc938d017654f2aaac2a32aa959061bd858924c2079c0bc9442ac231b3cb10560f8a9a583cb088547154a1b3485c8a98aa9b1da4aa2954d279158fe8a48594ac7b18541e055b1a6962a7aa87c6550c8d52be32d86d70e9d4bde8d386b925ed51e61ac81cca8c30c64a5753f586ce56c2190c32128f1051e0a39460a6af09cc9fa45e38076178a256c35926ad0abe15784ac89eb01ec27a50f380623e223e1c0690f851e76a8790f280bf017c3ce529586ae4a528bdc35f22f548ae039922aa3f318c48fc50f78a9643dab1dc361289a51b4170562f86aa58ba91ec577247a1642b1cc4ef2c5158de1b8836f19b558d616d913505b158ce2a5854d12cd58c628d8509078d52061929480ac5f53840e7417d828a05f2b16c4c905b958ae3d793b901760d7c1438349224d58a603d83c6ac4f188c2e7541988965062759ceb1079e3acab12cffb07a2400aae9d5d3075957b6af684d0ac4716cc1e3562186c61d3aae5d5cb112d4f2e9e58592a47b48f441f561f803e00440754ee7884a3b9ab0ec12102c5581e0fd9606ac3707cc45256198ada1d3ab0bc371227d5856a81918aac27152c2a48c64ac23152c2a68aaaa8130d84a045259894e4962b07c54d0a922a8a998c27f26615836a2681d8ac1702ecb04c355039d581e0ff8282ac0b152c2a38a54ac07540c8c8417d895605f2989d31324f64b52b00c5490a8e2c423bbd12307561ddc2fa82deabff17a42f682daabfb57cc1d655fb8bd60ec2afcc54d0a92151c60155d380a6574aa6ac35f29a957de2a48547146157d61b186c90e9d4f362bb93ccabe70d840ac804d03a957c61b0946d05ba0b6c0fd944cabdf15ac22655db83f6576aaf6d12305bd57ae06b8028a4b30a9c92c417d854e05f2af4d29709a1579e36e82daabcb152c2a685491811578e2a58549162d57860f88a96abbf502c1bf84f703cd50761af941c981f152c2a68547181d577604e8112a8830124a2055db83fa096aaecc5f1075550662f89418abaf010ca2080a68e030de43809510abab0d541ab8bce859b01c402280a4858b0b34162526f8e6e0a9493755d386be013402893eaaba30d2419f82e0ab9f16fc25755cd86c250c685f9431069d572e40c8592a77f036c9df42f186de0bc26a8c54b0a92151c6a855c98a62049aae3c30f1569571640c8594ab870d5c56a55c186de2bfaadfc57309b9505e00b9416ab7b159c3ff54f586fe53d2addc099022555162b29544aadb55b40f5545f86ba1ebc84493b928be02ecac355b98bce17bc39655b78bce435a3d1c7a3010948be18e822f245e119aab6c2fb069d34aeab68d2aa8fb0c8ca3e549f841e527aa7dc37f0e6e0da485f94faab6b037c0a781d4ab5f0dfc9f9829d03250bee17d95ae84eb003c13a55b3808a0282ad8c65d0d961d22a7ac737217e53d2aa6c6552a9956be09186ab8d560ac2ad2d31d028656949a455a98ad6053cad4542b86ca50aa9efc56706ca037c9ef550b86e6542aad6c0bb21b156ae15190de85870d4c16155a981c2)) (q (ReplayFast.packedGroup 6 0x396414393712d3516c613f83c30b6238a42e9c3c30002189494b400990ca21a43b987970012030a2d8c27f07960f7c2d88391076a000439d85410a7614d40fd85d30bf24a6cb3d8c2101d62204159861b09621b8c3478e4f1cde1324736869d0d7e21943418d65a376446c6e546e39c0a1a1c70345d3acee5a1a2d8c27f076a0f2c2d8967f2ce516c6000929b18421b542e943bf84fe35ccb3d861b1afe0f2c1e18d7b0d1a35e400092970bf20d341a093a310f20a1a13fc3910e760d342a087390a760d1c29a8737069607ec1c3827f0bae0f742d880eb1102173c2fe861b1aca015403d807700e20efc6b58307053e35b46c18d7f05da07dc66a8cdb23ae19cc37191fe9acb09fc1ee81fb0b6203ac1e583d91aca35b439c873b0722173c30d853b0a6a15044408d831af200041a3834b223635ac18382ed0c1b0d341a3860c9acb07ec39c873b0722173c2fe80eb00020d342a0834b0a7e011416680a7044246cc8f981c1024e00a496680b9020e48ec7008dc71b6e385426991ac989747cc0e082dc8b6309fc1ee83cb0bee17cc2eb8387068e0d2c95d805500f601f40388d6b1ada35f46c086032cee35fc31c85b11b061c5c17e872e8b6307dc34e82ed0b621f348eb427f80020f0c13f8d7b079601c402280a703825a02441c34d0a820d2c29f8107021202e401495d72366049a1e1c1fb0bda552213fc3db079600041a683471c8e09fc38b8e5d223637241e191df1c060bb4b3b860d852e30b21e1c717068e0d2c883830684ff0f2c88d8e1700020d1c1a58dc9034209fc70182fd05ce1cbc72e860d07861cd40008c4f169a220c28982b318964af435c8e5a8e5f1ce439b861f26f509fe8ef93632265000613f824b00021cbc71c82372cf11cbe13f862300fa4b9c1de471d8d2a392a310d0db0fb50b5e34e939a81d71cec39c83912c4d0006075800104fe092c6bd873b0e6e1a3c9118d7e85973084265962c800309fc1258001048e5a0211bc73b0e6e488a000c27f0e761ce430083d705ae0e3c2fc917d00021cec39a91bf0d321a3c72793ad1cc1000638e827f05ae59ec3108239046e1cec39c85f9071e45f41eb860110aa459c9bf84d310b646d416583d710b646d422e80010352379a165c05d010600b401782cb02da00040ca81930e5e04743c98db6859735946cd82cb1b1535966b282cb0f26394a6b2c7931b8d1cbe6c491291b151c7613f82d70e761ce42fc838f22fa091c3478e1a85af0f5c02e827f048e0b5c70792052cd10b5e38e83d70c021cbc6d8803305ae359c26b81a7232d0b5e2eb80331c5e0b5c84a803307ae180439781a71aca465eb34885710aa43ac8b3866b274a4dfc2a7849f097e103c2bc92be9c5f17dc39c87350dbe12c4705d6691bfb436c3354db18e3a38bc2fb827f0e721cdc34a8e2b0d1e38b4a69937c8e3b0f5c300827f048e1c7492b885b236a0004b4c8e0e8e3b0f5c02e80330f1e481a13fc0eb2d225a7c13f8d6d0e3a37f41ee87231c121c5c705937710ae43ac33584b10a760d1c3ed8db1009e0b3c0df91968e3b09fcb4f86991c020fdc9d0968284ff09fc07596910e523612225c73b0e6a1a6434a8d79275a35f213fd69f2d225a943e290eb08961c74b4f844b2ce65a7cb52868310aa47c413f444bad225a7cb5287cb236a1a0c42a827f07ae1c8c02d96590d2a5a7cb48919d0baa1a6422596a11ca11c7639c873505a217dc36f84b10e3a38c4335c5d707ba474a13fd69f2d2209fcb3d866b06465a82335c6991c6a186c114427fad4a1f2c8da969f04fe19ac1ef83dd1c4d19ae33586991c4d19ae02d8033010509feb4887232d4a1a0c42a87cb236a1f14875805b2d3e180c39d87352d120f2c1f58e232cb21a5401993a51b2238ec20c85f304fe19aab44d6732d12388cb519686ad43466c71fc053069a0d04b5045d38ba617547318e51274638fa225c5f90e761cd4168820d1cc63664225866aad4b483cb4f56a38e760d341a387370c360fc414a8684ad431e4c9b98286ad3f5a4412a87291cbd1896b3d861b1cb25a7c6c9827f0c495a7eb3d861b1cb20d341a080bb050e4e8cb4dc6911c8d5a4607582630c6207ec2f695492d221cec39c967b0b9e5a6cb4ec7251c895a6eb4d83d1069a0d1c31a9693052e2702b4dc7251c615a46b4880eb1af61c946c255498e761ce41c89548ad3306a46eb5697805a00bc6c456938e6e534ab48c0eb0c4e098ab46d62d18415a261ee862cacfb10941cf43c3801a013c6dc83c3235938167008dfd1bfe4e8c70256778e76529639b93b0a6f713b438352c787ae0f7471144d78bae135a909ce3107a236128b0c3811c1d08962fc907481d70ef407583cb2d2a0892114c68f1c9d0896124825301d608a41e5804522c2484c61091c109e2132c1125213879647bc6fd91c0a2c30f2c02283470696458417f93b3238208946fd91efa3de0f4c1ec8e22a3df38d41e78e269bf714ec1a38dfa844b59f41e58045069a0d041a585f918420ebc8de84b105ba089406e82870c924dc496383d31ca6484cb3b968f1c0236dc72882e90d3a475c15d91eea58f1a6471a5161a2c21c447225161879e4584b3d87111c61458630c871122c1484e2e985d52ce639449b88e62a2c31a3c7394dfb820e07a2114c25704a65a02075c25701d637ec1148e389bf703ac12b96890d06) (q (ReplayFast.packedGroup 6 0x19c713873b0e7207ec3448e2d0c225a4c2e740678f32113400180010e761ce40fd822d00ce17b4204841f0b62314a204c0670f3235b2033c22d00ce04a43cc844d000214d439a853f081217dc26884cf0d26394425c86e2899f391c72d841f0972317a204c22d0bba019c01e8799089a0e2400180010e761ce439a873703f61024723841f18ca25f44bd8c67073e192c2e787f30d1217f43418e590ee645f430c8e031cba1b948e644098d2a08b63cc844d0e761cd4116839dab1e392a116c0670f32113411684cf0c0e188420485e109720e6c72b839d1b0d18860948001068214d405d842103ba317c5db84b9027204d472d8c3d16a20c946de460780ce133c00192032cd2188420444cf8e361c7c72f92031cd600049cc8d9c845b1e64226800300023184000800308f606ee288850d18b1019e3cc844d0006000403384cf0376108463041bb899e00046dc80670f3211340018d8b00024b2420481bb0962181c288822c8c0f181c6be8e0b1cad181e0018001273235a43038d928813000473193991b3106ee25880012592363420481bb1b0e4e642f08e628813000429d834708124b2c8f9806b03d5361e001800103764e646c38d7c9b1b000c0008d8b883e3182267c0011b724b2403384b10f3211340018e510bc2133c6bc8d8780ba00cc9b391d298c3144462946079bfa481a033c7990006019c6308d7900ba00cc6b686071c8d16c64be85b09adb1c9472a4c638d2a391a630c0670f32113426746e398d6194462f44cf873614ec1a3871d1c8e4b2c0f343b5807259f21cdc73b0e6a563a033cdb90f321134630841f08420e6c033439d8bda000c000873b0e7207ec1ce85cf0c221174730439d881225e21cdc04f00024acc2f680030e761ce40fd81bb2732117473086110b9e009c4bc88af01b2146c0b141bb8bda1cec39a86631b29019e210841f0002000c0dd806718aa0e6c1ce822d076a364c9b08d68876b00049cc8e191cae35f46b68de4845b000429d83470143476c0f34067883e10840dd80012592013c3cc83b50006102c0de84cf0142455c0b195310dc6363c6cc8d931b161784033822d08ba361c6c681771b2d1b8e00093990206117c6d240a18002013c29d834718c6028403586e29b0f117c6c34c6380024b2402785351c0a16e43ff8220899f013c0008535099e05940b387ff2a6106ee00092c90f320ed400187351b460b3c2f984cf1cc636546d8840b037e06ec06c816498c336e43cc844d076a000c000853518a6317c63092cf059e06fc20584cf02ca1ffc0dd4c619b721e64226800112fa1cd4632800318a64b2402783b50e761ce40fd8dbf0d7230f428385150a3631846318b512cc62edc7048dbb081538264be8ab91c0b0d0429a808d2be2031c0ed4dbf9b7200043cc844d0e6a4b2439d8dbd1cb61a4cac78e629b7b3874000897d0e761ce41a3834b03f617b42e786170c260bfc7048e7505d231226ddc5ed0b6136e66dc8dbd0e5237126dcc7991b6e113429a853f09a217dc38f8db90e761cd434986631b7536f63cc844d1b6e38146de871b1b8936f63cc8db7076a000c000873b0e720d0439a834b03f636fc16e8db10446005402285cf081611743088dbc9c0b00041a085350e6a0d2c29f85f30bee53bc6dd8dbf09a2107c62f8c650d7230f26fdc10903b5372e17284d32765372634387429b8f439c2c74db198b6315435c8c3a8377011416781bb2a62059a231c46310351e666c487989b370bfc8b2487580d2423a3cccd9b0f32397c7398e3110ea369e34a8e6a90eb175c00180010e761cd49cc85f30cc6367420c8039073e1fcc3fb86830f2e4da46d4817710ea38326d1c04f25b5366e34787991cbe362639b87351b0316843b84d738366079a6b6c033035242523d2c67114d51e6620185ed000600041a6834723fa44dc3c9c297185d16c631785ce843f1cec39a866282fb05f41ea83d11c4d05f66bc83cd1ae5000e001817d00024a6c1e58c21239603120bec00302fa5a74001821f0e4a484a226c0010a8214d42279399089903161a0834b0daa4e4a001c5b1043e05f41e580012cea35ec71c929b224630841ea82b3083212c472387930996364c6dc96971bc607240d180c500061e943cc4d6ba58e35dc1e78d729acf4d4c54881ed1551312e8b88d7907ae38d22d8c17d043e45c462583d7079e35cc2d88d78989705f410f91711aee38d41ee85b11c4521a622e8da6843f0d1c10f806b0a761b8e03681ea8b63000471f9296877f368c2358e58843f01140be8001043e16e411183cb014e02941c78dfb07960d041a591ef18961c7c13fce391c520f34723421f8796000402280a706820d2c10f86e32535087e00083cb008a029413f801f014e0d041a581fb23e607041df92cd2516087a1dfc001008a0f2c0538541069a029413f83bf038247cc39d83410a6a1cd41a5844f1ace545ca778663050d0efe9c78107017109fe000804507960d2c29f81fb10d200a20bec3cb0b620efc000804500e2029c1668391069a15040fd827f25d2041c05c80291ace05f491d4d6780020d341a0821f044617cc1434869a36647cc093427f879609fc2d883bf0002011403880a710d207048b08dd690d30f2c13f85b1077e1894b3d861b0d3208a2371d1bd1895189600082cd07860d341a08e29252e59ec891861b01ba) (ReplayFast.packedGroup 6 0xed61d085110a1610741cf83b50ba6293a285c6130742123420e851111ad1076309839f076a0e842ac841d091a23842ba859310821ebc9ee851b114910761cf83a10ab2071439885f70aea164c41f88410f5e4224a6693b921264e3425b881b083a142a2e9c5d3146117de1d0835d0ab217da2e9c35d0ab259ac98686510a521f921dac3b50ba5188640684268c270e7c2e9c38f1f550e7e1d0835d0ab20e7c2e985f78a0e145428d851114be248c527849f0bed166e2cf859b215917dea6c81350bdb1ec441184bc8ba715642e985ed2c91174e2ac964908ee0e3c3d793b9017642249c6864908a2181c285d3dd0a3624421cfc3a10ba611dc2fb850b073e156483f884121124e341c787af277202ec32484510c0f1444518450b88ee142c3038a30873f293c51d8563073d17de2e983a108ee0d742ac85c70b8216e42e5838f0a5a210428a851b20fe28ec47089230bee5362306c3710705181e2ae839e8bef1ed4445938d0c924adca1a442388463eba2f6c35d0f5e4224a4b93b88ba7108420f839c8b6343249c6452d8f5e4224a6684b92125133e2c190ac877f1abc09494568743232c1d08a1d077e0d74b358a27089b39944e0444b8f6a14b21e1c7370b0242b21dfc5791446140c1df43a187420f0c20483be87870e7c2ae83bf8aea289a1d0c559077e11dc1d08409144e164487183c31082158c3d78a2109725332204c5a10b3216746f790ac878715641c783950b22438c42086af0f5e533409484b909a228821d0c3a1077f15641c7839f0aba289ca9e859087430e8451383b58b420e6a1d0c35d08ee165442087af21c61abca668129071e42249c68649277202eca8d8a2129b224342848a232ad22784192839308aa14bc41f888d1f3a3ed4848871114023ecc73382e9145a3e44a0584d924c10e7e1c9838f269a113c32480bb073b51ac9c6439b871e3ed2168c4b907450b362ef87a2859718f4320829a845b16cc9bc4225826e04cc5dc41df987e2ec409a8b4a8377015c1ef8082810b016401881a1010903162ee83b480cf00fc1d04003a5c60006000806725360d041a581bb00060fdc165400383be03140018e4683bf06ec000806725360d041a583fd23965a32001c0c503be39442ea800283bf031438d8e54800706ec0628e1500ce59ec000929b00060d041a586af05ba089471a868f1c9e187430c8e0110ea394a0ddc0c500ce17e41c7873b0e7206ec8be81df0452019c0dd873b071e1ce42fc917d0e5239cc033805326e61ca40ef86871cd5077e033967b0376185c0628001252e38fc72341bb818a019c00092971c7e06ec3958e4683771c5c062800100ce4a5c71f8e5325360b44728869d1c0217e46d18db70566000c2ea817310ae216c43391b50d7e12c4610916d07ca35e4b47802f010503ae1ae90b72719031634c80eb00ce0ffc07582cd00ce59ec000929b00a6308406281bb0736055c053806b045a077a1cdc34106961b5416e40c580ce308407582cd00024a6c2fc80531b460704053806b045a03141df8e38859b019c1cb83e90c49087e6c182e90c1903ae07580672cf61a642e981bb9c7218443488e3c81d71cec033838f0e7217e40dd917d2cf6185c34c80ea8377019cb3d85f90376112c3488d7b0c2235fa0ddc69700ce000c00086990d22087c72c848307fa06ec610421f80ce59ec2fe80030002184472b8e032732364c01684ce83bf117c43440eb88ba3962033c06701d6188c03e81df220d03ae1668067078603ac10f80030d2638a470180330bba107c204839e859b16c403383c31cae1a6410f406781d601fc10f8477089a019c00180011c460b34205839b1c764e646c8842118a50e6e0338e23059a087c23b80eb00fe102c22680030002107c62942cd80ce5a72075c06701d60f0c10f8477089a1a5c1cd8e3a81d7087c03380eb1c7216c43498e3a81d70b34075839d0b621ceca528e608b63087c23b844d07350e76346821e81d70b341c8821f08ee113400180010e760d3439c834703f6395c7148d7b273217cc6c980eb0b9e108430d829707e63372166c2cd073a16c472c853b068e0fcc1f881e88b631a4c10f439d843e1a4c6bd42cd8d12087e166839d00ce16c471c821f0e4e391210fc0670bda18bc033821f0e761cdc345867b1c7917b62f6800300021cec39c81fb0bee25e42e745f79c260d1c1a586130c2e39046cd8dfe8b630f0c16696771cb20e74345821e859b0e7434a821f80ce00041668e231c764e646c88039043e38e4b3c80012732364401c821f1c72175c001839b08324e943fb90eb0f2e215c9b48da102ee05cc6ff44098fea595210fc5f300061cec39c873703f6087c2048d770b6237fc30b91370b9e1234a6988eb0ce238f22d8c73b0e6e016cb2a878b0d0618249c08e3c8813000c000834d068e101c91b91fd0f250b3600180010e761ce40fd8391078610247148e57273217cc6c980eb0b9e00e470185fd099e35ec022807107de0b344418222899f016c962965488131cec39b93b1000607ec20496850be603ac92e440990aa1a0c1c8873b0a8214ec29a81fb0d1e39842f980eb1102381c6b28e6e873b1cec39a844d073a019c71a83c318c508b639d834d068e1cdc33d86810c3a0a52033c79900ce113439d8735045a563c715422d8f32019c713822d0d2638a2116c5ed0f32))))) (q (q (q (ReplayFast.packedGroup 6 0x40bc42084b90fb61ebc48b87f9095a594242fca4f026a248a3fbca31026a24423f2c06703ee15a42af8027002a058c2a2838f12aa25844a887e50e92192479184b90fde11ec81747ef88ee1654420880924d91f961b3893883ef0e3c0fb8fb48f47046452a8135125107de013801502c61e8c0fb89548f47009c00a8163023229540fbc4b91e45019e856834b068e0d0400080670f4635cc0008df9071e38c41ca8dc509a207da3d1c2e1037e0b6a033c38f1c6200041a0834b004e005403384b109721e8c6e2816705b600046fc83911c8a0e3c3f28e308f7b2434515894d144e07bc08c4067871e38c42f080011bf20e447228027002a0e543de84d10a221fbc0b087f500ce278487582b910ae387c395919d1cbd1fd61c88e45071e38c41a0801d002a0f349098e551bf6028a3f7c0011bf20d041a582b305b61f9639592af1cbd1ef6000834106961e8c4f382db064625fa3d1c0011bf2009c00a82b3057a059c6e2479981b6199a3cbc4832c851e4e08c896c8ee725244b68e6712b51c9e4209089234d1b961bc94608dc7120c2c946b58aee4bba34fc0fb0cfd18ee89e858c8c5f1c3ca054625923a07b44ad43c38ac20f0a267c55f0e6a133a309c11914e1182e2ef91628bbb0a4408045d38e12452a2cdc37b268112d629781d88813485425e439f93fe25b409c9478870b42e44d542539476194453841f789720af44f341d3853a1da42838967129a122c18783572cce1652062c6b10d6a146c28383cb09621c9438881b10a8a14d4297873107220e141c781f71f5a3ee46f08fd1097212cc3058f1b29a2074c2b594f11dd2227451a80c50ae61fcc2c88773107e18ec40d41f78a360f2c38881f70d621ad42588391070a0e3c7d48fbd097217fc78b94d103a615ac772889d018a1fcc325877283ef180435886b5079604641c2864b04a615ac44d81f684a718041e58385113a07de3b98855237d06c608c8515027e25342b081b083eb19c47e241b1827e0f0c5168393072a160c2a185c70b8219ec3388de682330e7c08c813f827e06c41c88ddb079e095c6f141b18b36174c204413f871e375c2cd8fb482330e7c1e585c10b720e4400e8015071e184c12b81191bae3ea47d58fad07ae3a8409f82530b2a21043d79089299a424c9c680350d5e07d40ca81c1036e3e747ad88731f2207dc94e94a71f0a0b940d841f7871e04641c88fa9073e184c12b8fad04a6165442087af299a0f5c75083cb1f5604fc844938d21261abc0fa81c11f3a06dc7ad88731f220aec094824928be0b7c4ca41f58c9200d409480bb071e0e447d48385003a005405180a7020e3bec03180ad0c4a07d4005812d0256241c9f588f883eb07dc0fa85dc84a704fc08c838f07223ea41cf861304ae3eb41eb8ea11f560f2c1c2801d002a227c47081071df6018c056852d014e248c31282531e2a00d49b24253802a00741cf83cb071e04641c88fa904ae3eb41eb8ea104a6238429680a713e604fc05d81c729a2133425a46258f961efc90b92a70bbb3e441248f848a5b02644c2425382320e3c1c88fa9073e095c7d683d71d42071c1599569149e14b41298f148a5b009c00a81bd02c1094e0998513124504fe08c838f07223ea41cf861304ae3eb41eb8ea11f564ee477187af021214b208cc39f0c26095c31283d1079e3f047538119017604249dc87af0a5904661cf8625079e184c12b83cb1f820f4475382531f461cf400e80151dd200e431785dd23ce47040518f1b1ec2065408c813f0a5b21042ca88e0827f14b43cd813f0d3d17761cf8625079e184c12b83d11d4e3f040838eff0e7a3ba431780390b8e17042dc85cb26d21e5c3fb869f1082217c2ca943508d63f3c34d867f0c92177495c83a32ad227ca34fd0890a5a424c2f083a28c5f171c2dc8419084a198c7e64253803a00540e080a3014e041c129824d1dfe3e2cb388f968c4b0e7c1e583910c263edc12b8fb91f7e0f747518391003a005438887290e363ef47cf8fbb0c4a029c8f985131e2e12e44bf46258d3a17fc2eb81c7072218947c382491f2618bc1c8801d002a479c8e08f1710e63d72317c3910212041c77292c31df918961c88027002a00fc15c92d70f7a21ac8fb86bf24e23c5a12bc39104ae1c947df42578c4a0f2c2e085b907a21c9475787150e3e1cac7f18fe10c6e3e9c12b82511f1e3e6ca65803f239a1fbc96b4625871e1c947da4613873e174c392860787220e3c3038fa907a63eb2303c3cd07b23ee22e9c391071e3ed41e68fbe8b630f7476044b58b8e17042dc85cb096a22243c294cd025250d41af820d291a42ca25ac5c70b8216e42e5938d0c92142ca1a441d8b6253321dac2a506be4b4a134c69f04d250321d0c5590fca4e321cfc5d3083a181c1cf83a1038e0ed425a8f190a36534225aca4f026a146c49143b5883a181c2e98a4f11c20ed41d0835d0ab2071c0e2873d0e62171c2dc8027003a0054011848d146e15bc331840f261a194443f88891bca1e1485694cd0ae212d440d4607873e10262048ddf0b363f2a2fbc37b03cd174e28883a08a170834142441d873e156483e850b083a0ed41d0838f10821ebc844852d299a4ee4849938d025202ec35786492a36114424688d68a170ed428588410f5e42249dc84252719142e1cf855920f910761cf8595076a0e84420852d0c0d) (ReplayFast.packedGroup 6 0x45241c1496183e607c44784923823241e4494813313f1241e29784d091c30dfc14e485f88161472309c54b0a922902129c56b215906fe2b184d08373000494e415782ae171c2dc825313e606fc1b181b9124607b44708961277e15b48a885cb8cce58422d2c37703024b521c2d3bf22a2241a0dfc1570372248c0f688e112c2094c4f98361277e171c2e085b90b96198ca1a89cd01b242f20dcc38502ae0e0412989f303720e441c7851b144e169430981bf1101184e0dc85a5064a0e441c7897c8b4b0e441c781c1037a3c9479583cf1e4d0e161c8850914be146c5138715076e1c949e4951929a6415a129c1570c2629c4129896103da248c2d286b9070916960ab825312c207b4491838502ae094c4b081ed1246238430982b3037216e41c88027002a172c1c784b10dbe05a479f8f370b4a146c7978a270e560f3c7a742538566238442f82531355217e3098a7110be293c2a881b90a12297c24f92f690bf217c47047998e6e538a309c613056625ec86c83690b8e16e4013959d0e9a23848a8879892f7184c22d858714be0da483d8a4f093e162453a87330ae206e428d8a27076e25ec51d9081135525ee1c8838f081e0e642a784bd1c424afa309c15711c225840f68923056625ec2d288e10c26171c2e0876924c21a7c8a545a586120c2c2d2461392c206e430994d32a323cb24bfc22f063a0972440c8812c4a3ada4bec8811e5525e635c8f1e84a7009c00a836504a50a3e158828e923b036c227425381b256f40b381d482af094c0ab835714e121ce37092d482af055c439896084a7055c4b0825310e723848a889aa84a72384439825311c2055c42f896084a70acc538815712c2171c2dc85cb149e1b7c35c82530ccb171c2dc8393071e15ac06d84550ffe1992439ca7111c2055c4b08393071e27cc439930d147615ac06d845528121924a1e8a4e90e727cc445878714e2247449181f7142221fc44688730b8e170437c92610d3e502a48ec15712c20d840dc85c70b7205449eb891d0cca566478e4873aa5e29d2129c66304a63f520abc11914e2184c0ab897f14ea25f4491897910e525f61aa81b912fa07344c2d5a10f5925fe0ab811914e206e43b48f2292fb154c1c2c513149d055e08c8a710c260d540e381b90b8e16e44bd86cf11c225f40ab8a4f0aa607343d683852b4229d43b49389278214bc33389850132454c9e283430e2a1d8a1c2c6cf070925f60e3811914e225ec3678613004e005449181630aca211c9c4871109fe29d452f897d14220a944c29153135525f6013801d05ca0c3c373816f03263da24bdc027002a05a4289816092f30c3c1888a1113e624e6152889c90e7184c0dc8f128c27184c19189848c270c244f98985064e0c744918a110e521c5c30993c914e9184e1b781ed06aa559caaa855314be13fc52741b991c206e4491861313e604cc09b8961149e217eade89aa8c2704a4309893912c1184e0dc89230252217c0f688730c2524e61b081d501b226aa48ec56b01b60772483c6672605227e1b481dc8d0b0dfc9a045a5942226140c08099038506e647081290a12146c2898a5f144e293c24f81b9263a14b45388a3b0aa20e6444f89f309731ae425d8823110a522a0dcc1b9063e144c52788e1025200744b0813906ee4d240c089f3298a03ec0e18099262506e62898a4f0a36289c2848a5f11c204a42dc85cb142212e44f9813912c24c7453886df03720e6451d852d8ad64c5a0dcc6b90a260e441c785a5204a06e438b8f7109b640ea25cc51b144e0e441c783250a5a06dc342888109723fec3928ffe8973144c527851b144e142452f839109720edc802871f20051a161c086848a5b0c9447081290a5a070a44fd3d713552276367889b86c60b72441c2a506f24f4a440ceb307ae0f747fb4873871e0e5436d856509a11a16470852d0a36289c2848a5f07220e3c34283b71f511a1628d8a270a26293c25c86850e36095a434c3d11d4d1a161c8838f1d563eec1e88fb08b4b16e42e5838f05660c2c35c86df1ff913861c9838f0cc2037487044b386fe506a22dc7350ada42b2212d3c322a50e6e85a81cc83ef0d5ca4a40678ab615942b180670b8e16e408c8a710cc63f6408c8a41071e07dc2128fb483ef1514b2585452c11019e434887311e1008e0338545004e00541c7816303ee169479c839b09662204434859d0aba3d2c01188691b820e447a18dc30b8e1704732845908b611743e78f5310521a149e4837f0dc2079c0b684f109c21892011c38f1e72005401180e91dbe1084468488191e2009c00a816310e60e3c79c83911e86167428a8f4b079a2532434c1ed03e2248a2d2c5a510d212e44d148699272072400a838f00463bbc076855d0886217c241902e8b4b0e6c2d28869026a2292434c8ab0b4b1694434487383e625822d2c39b09720e3c0e481351dde03743fb81f11246167481784790a2a24321cdc95503da245a0fbc1f70b4a0e6c25c8a2104af0e447df8257079e3f4a434c027002a058c4aa88f1126a04dc4a187f986461fbe10682de8fcb43942ca45a5804e00540b18f2283ef07dc013801502c61f9479180670ad2157c2a287f710be1fe42d28135097223e43f7836729ed169642f83cb0e7a245c4d1813306ce1d2432487ef0b4a1f6a3fcc0670abe217c2b487f707961cf41c7847b0b2a)) (q (ReplayFast.packedGroup 6 0x2844241896d0aea54bc2898897147642322e5d2fd2639171e07d934888c7146c033445b9046202a14ec51300cd06c62bd8733093e151c2c6883f111a209c3aa875309ba0cd4231413f827e019a0bec51900cd04fe0118a4e80cf019c0ab81b10ac204fc00e80150b0642b428a80a3119605f42d087f48363019c0ab813f114a22ac0f689fe80cf019c09f961a80cf019c09f802311d5019e09f837100ce239c2a5835727b248f442090890d161d0a033c13f036222ac0e9845b117222d4457806721a21654462883f111a399c2c388da80cf11dc14e8066872b15349ec914918c106c6011813f11d606c40e38027002a0e540b1854d027e07c49ec884110961ebc3c3891718c22294184835529b20c3c4f38939141106c61ca802303e215340e3879303621e8a1cac13f03e20464473854d071e0e542b286cd09a241fc09492691081167e07d837b21f5133e1a983110705094e1bd884e836343949ec413f83620f2c09f81570046133c28e82530ee2095c0f984e111fd094e12984cf004e4364ace856d22a2036c2e344e18b0e250a267c13f02ae06c412995bd099e23e412b44cf84a6159c09f8157004611363b890d901b61ef2129c253027e055c01181b112c225b412b83710e4a181c2ca92f3107d094e09f8157004606c41c78395038e15344b0825309fe29ac12b85910e3621043d79079025213442b2877084a704fc0d88157038e258401182570e4a181c2ca883f108222343d790792a5e133a09fc1b10722140c286844d14be094c2cf855d0b3a25442e587f7027e138423c90468b9704fc1c881ed09c2244423c8f3a89c30edc31244cf926204d452d4253889a297c0d885831cca140c1c8813f215a18941a39199076e36d41298d91039224fa226c5830362143401380150ac2425c85683472332094e082810302f906c622682530362055a195c5810ebd06c628a84cf036228aa129c023089a172c2978571129a319412987930ffe26da129ca1d0b22008c2888a5b126221043d7825318c6536c4b6425390821ebc41f888d09c2094c195896c98cb28741b8859125a220fa631c0270ffe171cace4c3f8ee2532250ec5112bee094c51d494d8046113451689c70a9615342a48a2b129a4c8450e49c786e22706338923c8b9711344a185cb1381184e8728a7a8b97250c309873508b642b42b485650aea172c42087af11fe24fca6d89c68c27008c309883f111a54bc4ec4613804615d42c585cb04a658cc2c98771187d172e30986e2889b11340ab85cb0a5e250c0f988fe8b9725843ff88f88b8f171c2dc85ca84a7123412948f983e623e2226c515089931861aa860c82fb0e441c7817c98bf4c0444b4c5381b20a02195d4d9065647144db4917895a54e448b4a4994b629247338a0894d715dc2b98a6a987f074c1c88fbf08ba3f7253dc1ef29b129d63bf874292ab417c347905892a316742b0855d12aa25420bec17d1c6a35dc1ed8e2294e3160c2d14a5f804e005428c850d02c5256e2a8849f026e4bda4aac391071e1454281850d129a256c4aa8399076e11e480e4a5580020a02527c51902ad27fe09f8515119527e607d94e4936329ec4ff91a714b5259e1b9913e929307bc3f284ac873f0e7c52d491d9d7e2474765494381f6487a20fc0fb2a010e4e210841f1dd5094e1c9838f04a524363b685a28f331a9c7c741d3a9a60dfc2c48799004e00740f3890d03a51e66a6987990b3e074a491c30925a924761e78ed4921b1464ad743c38786074a478cfab1dce3f0a468d02f208e0f3c82e48bf825202ec0e547bd8b8e16e41b491510cce1d3c38d90ec8c27511c39a86128f271e4c53d469f80020d341a08282853b0e4c1c7856b01ca113a129c56b1239074e0ab802386fe16245088027003a074c011869f28161be492f40238b8e170451b80230cfe031607d926080471e642a2907f1082422401187370b12094c22d88d111ce22fc986406789122342011c37f0b122844013801d00461da44fc402383a61e641bf858914221cdc47880670f32151483f884b0f0e210484487af0b12284439b87a312ce25541ab81f70e82469c4a486af0046250c18c80c51105019e2a2907f108242242b1829d00ce079c062c71b0e520074013819307261ebc84480c5098a158c14e811912460a9416e835f13610a764b3940512a1031684487af0a8a162c28e856f0f4610644b3895506ae1d04062874283a70dfc2c48a110b160e441ca86f709fe0a7428384f9146e1da40c8869f121a23c43de848b0b2a21043d787a303a625223d1c7a320f11a7e50885c70b8207cc930869f1149243628387370b12094c241839507221bdc27c819106fe0a743b48a311422162c2ca884b0f0e124c4948a01121a07dc5154a21863a4caa4f0c9e11456469c51049298c0e0e441c78fab1f6e0f3c7e048f19252046447848bf86aa0d5c1a988ab11ce53e445f462f8c5e452a520d33b2a71095e1c782571f6928465208a108ccb036c86c86649483171c2e092610d3e28da4eac93f0232275251dc54d0a8e255251bd14b0e22502a513c4892c8d28465188a2706fe162428d858b0936079c0db8a10946b0f5c75d4a118906232c1db8a1094631c9438a93c8944f142446d4a1187220e3c80e85b1207927e6ad781e693e7203442249cdab5e593a4d5c3b708d925f6408858c92f7) (q (ReplayFast.packedGroup 6 0x1a3c6f141dd8206114a043c6990e390216394805480cf19c467d405580ce015438b8085010e36120e0c683241d021e0438e4507ae00046fc85d9233a00046fc803110ae022688f8848810b39e402a834d068e07040ee806d010a093417b80a9083e504a042c0871c8a38340368055038200046fc8223011238c434c8e5500fa36740428208811301b40e080011bf217648de8e7726ee1f0c42b811d223e02246e24223810e39141e783d31c6239549b88da683bb39e40438e4500020d341a0853b068e0d2c29f8dcd09f2136c0ee8e0d060e214c17683cf07a638c472a9371050632720eec0871c8a0154126806f18ae029c1e780471c6102260008df90bc61c8c73b4087810e022488d8dcc811314ec1a39498810f0e3c033c0671cbd01f608494b680cf1cac02ace1f00ce361403e80871cbe01540ee80011bf2176401883d7233a215c88f824480ab00046fc80871cbe176403e80551c3e019c6c28e790bfe02248838e4507ae1a9c8ce81950342069c42a8dcd1b8a459c08e922126fd02260438e790e5a397c70f80011bf2019c6c28e0d04c202240ef87c507ba447c718915b226a3712043c223002a01f402a8e1f000237e40338d8500621cec1a5853f0e3e39dc96b87b70d06022470681fd0c2e47e4121407d80fa021c72291330c460d1c1a596392715021e00a807d03fa019c70f80011bf21cec1a6873906820d2c0438e5f0c2e173c2f485eb0bce57fc73b921305060ae464542458722082a043c0011bf2019c6c28e1f0d4e06a46f7407d85ca387c0008df900ce361401883470696383417f82fd09ee091202ace1f000237e40338d8500620d1c1a5805505ca01f40438e0d05fa01ec122ce45239a1f1488f92d71cee1c2c1c8952b1cbd021e29d834700ea512a03ec34706960bfc03c830080ab387c0338d850e761ce429d853f00aa01f403c8e451b9a06840438e7909f20bac26d8c4d1a5e08e490983d7230617ac72f408780fa39146c280011bf21c543538e5e80ab015473c808703bb1cbc72240879c1a015473c8e1f000237e40338d8500621c3473b92d7010b4a0c3db40559c1a015470f80011bf2019c6c280310e761cdc04387c5223e4b5c73b808500e601ec6d48e45048a11ac0ef8e7327020982042ce1f000237e40338d850062383402a80870f8a447c96b8e770f9646d46e68085048a07747224245a386484a0eec53b068e01dc0f540679c3e0d3429d8347069614fc033806b00de01c403682951c1a39146e682fd05ce091473c84f909b63352033c0011c3e0d041a38535069614fc12b8305053a1c5438f82ff06020b6c9da8251036e46cc8f98b4b0082371426881dd00cd0c160008df905721c7c73b429d84ae000470f83410a6a0d2c29f871f1cee0b6c14e91f3111e371471884d123d50a7600a87151cf21cec1a5853f04a247e49b78e0c84af387c72f829d060a095c7224391800237e415c870d1ced095e12b838f8d32395214ece5f000237e470f8347069639e439691bd1c620a741c7830107224abc72286232c710e460db80011bf20acc15b8dc5008613348ca438fa37a38c4000834d0e720d0439a83911b8a010c0de84cd071e0acc36f81670bde04741418dcd05d60c445ae438f80020e3c6fc4391800237e415b838fa55e441c722429d9cf200046fc8e1f06820d1c1a58e0d04ba0bfc17491f31b8a0b6415b8c3884af095c88f88572cd21a5471893711cd5095e0008df9254e456c6ce8dc50212479a122c001185a1c541224225808601b40d780a284471c5473c41df868e0d2c3708d9a83a70484857833b03b1072e09a81ca82fb005414382830162443a0abc349067e0b6209fc015019657aa08cc01501a647a2052c0a51eb23a7c0cc8f12814b3c3474081971d25019e11281de804700542f9937c803b55e491a4015853a04fc00e80670a1205f40ab8a6b004628ec1e18591107e210444687af014a4bbc37080150ee624fc0c08a21126900561e1817d02ae019c2848a6b004628ec2c8883f111a007442087af10961e1c05292ef0dc20dc43ab835518c241e40e78309025202ec08c837703020c040e192d506060cf41a4801505022654a9c89a2802b16e400a8249044504661e187870176318418481d30b822924a9c8607113a0d0c1a487a51cce2664a1289be814b28ec1e1806712da0e7c83c83250d9e04a416f898b041a26da013c37703020c5c96a401d80ce008c284817d02ae04640c0934906ee0f0c3c98a6b1476009c00e80150b220c7c41f888d13aa4bbc07d86e125aa28840b4851b014a070a08cc3c30f2629ac51d8591107e22343b9811914ca399c50b402382fa055c03380230a12095c2318067263a06cc0de83690ada4db41c7815707860e44388844d0936120c4948f5f1f923edc26d8a22871f0f0c033819507220e3c7da8fbf1d5e135c7e9460793da399c4ef425782fa055cb0280670046146c1e1907f107e223442090890c0e1dc412b460780ce05f40ab80230a1227845118a2d213a399c297909114010f0e0be81570c0e0a741e186652bee008c2ba84830b1a2104844862513b2019c0118607053a0f0c4a180fb06f614bc0f1909d136206cc98e4625aa5e0f0c303829d0cca225c40c85752bee4bfa1e1c607053a019c1e188d70a12151c5358c5f0c0e0f0ca9788ea8c0f019c0be815703e2) (ReplayFast.packedGroup 6 0x1dbc2e68025095e157c39a88c6937f04d409b8940918f17240108a710b324bb21e3c515118e1464012850d2b3a1454009801b014626fc2e18503078e16ec1d88167114207ec45d813713aa229c4ec81ed1e2d27661eb83d11e2a3cd40d4872b1e4927567428e831cfe0f3c744872b0e3e3a0415c8e8c937f14342e680250a0612bc3b7855f0e6a160c2a188d30b9200844868416830f061c8ee49b7912e47124d8c35903da559a4d1c1fd03f60984499499986160c3c48149958026009410081fb05b60b6436a816293171cd41b490be92ef249418889f485e70a8c179496d861656aa4b0c47d2231025e04b820f04b525462dc9260929b08bc897493f959a194456a49398536107c14a4935802e00340744931a84e5332494c249294d245e33093f8922310a429584bc921b160c3ce48ff86f64662239c3b708e523e6139950e91d70dec07d81e28967162425948e786f6213a46dc5811219235e0f494c108ad1d4e2b987a488bb007c00c875e88b31ccc22c845d0f9e22443a948cba95600448e0477f8aee151c3bf91a6897f485425f48b984d622e2462c26b21f622e614a90bd00460a0245ac3b709bd0e6e1aa839b18c122be2c187f091570e6421348a58b2627cc213488f86e2214e0f683530ab2559a427c583233200540f340a18b02157c3b180a10ec909f61b893cc84f309e413e834e8e971d2c2978763217e11322eec0750bb920ee058804900291fee0f487f78676076a1dec5bd06320a942df85b307791fd62af858306d2076417a93552332079c05880148d870d9c36193f521da195c04340a18c3243b431e80a08f871be49ed47bd80ee44520b8d21722f205c23d2c5470b211e8e39b837f215d1e8624f857309bd1e762ae848f0b4518fe0269419076617d43a740bf8c7e02cc20b4015802a02fa3c9c0152a991e2600a96408ee70054b06475f802a57c23aac0152c751cbe00a941c8e3b0054afa470b802a51b2381c01528611bf600a95cc8da30054a2046c9802a575a353c015289919f600a95068ccb00549164625802a5692303c0152a1117ee00a94028bdf005436845e9802a20ea2e7c01528b1170600a8f508b730054a214541802a50b227bc01524ed135e00a909a899b0054a414463802a1c0a22bc01527c1114e00a879c889b00543fd441f802a4df21e1c01527790ef600a93ec871f005437e434b802a4d4214ec0150d9109fe00a90fc847f005496641df802a48aa0dec01523f105ae00a918682cb00548be40a1802a05aa043c0150b9d00a600a80288013002435f408580e248a202ac0550e360e3c0b2827f010a021c0de805503be16841de80a1047e35aa050c53b068e02841a5800106820b6c29a829c877b189c000825c871f021413f80870c4e000412e838f24360ef21c7c00106960d0404282db00aa09fc0438165037a077c2d086270a6a09841de8245053b076414e8bb103e23102122c4cb036649f20efc1df047f5a541de4229a53e114c1d6421f899644b20efcc4b0c4e0914000853b068e097490d81e6837b015438881bd02ca021413f80870c4e00041a0834706960bfc12e81df1ba2087c03591f305b236b46e78dd326d637b210fcc4b07e2087c1ef8228843f0004313825d06960d1c17f821f1add077e6c48054837b021413f80870c4e0154000834d068e0d2c388871b05fe097414a8dd11ba600041a5834105b630b400082e91bee39d415c8c2a82cb021c13f808500aa05940de80011ba2373c6e98d9f0bb20184847823e837b021413f80870c4e00040de826102ca01546e88dd303be08fe3888dec8447152c2bb8a74837b021413f80870c4e01540008341069601ac12e91f303790596043827f0c4e0214000825d02c906f616c8c3b0e360a720b2c9770a760d1ca6081e7068214d40b28c590a322d3c0f68bb5156e07640ed811d023105960f981f1169e2ed40d981d8810f09fc3138085000214ec8838165010e06f4132838f00f208fc1119091083e2d3c0f98c58844709fc3138222871f09fc3138085000206f413281650a760d1c1a5838f00ea07aa0dec08702ca06f413f42238446059422641bd889a01bc883968b0d1e000471e8df30bb2467442b911f254e1e846cb4087837a015413f91070c4e0f0c2d0850d048a45b42f88086889b1cec39b867c837b015413f91070e6a1cdc6c08c4a82cb015488387350e6e05940de8771083f00041a58341010a015438d82db04fe1cd42d085190a0614346258b4f18ae315461d895b18b50e4624f81dd8aa24bda0dec34702ca01541a6853b037a0a6c39a87370ee2146407d80a8837b05dc0f4416580aa021413f823104660e441a6834705363624313800104ca08bc1a583410e360b6c29a81dd037a479c08181db02ca14341e141dd802a02141a080ef0e721cec0fe85cf00020d2c02a871b05b609fc88385410a6a0a740ec83c30a32143420f85f1008e028c0ee83ac883f189c00087350e6e17ec12286491a2634546818be706e60d742be86990f110f0e02a87350e6e1dc21c8c0150e721cec0fe82330722173a1cfc04707590e4639b90ca871f49ec180823e835f04740d7804308ad0c163c382fd861654d215ecc950ca2323213fc0550e4a09fa14ec001053a37c46fa82bb1b5d0a768b782b9057a36ca13fc0852d01095e02d9656848b47bc13f42239bce)))) (q (q (ReplayFast.packedGroup 6 0x64c18e86b5130116ee4bc85c90b7607fc0fd891313220d94b03828101ca198a18dc31b123d1cbe1be834e863725e40fd8909004224cc1aa88e30e5e0c244f988ad06362302397c02111c623cc49981fb0e5e061c48c88dd0d6a230248cc355142d24260ff81fb06ca0a0407296070b9216ec489866292070d9462948ed806e457c8b148d39226249448988d3070a2424489897713fe240c8a888ec9213240c19388ec870b0e1419d891312f20ddc496890906da0cec0ff81fb131a251414080bb123124b648989791276244c492d151123f25dc4b749099212247c3678974923f08040fd830912120b6c4ba4909861207fc100897713fe45ec48449199386155cb1748d392f225c21c2c33b12260e144bc8a08870b39a448183850026009410081fb11da058c791939711a50e1648985c90b760e12489c02113160dec45b42c386160a8c16148fd8d9e42e2458c7af10824f92401c4af100503a626091768043004c01088fd116225140744903a5f60d0247ec1ff03f622c41b382809177153483f46b5830e264449b837713be22ec47e89030dc2244c49683712ac21ad2489c88f095a5984533490383fa080417f8307061205b4630892d026624c247ec7e90fda1ebc40c84ad2182246245dc37703fa080437c93c90e520bfa0c3c1690b8626440fd894113de27d445d8187107e2104425888d0f0e277c4f4857306ee23f44fd895328be0daa47ec1fd04024bbc63086e106120bfa45dc9db11fa22ec48448fd86aa54d43f68819030f13fc86089e882d326441aa81fd02d207c42a688fd14a227d4a9c87af0fd221048608a61132a559c1c1892506120c2c0c38a1291fb07c447e89e51176234c48190792cc61ebc4f487e903ee277c4ed48bb92e6280445d48fd83e255a447e854d03e2234c489907913621ebc1b78841140a43044ef8a4491fb07c4ab481fd040223f448f830b132d247e0f8956906aa07f4100891f2a6a265e9e38a04923f07c41aa81fb143a1fa247ec1f12ad20d540fd8309063e28144f9899e82d3009400981690b86264453689ef149655a409c88ed11fa247c46e80991301170e28185c2932b0dc41b78a771332284a479c5050b851cbe1af89968b9b1c5c38682de8b8723cc1bf85cd06821cdc2dd85c304021cbc3b6914b0b925934458494d862a2532479c34111e60c2428c899506be0cec0fe81ff131a55dc14b4997840207ec47ac2db077e0b62479c5190682170c2e688f30e0e0c644ca835f11ea26cc1a0899506be26440fd89ad06e20d542ac8a2291eb0d044ca835f11e923ce1a08991141a0c8c4cb81ed11e5265e1a08025003627540c98991132e0d7c4d28a1314c229dc49286e7298526961a08a19125a26945334a1986e228924d2ca1902de24c410081fb025204d417086d514ad265e1a089d5132226944d9837106aa0e0c3f3888d1cce265a512c355040207ec2ac89bf28020e6a506c02500360d044ea8193132a0cec5064a23937e44141cd4a0d8b06079a4eac1fd0632258c18149919322229a4d3c35f0511266e0b691c8926724cc50088a6932325e449d493783fa080418f93c691eb23d40f6893692ef25dc19389ff116125064a081f113dd23b647e88ec92ef25dc19189ed12f226324bbc8b112ee0d044d3497793aa25dc4c888f5062207f40fd8a0d2aba097c18e809d132e266ca9a848b2c7d283639587251f4d27664ec83331fd9279e1518fec93ab0d0447a81f3134d27362a5948a937f539c1c149b986aa5384a6d49a382da137a4ccc37703fa08040c8939e92f307f40ff837b12ad25de1a9899092d31c5c9e449538e6e0dfc85f48d392a6234c4894953937e254c4f2489f8ada227a484c99913b60c44484495781f60a524a2c66106ce581a48fc94512ae23b648f81f111d9255e4ab832703e224ca4abc327130125162e185bb0026006c0fd8945123e070cb18851b076228944ea8181141a0c2c79283d11e4d25160f888ed1346070c284816d12ae0604518894512d2257618582a3231d234e469890291fb07cc0f6895c91a704e447648c7834a39ea1e3c5c90b7607fc0fd960727560a021a0c34111fa14641e38a2d11410f1e1a088fd0a32464c51688f4868323f41a08519078e16ec00980250b9a058428686df118e234c4bb8e65137125de4bb813712a704cc4a949779e3e1ae44e689e691a722ec45388d3026625e24b1c1fd0036009410094ed032523f61e388e3144614341a080250a32004c0b083c712ee27d4492896302663c4c47188fd0e522432511c3c7145523f61e38a3d13ea146449285bb00260ecc52881371e2a14541cc8a28868314641e385c9002600942e6802111fa288c2b0850d0a06059c25781d9068228b4471852d147528b62b08013004a1464286816703b20d942818a2c9477160c4014a2d9322267c4ad89a49457464c4d64a2391fa28ac0f68a22939b1db44e64a2b83da229a511ce65127523f628c88a11cca23f2080c1e706f60402463c519118e244a4e6c01b004a160c4e64a1d8f5e42243cd90a11f05285e18589f2942317242dd908106ca198cb034a0992e2280619389ff8132576a4f9d45f2a6d27b60fe8013003607ec8f2955c93cf29444a9888f14ad27863b688e093bf07f4100837703221bfc18349d9a34e427c26748c7878e240c492956911d90f1e2868503078e) (ReplayFast.packedGroup 6 0xdc7cc8fd100c2188c14891d080773f440179371040d000e02b80031d5a0fa41fd805e8007015c1e580031f1a00fc7e88f21007641bc044878c810b00fc041c6951fa1015e0018f8d007e3f440418ead00ae1a5401591d51dda1ee4042868f07ae00347ed92251f79020e023808501063bb2042c5d9015a23b434a841923f600aa041d1d5005f1a5401540039e4217e40018035005e3bb475680851f7a117c7e483fb10f1000e2fc805302123ab40b8824900de000c04181b882e3042475685f9007e3f447cc92170f8a1e540428fbd08be3f241fd912310f210649b48eec810b00fc7e880850c360182084c5f900a600fc7e88f211bda04240d381991f4a3d9c0b88f99242e1f2c8da81bb2caa3f241e583d70f6a3ef4275829282e30bdc1238fe900f2090c041cfbd0c3a020a084c10902e208ac7de417180a61a5422f802b26e63f22084c1711f32448c8838fbd0d2a117c015843d1f91020e2358fda80bf3ef422f8fc8807f1c947f14037806e3ef402f8ead007e3ecc1e28fd1040e017c75680371f7a00fc7d983c5010502ce27b8060807f00fc0598fc8807f00fc780805f1d5a00dc7de86911fb60fc41fa8258816700fc780805f1d5a00dc7de92ad010713dc7e880618d1e3f6a01fc05f1d5a00fc01b8fbd00e201847e4869923c23f42030c05f1d5a020c776806101de00dc7de8071044e0fbc27b807d02123f6c14c860915ba1f1488f860b0056111456f839915c2140491d408380c2179402f8ead006e3ef410480ad0f6e23b434184210c123f2427b8fda80bf00dc7de803101063ecc0d78fd10c2a07041ed8fc90f824ab47b38f010166017c77641c181063ecc02d87ba835f020c0d78fb28107016c01b8fbd03823f440418609242e3f6c78083f104570f8c103c6991f91020e01887c50d06447c04192a70c160f2c77691d50055070601b8fbd07ce17ac30a805b03823c041f88fdb0c121f2c83a9639236a3c840408f66838300dc7de83e70c2a00c4b1c8f6727221cac7d240b3806e3ef405983ec835f016c1ee81c08167016c6f687b70f7e1a0c8da8609045641bc7ed85fd07960f6c7e480b307821c84b3784430925017e10480ad00be1eda01bc203080206bc1e580371d5a00c41e88fb30bd6472c790872b1d5a089c7d2825b034e47f49008fda806f06bc200860f00d2081c7d9803f079a3f2401b91ab1f4a08ac3e2911f25ae2002103c4010c1e01a48de91cb1fbe3c8494085e2835f100410182571d5a081c7e48037080e06bc7d99371049e0a1456541af8802095c75682071f92101c01b81af05cd095e3078069258a095a200cfd108023f443078203044e0f2c1eb83d3079e3ab47e48fb3006e177c02393a9254e01ac3db8f010d061de22efcfd10406089c776840107960f5c1e78ead1f6600dc020843f275224d4a8f92530ace0d9426581d883830704041c0310f16020a200c5d92506496a103c20704b31a647e8420788be3c04035877d1dda4a0c08187b707da3ecc20091d5250e00ac12c85df0c163e9401d82071e420ae489a8fde8efb1a647e88fe30e324a0c7ef87b710b900de3078109020e3bb478080370ef21f1cb3887c508323ecc88f925110923f420d7c1af1e421df4400c71f1fbd06be3078069035e1f1440091d71b964602173d1ab1ece089c7d2830305ce2bea441c6f3055a0c023fbc00d222902ce059843322851fd61b496188f8707940f1852f0fed1ed61d783b1087710ec21784c10a851e8e008800d03251e1602291728ee731145df8c7318de2d5c3aec4ad21ca198a11dc3710aee55fa088c75d1cca09ac233837521f60a5411d810b02224d644a1924d24c24d2429785390312433486593b7017224e422a8029012a124a3aec37526b209ac14a823b01aa0324233875c83a304a40e8475d8cfa493211bc37504d60a5411b90fa8d6b0dd4135829504761cd41b386b5231208fa35ac3670e6a0dd4135913111890e6e185839a869b0c641a64279800209e2331c1ef21810b462c487a28397154c0e5403d807a0b422d8c3d90b61181e18695548b9f262c3fa445d802211722e4c1ed29b5170e18c88828b8315a4a574187868a061a21cc76d0f8502fe21c80be8b7719649ff44f787de489a266c0df0b9d0f1ea60943e870b4a142e0434d86ea181a1a0d5d92ba50c6e1b08772858b0d4c9ae4201863213320ffc5892bbd07f69f895fc83f7000416241c786ce51ea0c3c34d09ed05a63b48e6882c3152c2a68bbd0a8e31ac4c396131582036c9ea940916aa14b49df8c4303e6056c19d80a118ea0dc4ad184ce8143471c0ef9260804b25ec2c8401b8ed60282009c91f0036004c48f8a1102c200944a9957a82c328441af802512f228441a088dd03e2229a012c93b03e2170c4e4401b83fe080446980208027004c48f8025070a006a012c1ff0402008400dc01b116d008639a9594803707ec0ff8903078e0d7c0c383c706be07ec0ff89030b8626444e889c912321ad44de4013923e0c6c4bc8013061227b4456401392f216ec0e380210b7625e4009833b06da581c32480eb11c5004e2dd81c712f207fc0fd88e30ab2004c324938d11121e149dc80bb05020d7c0c38ff31141004e0ff81fd052e071c2e18013003600940fd8285210a02ec0b08169030e4ee43da888b21261abc8d0877109fe1d743ad81e712c6)) (q (ReplayFast.packedGroup 6 0x14b2210d34308e90e8628c87c70842160433583a10f3a157424788db0a1a1f6c4b547798eda2432335c4210a2a143433587788f3b253c286871d145d16063e383a1121e123c2ae85151216236c2c0466b89021efa210c3a1071a1084487852d26424efc094892706c2241428681dd1229160624087bf125d108628685810a0614542108a1f148e29642bd84810cd510862c0879d0a060e8434186650e5210845318a330aa220069df84b906c227aa210c583232615841d08515070e0e24269899d01b614b49df866d0ff60cec21080f700a2010c88a8ff71d7206a47d4479d874211dc24787bf148516062b083a107120e2c2c0876d0872168c3ce850d0a06280c23b8a2f146605bc9fb93448fef137c3f2c19b07051de63bc8a1e8fb71c7452c47c78a32145446488a309021efc47484391186160c1c6838907160dfc4f0876d0eca118446c866f0dc215e40b7846d268613923e0c76f24691efe2be866b87120e2c33543af878244542d9800d075d1eee8c286be8f6f1e1c630479586ca440c06681d901be108a25cc387071a12e23bcc94b0e3a242a364c5e9255119f68e483c7282e450a332c5610b06143428c873521b24c749aa876f25f6059c98180bf03a518961c3838b0d91130e534938913d50e8631283a10832145433e84c312d60dc433244c38ed64c7c8a593c90c32125cb26863d098519f631285cf06f60dfc1b689d70ccb0e241c5847d0afa19948e24625884e0e844b289af23262392304c66f09e31db48a54427870e0e2c328855506ae4c34443880d08fa109a1d0c41909e2189433e83a111d21de447244f18aae071473284f10c121dac8a593c90c324e548e884c28c13399430447938e660e341c587928c1318244eb44f188fa0e844e944c3a296190c2e2837f23921cdc9e485830abe4d6c3a390af09e2130c25747938af63bdc733460986e21ccc1c6838b0afa18223c7c7f707590e861c3838b07411e3698695a110fd1e2e33886ac8f130c3c3c2c1ed13711df697e81d88d930d5c2aa86c88ef3157c3b581c7116519f62be867c8eab15841b29103088a076238ec387071a17b62a981350bda1722368c2a529391b26328928c8d874be48d346b588fa3f5a353c5e91052137a216c887101a10b2347c829104212f2341c5830ac2168a33ec38907161894335d52f0ccb19c4829462d871a0e2437384e48c4b11f446746238ca24a52307c67108e9182e328938c874319441d046098fc626da301ced7106118063579089139917ee12b81ea8bf317e481983d120a117e61ee83d7205117be152889a85e73fcca5982f28bd30e2c1c687ce8bcb0dd499445e386ba43da2efd1a703ba222429388190f4916e67ce8fa3079e3e7a27bc35727fa522a275c077221102ce08c92670171022604480b289af1754a1c44cd809255cc0b144b58b060e3c0f3446b887a57620e9c1d30a8511963f293dc88c71e8c95a445fa1721dc222bc0fb053100fe12487848027004c01f444d80261ad2050c01301411116009883a8887004c36144238026239a210c013109d006e009801a880f004c4a843bd80260ef2200c01311ad05f6009817c8233004c08c413f802604fa00ac01300290fee009879287eb004c3c443ef8026552218dc01306350fb6009875487cf004c38e43e380261b421e2c0130d910e4e00986a6871f004c33e4385802619921a6c0130c490d2e009834c85ef004c2fd42e7802617ba14ec0130bd109fe00984cc84b3004c1c24257802616e2127c01309ad08060098200848f004c231423f8026115a115c01308990826009838e840f004c1a541df80260a720e0c01304fd06f6009823e8377004c0ef41b9802606f2043c013010d00a6009802880cb01948e741af83aa075c19d81738a5e079a0b8c6f7281504262468114820b0d849df40b387263b8a044c8f10726108a042c54b21aa469a041c35f24dd01861bd802080bf0844a6e405d8ad21d3a02dc76f24d5015e10b870a807f03fc07e80290cfa569a01bc263008a0972001c03f1fa2000c7d9803707ba3ab41ec8fc9079e02cc7de403b896a079a01bc0571f3200fc7e8868f1fb61874042802b0c7a00dc148867e806f00fc7e880370d323f241f58fbd0c023f8c2d0808500063ecc01d8ead006637a46f58f0120de1e343c590eb22ce11a4232866b274a4dfc20c854f093e12648f180bb0215015e01d8ead00b6000c7d980330f1e00fc02b8fd0807700fc7e886991f92101401bc03710b646d442a868300ba3ef40018fb300763ab4019803f1fa241bc78091a90c46483c7cc405d80063ecc01d8ead006600fc9b08fd0806f000c7d9803f1fa2175c8ce862d1f7a00fc7e88603006d00ee02e8f9900de01848f98f2100be3ef401f8fd100063eccb34885721d61f6c01d406180be3ef402e8f9904923e3401f8fd100063eccb348857223e0fb202fc03700bb000c7d9803f1fa2017478085d7242e1a0c42a817280bb01747e48107093616847f1405d807e096202bc0031f66175c0b940538b8a199a017c1b71195000e001802f23963f42017c20707ee000c02884cb253e00ba01dcfdf0e363f8a01bd1071f31000e01f8fd1040e00fc7e880031f1a00bc02993728007000c780803f0076020c0158ead006e3e647e880571f7a0f5c34c805d1f921ee43478eed1fb602c408285dc80af) (q (ReplayFast.packedGroup 6 0x21245378a530fb21f9425e9261142a207c53c88270dce56fa424c58f0286053c0948387071a1cc442784bd103e209c42481510742215436489f090ab050c0a783890f4205b43e1c7d90f85213e1d08a4d0fb21f949308a0714b20cde37383368b1f163c42481d506ca26822c7c84f10aa0e842c781d490ab0e8406c89a8909f213c51f885501a6031c1c288eb13a521561c4838b03ae07540d7852f067605b40f480ef08f64d12427c573071a0e24424931103aa0d94427882909be05b40d7484f870e0e3441084bb0d72264a424c0d3018e03641c288eb131d20c62a38549145d180e1d08a4d0c0627c2067c06b0ad6033c06d852d05c356a40a181db06761f640f187fb02fe0b841c247d981ee1f623f2d3490cd61f660798028819f01ac067851311ca235494286c911791efe1bd825703c51b262a884b88c071cc41c3838d0716154435c8602819f0e8446f806b0efa43649aa88e9019e0f961c291c880d70e84035892107ca151c2a4854b122a243c49386cd217223da1f2c3a112420e241c683e50dc256fc3c088430ae616341d0848312410f961f2892f239205b41bf83a1124215cc1c683890716137c41687830b12502c0f4866f01de11d2351c66b06ee159c0f181e9031214e408c80b30b0119ae07b933e87cb0e844908573074224841c4838b0ce2120c4be846c866f15cc1c683892b7e1b243c08335263501ae335806b02de251c1bb86a307c90cbe1c6838b0b220cdc41f8331065e206a3cbc54b06ae0cda3bec4830f7d1a8e0b683892392078c3be896a80f70dc443e406b89a60f942b9866b00f605bc351816d071201ac50391c906ee29640f1877d86e203bc43e406b8ae607cc0b787d90efa15240b6879703c601ac51f81fd11c91e5e2b981f302de1f643be854906ee280c50a93210f2d1f669f8816d13ee2774035924a8d4707cc1c3838d07161cc42a5835724fe0cdc3f28dd50336132c6d5406b86d24c7411f807700d61a8a3cbc3690e9a233c33088b28efb0d4c1888337871a0e2c0128335066e49fa351c38707121df40ce86a28efb0e1c1c484cb1d711a8e2658fa88cd70f940f9866a8d1f07f4930466b87ca15cc1c4838d09be1e04421862d89061652307c54b0b210f9603d83a112be29341f28a73074216241bf84010b1f0d944d44581838247621f2c3a127e227c41f28a0f0af60e341c4838b06ee54bc44988950f021e0c26f816d03c603bc30743e58af60dcc373816f0c5a0c3415187d885c314e405941fd81ee160203dc3a10efa0f944af807b11be0e84335858f14de1544347852f0a6a07f425c89f083fb12c49518387071a0d84af981fd231a1a8c40f84bd02520b840ea83430692031ca6086fc8d4715ec269838d0712209c3ce84df0fca0674424468f87421ffc4d4466b8742163c53788df277e0d844ad89f08c7f0da42b6863f113e014493a83b30be21fd22c7c3690ada12c486c94190c7e1a8c38d805c80f70e841f2895f0efa163c26984b1106215ec39983a1070e0e34347884f00f629bc2a8879680f7134c258884f070e0e2475c83a1106215b41b4931d26aa4e74758819f0cd63a542a7807b023a28e414e81668d1f134c1d084b10a3a20c41f9868f0af61ccc1c3838d07121e74335881f097a065c7d4483187420e1c1c48e21106235c2427c3a1070e0e247d48ea110630fcc28e458f87420f944af877d0b1e1a3e2a78551147229bc1d0932111bd163e2bd84b109a6163c3f28387071a0e240ce81a30d1e137a2c7c57b0e660e1c1c6879d0cd6207c42d43e58efa12c426983a1070e0e2441883e51c4214741f9858f1ae10f9625884d307420f9428e458f90aa1f921f2c77d1062163c2a383e5109d216e0cc84bc90ab151c1c3838d071206740d1868f0f41213e1c48849066a0ff471b868d1c8648f439481a91c2121261f283ff1ae920c62a3857b0e660e1c1c6838b0f3a19ac40f84bd032e49fa038c0712c4645aa2c7c5470efa15ec3998387071a163c41887978f3a19ac40f8796906312c426983a1070e0e244188e251c420fac28e48318962134c1d0838910622124719483187ee12c426983a10a39163e3be85470af612c4269858f107e1f943ce45ef863217ba3f2c3a1070e0e246ec88491ba91df61d0877d14e6257c93080ef239201cc0b683a107120e2c3ed8a6f268a154425c89f1053a11f451c477d83e61df23cbc19709791df61d0838d07121df44af879712d51df63be88310fca0e8453985730aa20e341c484b90fee1d4c4fe86e1107e209c26f816d02de286c1bb831925a921261f2851c90771e0c9fb84748fef0e341c495bf21ce1d4a3f2c55109720e1c1c687e5097a20844208753074220ec4f847e58aa212e439883a1071a0e241c587e513e20d5c2b987a524fe20fc4258335104e1e1c3fb47e5907615cc3f287a490770d841d083890716237c8e493bf24c205b451c80ef08fa4d123f2c38d07120e2c41f884b104e206c3c384df066a0cbc3f2483187420e341c48a6f14f21e5e2b987a5107e209c4cd84de8efb0e1c1c6856d06d220c42b985470f2e1df2418c3a114e61f6e8e490d9263a111493046a7870e0e341c586a68f8f0dcc37384dd0f024c6a3cec38d07161ccc2bd881a8d930e341c486c88d4f153c22dc42908b612f2335c38d07121a9a0ffd26107e207fa2c0c0f30382) (ReplayFast.packedGroup 6 0x1fdc1a88769085a48d4517442d8b52001424484e4870f10b42e585ab0b52001453189eb0ed2130c9e085690c92180c519435186a20e1c2e58620870f0e1c1c487692a8a15941fd914b279223840e3863d0dea199c2f883c92051188638e8621142a1e4e37c877da81619bc03584bb8b5200142a684ba8c4301ac1aa85a929290d46310877d06a2239406289d286a31c742d4876902d2550c1fd884706a2280c17e89e28efb16a4035800507120e2c23d926101de43fa310c6210a2601ac39885a9000a15340e2838d0716246c2b9927e8c4316a403580050a9a1bdc310471d8fda20642d4806b11760012312c73124fd17a62ba966a8b9701ac002854d038a1cc42ba85a90bd116be2fa83aa8b5b16ac2d480050c0619244da83670e9916ae3be80048b5301ac0f880048a3f00142b9857714d11396002857300d600142a6838d0712371cadf442d8aea00121e4d0f9079201dc2234427855a4e1a210c00500d654e409c87b11046172a1d0c71d00d500161d0800514e61084526857d09c910861d0800514e61084537806b0ab2071421683a1084229bc28f89a888430e842108625147110861d0806b084224840f68355000a29cc1b88557136227c42138a6f0e6a16a41c1830f1352272c8528a0e8b530e840028a7300d6155c0e2842d8fce1e7427f8a5c884f0e842108921000a29cc1b8806b0aae26c44f88651085a02ec213451f874200145398421124201ac44789f103da0d541b881f70706283c18482a513061b548a944e5874201ac210892103da0d540028a730e6607141c6838b0aa64994a6c44218742108451c806b09ca154c52685590c4a29ba272c3a113960e840028a7300d607141bd934111be29742e384e488430e84035842107160e340028a730e6607142ab87e3112e54ba272c793141d10861d080050afa29ca002c3a10a3e29740028a6f239205b42c4837f03d203bc3b48579071a0e241c593c922961b84337842109c9169e11691d08a3f0e840028a6f09471da44704427874226a44e590dd13050026a0584a30b12147c223400587421e5c337837f00d61f1c2bc8a5d268224840f68005141e06442e184ff13e255a45264005874201ac1bf87970cde1f1c2bc8a5d268224840f685590e7a16bc2d680050b52169c2d5836f061e109c4d889b909ee0024b1747c780d6156439881c5071a0e241c5883b10391e5e1d088df28161b8437b8a5d0af21e5c0b689cb01f6111a3cbc06b0ab21cc40e2838d07120e2c41544278742109c537478b8af61ab2364c38f03c51a9e2c3820703d5189636690b913511886a05866f0977120c25d45e98bd245a2301c3870716152424488a4897712ec83f43b386fe0282170c5f5076657cc36f41838a5a036c2b582e0819f033c0c143478b0e128c2b381e503d21fec1038347241906be1b291248307060c9a09347035e0d0c19d80f703b2572408c44758b0e1f640f284750ff5033e0a781430fb24d1a035c06b0efa033a2e5c387071a151c25e45258c92163a204c387071a151c20487a480d701ac1d0852489fb0d4c3c5415d8946159c27e86db2a3a0574a0491d509a1163e981871b0fe9147e27c84fd07e111d60638206866f0dbc012414786fe1c14a4d40cf828e01ac19b84750a3e298c37b858f147e23941d08a6f28161a3c930866f14a603bc2ba8547019d163e1d08a6f0a92502c930866f01de15d4067451f8742147c292ca5d11be0e8427089ca8a3f147c24486248a3f152c28f854b06fe14948e493410322243c501857503e60c3c19745258a4a42044594525a3921a3c0c784e1053a26ec36489c48a3f28cc46c868f1002291a25dc83f21de0e241c5857508d911d60358147066e29e453483a114e64d2c50d8509125e07cc18783a114e615d43cb44298956062c0a49248866f0cdc23a8769085111d619b94fb0853290c99088e8866f0e8419b876914e629a4244842909fe2962214c549070e0e2c23a95ad085111d61c3838d1016208c2e5433786d24c0c9998e690c921abca7d84190a4a0e841c3838d071629cc52c84bb0912188441241478742257c3be896b028e0e84241895e828f01ac4ac83370742051c4af43378742257c0f9868511dd051e2ca883f21de49840778389071615d423740cf87120e2c23a848312f901ae067806b028e0e84067895f0ae60e341c4838b239249840b680ef09be20b43c1848308dd054e37087692791051e4b5858f1152251c0c088eb1279033e1d0814711be01ac0678147066e233c23d931d0252054c46a95ad0d4d0cde472851f066e180c2b988cf08f60e1c1c5858d108222cc4048365262a10a2301c3a111bd10b61c3838b085a567a2c7c57b071a0e243e34337866e239225cc80924110cde0a981510a3e235425c88bc828f01ac19b907b265e0cf419d80d3018e051a28fc3a10a96155451c4147828e1f641c281e2866f01ac067851f263a4d540a185250b1e180c3ed87e514b2281c39983368c074c740948387071a0e2425e881f104a209c40695bf263a050c86c80bb26aa0e1c3ed87e50c061b9c41e8a028c070e1c41e8a428b1f4c740a1812926aa0e841c3838d0712293425e87db0fca207c5398a0f104e15ec37384dc8a4b0e844188a4d0a9e28e228fc3a10b1e151428f85251aa242743018a6e8b1f0e841c3838d0712163c094814f0286)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x644a4e830300ea0d24155881f050d1dfe57f877f15d5230e0fb830b150912562839081070e12545968b19161e0d5c24288c18b2a566c4204495a102141c27f86d11152162c24a95e3070e14244608a93163e2c5c5868b0507321214187902f0e523fe2460d3d910961e1c420908906e20d5ca45959f07061abc3248f7f11811b4618c86d09183571c53f48bd9526133c57b45df952a2c8457c8137165a2c842ef8af8860f0a9418346598cbe196404348b795862acc53f88b386e2133a456c26b05011c66191871891530d9499c8340914f1c6c39482dc8e271c2438982dc858f000416345b19d9a16c451a901c91430334450489b914a2e441858b868de31bc4384889a8bf70dec2fd48a5861e0c4468648a3826e177a2fcc5f912391b7e2d986de9143037c103489f8a6602e243ec26b10f9226e3db87f491130c7412d487d86ca527a17ec35305f9207e066881e90b7151c42d44ab855600820ecc3650a6212ac3d981d901be059a43ac30b171d21ae1a294c102d521762c3837b03d2079c0c5825690b715246a944f786161ae427b485589060212427c485228d20ee0b5834e8f2315d442a43878b0e4d2c41d83652102213c1bd826b03d2079c07e8387040e037ca5f81d50f66013c29a8289069e1e4409d47a785020a142f387a683bb149c0ee485589120212427c509109307cc541483d819a02e429987b2861b0c344f344b986162ad2215c4b9085520ee2849352906b1b84ab88298823f083485982850e8a5112029c11f02761fd42db805290670064006816690630f3c43a482b8ce23f5a412c3671cd1208e2618294903f037c014481d8ada054436783252c224cc444f480b8ed2452c9e4954b0fed20063b493f522964f243fbc6ef05ed1fbe2239515071d1aa63548125095d1f8e187962e8f8f15342a48c048f6f197432b80868f630c5410682a52512055c94994b104da0524014430590960d4c182479d9082212c3cd87b68f2f0dec13583650ed600ec3df8257070a533c0f4403b82f2050c01d479586b2073a3c9c18125ba1be4510477d86e233ea3bac3a508a11dae1b295b48ecb4c2c2a1400b801600123b1d29b08a91c6610682610e320b7a38ec67f28151bd62be86ac8db30dc41b78d408c5f1afc435862e8d9b1ce489846c38ac21e5231ec515092d001600288348c5f0014419400b800a002a312c0050ee91886136838e88430d942104089811223c230fc6492ab118661b084208c0715647f945cb86de33522d6d33706c20a9418c92b125e211741c985ab84ae54522d4d45d214a064a2a0c0ff047d1396a24956d2b1a0ac2222c35b2cd5108e420838d8f5e422489393b920324e32156d0bd050222e41568278849f093c28c838c8843158417a81d900920d321c6c24f038e2a3c0f68422869b0ddc25a80b12331093e591834d049d0e1e98e844521b10d360e381f3070e2a3a127cb23038e2c9c57181f103e62a9c547837b049e2c9439a931d26aa0da41a693230286095c3df838504e24d3c1a78389a19a04ea127cad1038e07cc54781f1154e0dc4880824f16361b0c579401b86ce006a0e3c389071a10842af81c688430e241c68b2509ca2a9c2108ad089cb0e24272838c87130e242be8b2687430d7c10682a511e90e361c4857516450e261c68b230742157c1c48b27038f1dac0e38ad087130e3459183a107122a9c2e7837b15c50e261c48a8f0a822b421c4c38d16460e841aa906b160219c4356830b071115061c68b2307422b8c1bd826b00420a841b392fb251e1dbc7348af30d5e2c6c18890de89cb4724930875515a10e861c68b230742108e553856115a20d9488181d901be03342118ae287432c941c68b2315a20e845938421870e2a3c571826b06fe15642c184390eda2c043b1876506de0c3c37789b101d658bc17b8af30c9202ec10c89a687432b441b891c51122558455e8af3041a517a1c6c38d07422b4427284208a3f09ac86884670cde03bc4b044e58b161d444e385470a922c6c589828ba46a0a2c85c42f985f2130e09184ba88431f6c593438d87422c941ab966b071a2b421d0c42107421da4b0789c7164d12ee03c81928743583c5538b2515a20e8483f848315e621042f187af21121924a6693b9212604a405d86af27d62af2210caa715a21084592923516261024593914b038e4f242b28b1b27ca21043d7953915e61b642a0842d8c3247449e0442195a2583c5538409164e452c571826b20fe120c42085e30f5e19249dc80bb07422bcc1af94530a810e8655395690742144c58d4409ac1e271a1e4c6712c2d0e86553960f151e4cf4256438da1022c4a1c5c26b122d0e2697d8af2870f2b8c1c3832715790e1e930858921220fd45688abd06a3025cab284d90c5d0cbe1d4951a80d7187c1e440058b5616a403580050a9a07141c6838b06a215d4197862514f10cbe19786cd000a0d442d585750b5a290c85c89b4865f00141a885ab0b5201ac1c4838b14b20e844978483065e43fc4eb80ef229d0cbe2d5835114b216a403580050a9a07141c6838b0a3e49fc204832f08421cc4094830913fa29e436789890fde26d21a8c06b06a21bdca05866f09750d461a887930efa1b841c385a9000a281c3fb8a0a870f172c1a885a9000a1df4370806b06aa1c74a9a830b070e1fdc52989a10b5200143be86e1070e) (ReplayFast.packedGroup 6 0xb1e16982c6896b0ddc25a46f383e622ca1f4c075049d01c61f48070884f1bcc213474b84d6119a350c37512990ef61ba83bc807b178401e44598afa116233ac7690e9519ce1aa89be8c5f1a7ca07439583e20e52312c36f19a113de1b88ae8896f01d456642698a960d5c012413186e233ba095c54d06aa009208dc30f0c5d0016241800481e320fc44688bc817f15342a48bd8817b15242a38b9681430c3c6304005817e1d5c00280a119de33b437d8b7106e215dc2c9884b0f0e133c0fb8cc50da23342050c005017e1d5c67686fb16e215d42c9884b0f0e07dc668800919ce228c3688cc4800b02fc3ab800501422d642a4857527c6212c3c38c8506ae07dc6438c7906e21ba4267838306ee0644370892318ed02860028757017e03c2002c757017e00142a480752b7a081c9a580a12c6e02f4b1f84cf198207dc66640bd96f22dcc5b584f716d9028603a87ff0a6a0d9406c81d52696081c1bf91c9014205c40c5804f0a021f72002c0bd09a600142a4857527c6212c3c3811b17c22f8c41b835706e21ba4267838306ee0644370892317a5046e2a4857527c6212c3c3884121121ebc41f840f09a6071483c85c91fe604ac0988d01199a318418786d119b100162a48b3311f62dec5bc81c50aea103c39996170dd24f8c3398675107e210440d87af21121a8483c959f2916046c32984b7000904c6398959f2916206c329826881e32d642a4857527c620fc42590ef0f0e1fec64281f718f102f62a48575081e4f8c41f8841109643bc3d790890f0e1fec0b8866f08da22dc03188c9106e41e4b048131025602f4078879f0c4a182c4e748c99666182c5bc483797c207dc5ea40bf817e128c3ab88c917b2153441b48c989461d5c46448cb8b923fcc66348c98a9215d49f188410f5e20fc44688bd1186172427f88c5aa5e33d2461d52f17c522f6a978b7a913f1724669462f86aa54d2250c69d0c5d001625080048ff7161ca4494e50cde227a3abc75703e602fc5bc8b711506081c5b5879109fe2dca05fc5870e6a02fa3abc1f30b1f07c459943478ace161c1a380d30ff5081e2c384290b1e034c06387d9040e07922c7c587085205643e182070fb20d1223ac63b0ead02fe2b690d926aa22f423a81d3017e163a44fc0ef116d05661b0815903a90d160f48345113e1fea45ec075158920ee8d2802480130644382800880df08349e2883b04ba01bc3af80cd107920ee021815729511b7e36f872c8d571aac41d48b78aea4462454c2b92ca516162c29488859b084412f403180620b32450c1a11cf921de2d9927290d316dc2df863690cb255442cc68b0d2a416a3eec7dd050920f610694452165207e2a5854917351f3614385f305011cbe014881f01711bee2a5854919d91bb6136883c8bff153452045d797222e844b68b448b2b1bec7e943878f4a43949ee427f8d9e0e1c44e407584fe01d224ec35f214d09fe397827f04d60d7c3e6445f85ba0e1ea9191568683120cae2427f870e141c13f82898b16120cabe427f8b1601d439788fd0ee21614392872908be141c27f835f070e28dc0ff926106fe4724241849b04fe563413a945510d60a2203ac0750e5e0acc1c384d30b1613fc28385d7093a289c1a087110e361ca439285951f8e3eac0018fa11f82210434e85ff0f5e422442c886510ce21c442b96690dda3edc17584ef1ebd21662f0960f23ee1aec83c959f0ca22a8a427c36f15b517d61ab966a86830eac2fa8340906f271c67748319aa604d45ce47cd90ba085cac243e78ad20f9a3bfc36f13611cbe2418075070e1cbcb0783870aea164c42087af20f213fc28484b88e5f583c54e85750b26212c3c382fd2b611bee1e78fbe8def34b46af953918391ba62bb95ca80c309ac03046438c862c822ebc58b0bad190e5568af92ad22cb22ebca2729bd13e627c85d7079e21a22ebcfb907ba3a8a27ccfa91f5a0f5c750445f8dee1c2422f44b9a74e2a94546813315e10a26610929f0511110e39b826b0e5d01d6221807483b312e455940ab8ca2567a03ac4ff015601d4840858b093216143a8838709a61bdc001850709063d7c7e5871b0e4a1ca47e38fc11f421a742ff86e910ee20dc3e6885921d23e5488384f91f6e0764b3488a91f5512a62ba896082cf0a1c142804f02d502ae03a86f706ca0e1c2c588e106fe062c450818f0a0e28c43948483093602ac0b3815902d60b1c1404167844a13bca05818f0322062c1bf821f02ce09fc2eb85b1009e21ec25445d784d621f4a8045018b661402055c8a1015514062db85b505624572254c261156d110e342807484ff4eec7db80031f823e847d58f950bae20c2111c643016e105a0aec177060d01d627f815d16420e1c840815d163201d4244859510961e1c42187ab0886142454a822315f20d4c18881372a6a06ac583816d15d2288445b42238ada0d94b0884a908521edc5618ae9041a0c8c456863104fd05768408075044605742bb83870a02271c2a48aef15161bc61a9867106221ab2221c56d0df61bc422145df8fda20649f2449586160092111d0812c020e1c4e34075892a01d427f83870a12177a03ac4ff06e215dc24a850721020e1c03a8b1f162e2c34427884b0f0e142445e4075892a4204af1835706e215dc1b283870a124f6413e8223004a212c370864906121e1c461877f29ca)) (q (ReplayFast.packedGroup 6 0x1fe2198c1f30e6e093c1bf833104d603ec223829500f216a445b81f30a921ebc84480ab08490cc60f9857527ca21048448330848f0d9412347b389321da47e5477d895219bc51b415b8252056c0a581ab02da17ea38cc8d71fe60af49c6467581b2472493087a303760752305c35f0e6e1da436793c127ea195c33a45358e5225a2123c37f0b12100210cc0d906ca4724ade87a310b1085e84487af29250576106873706be4a241368379054a512410c8217048e0e3ca05815d088d0cc65ee860b19f1072e0e2849f29b2072c09a8330884b30547f98d26865b15b439a8361125d08de12b8938846b08dc47881f30a92001411a832d084a32e42b98591107e210c41387ab0a6a2b5c1bd81f301f6078c0f493f102da505c297831b27d201b403c812903560c241878c511a7e1e841db95411a6514d6b1b8ca3061e15cc0f9859110861eac0128357194632fc0b794ea884b10940f988ec884b0d4c64b432d83e6152429a84250efa1ecc1278b070ae60c3c0b78591004a20fc421832d06ae1f543d582ef165a06b438c81aa8f6709ac06c90b306f6242a3bec77d15d11c66113856d00fe04a456187190d811df61b280d9297e1ffc0ea852f0bbf05243ec8914884b14d445284248a6b0db41b79637160e09ac07d80d912160a544718249021510960f98549084a15cc012835706a634b48a88af8884b07cc1278d2922a256f46b087571ab90b6607d89430cd623ac2978539031202cc18d4235800a23c411b823515ae246c643423583e615241b282350ae616444208821084a05ac9f88b2115860a9418a820d05b242ac8a9416b81b20d94a5f87b303aa19ac29a814902d64a22212c2350a9215cc0f9859110824224212837504d6177c57c956b165a00841558ac30db321f412b874a884b08d42a4857303e616444258787108242242128af909ee133a212c1f3084a4544ade8d010eae33d2212c54922a202ac6964235849e15d436c84251a5231bc06c8315041a42cc0ab826d0726022c11a92c08db31df42efc0fb055910960f985df099d08de4788005046e10945e881f306aa32e44748662884b00144788425046e2f42212c8f103e6001411b8cb90a9215cc2c888410f5e234c83c8129083607cc2a485730b2221044789089015632fa11bc1f30a9208dc36c88cf0ae6164441f884b0faa1e1c2128aad17c62ff4135837b01f60c3c1b7816f052a54d41139308884b07cc2c888410f5e0d7c1aa81cf29b202ec212892706da0dbcb1b8b071a7e09ac07d951d283e2362493c35503e61644425878710821ebc1c18309061e1b3c45f8c50884b0d540f9859110820d7c212836f2c6e431c6a3442583e61644425878710820e0c18784251a8d233e0f98c171a820d54187953510371fb440c872e8db307cc45286d90ae6164442087af10360dbc4678bfc903707cc2c8884b0f0e133c012835517dd1b6636c8930846f07cc2a4881b054a08dc2b9859110821ebc4998735124e52845f149338a9215cc0f9859110824224152893317c63074a5083570e86192434f493386aa07cc2a485730b2221043d781cf01760a941af89331a020c64893493386be09ac52a94a0846f0a941278cfb294203ec11b4919854a0ddc010826d06be512448c481b8a92206c2b981f30b2221043d789370a9215cc0f9859110821ebc499858b01f61d2c3b9493795f212b45564933999e12b45f1481b83e615246948c1710363fca498cd291362305a497c6cf12465842496c0ab190924a664e811b1795249e83c8129083518860f985f4898f18842634425a1120d5c4e68743004a1abc3248309084a58ac5d94925a11202aa491d2890632190488694448bdf455c0b944bd90fa004c3a5441b8d9e17ba198c4bd0662106a490c83f111a399c564491f8dce4b920fac68103e924761438285069209b4107838f060120d61178835245d246e07d88ee917f083441e88bf05bd246618c86cf28ca548c104838f25a9245e9758e6689ab163441f8841111a43bc399840f0ce243148e2846d09aa0cd43e7491583ca244e9d9810a91df0ddc0f481e30a5e23ba487c47b0dce06c2485c0fb2a0a23aa477c66b0d46062408c90970216010c0eb44b7a6aa465498e400591de001425b490986e20dbc69d4905920a323418889090a8e329a484c1f3270923de18888f6920b0d4c6464903ac9612b247dc54d138d23de1878d0491eb1a8461148f39a0a12b45f947fba1f606f41b390cd11710016477800500ea2a02002c1f311e6001489d866f24c203bc2ba87fb27c917a6ae185e915a923064608ca091e723bc478807515ad23c62a481f3138d23be2c389430009086e30e914d0316063c1b390cd043523b62ba93e511d3328c42588e786de0c3c9fd48e59252042a130c22f04c1238e135890291c31a84a9348dfa166313a156c37506ca09ac06c82ad21f5237618e822f013a550246cc7cd1271235e7f98c9491ab19bc25448d39fe6325a467cff31a1922de420872e916733147f98bd890b346540ea47b1907e19bc3d8481b8aea22c23fdc83f0f6343bc254479f96f2252466646dd8c3a514210ec6dd02be087210dc1bd0f6e0a1c142826f02d6086c04341df83be50ea397c57527c90e1e0f783868c7f05ac397446586ca1ec2170c63f05c1118e0f78464836b06d4231475786222762169c69710b1) (q (ReplayFast.packedGroup 6 0x1e141dc41ef80fe07bc58b800503de093c03f821715fa16a60f983bb8a960eea290c58906fe4724a60949083df054c10b8131000a07bc15ec3610e6e0dfc2c483eb2392530493094170f461c2c37e8393016a452c389940a83df07cc0f795e500fe114c4258787057a0eec08d8c088777114c425878703ed0af603f821703de5794229884121121ebc2b981531a722fcc4e690790d5e04a415e830905be31241068c98857b054c10b813100fe001415e812a83df579410b807f000a355469b8c0506ae07bc1878337a70654d215ec625035a32620a9c13102a61f6c0028219049e15cc10b807f03e60af46828d1d0a960d5c19b42bd83e6093c57e82fd0fda20641dd41538432085c098807f000a0af412781530b5110b65f9842d1805086610b813100fe001410c87db0ed24f2437085210b5307cc2b985a91a0a2fa42a68355066f23dc19b45a98eba2fcc0b782fd0fd620e2290cd370f8e30143bf8d188433085c09880050b120af410c894303e6085c03f8005195215cc47b86250df620ea15ec1f32bca085c03f82bd08a6210442587af0f0e16a40fb88f2857b001403f82171aaa34dc6028d19095a1ebc3f481f6842f07cc09882bd00fe119410b4159a39219ac9308189023205643ec42bd857a04c43ed82bd026201fc00285210d4635442298841211217a42c489430c4233b2351c23f0776210484485e98bd22c5c33ac54b2b3d17a656f8649127e16241b28443217a0aac38c4521849e355468c823f1146353a1ddd5e308a50d061a087ec877305a46a742bd83e604c4aa181310e6e01fc0028521057a0ee45e390a517b10ee660495e508a6210484489cd0d5e567c32487af17d21d5c60193f30df222cca05927905ee2f1c5db805f063a4c1215ed5e5000a01fc098852108a60af41dc846519590ee6420815d042f1be447a8c7c80170ee41dd800a82bb0a940ae835f042d0af6af2800500fe04c4290845310821ebc7f990891a3a567c15e88b3187a1d2c07d8aee8a43579460289031a3232a4232c6f928161b9430e82a506f21cdcb2f413180fe001427e8d570ae607cc29081311a7624241878b190256302c8a88cae826301fc27e80051aae148439a85e9181604c46338465065904c627e807f0bd2302c0028d570a4207cc2b98d1f06a60c4458c823f0e5e216c09880248bd301fc27e80051aae14840f9854d0cc60d5442087af039a3fcc09488311a3e319c1b186db084914860f985731ab60d5c307884b0f0e52546578d3b19de319c3a580fb163113f62f486a303e601fc0028675098e23ec5f984fd138e151c37844fd8aee23dc27e8d04898f15dc1b986e7098e14849e646f1a7e234d233ac24f0cea454465446a383e617a439a86a30ada0da43788919125d1bc62f4807f0d461df43788aee8efb0dc48a8823f12091cbe11f84b711d51bc62bb86f08d471a8c2f4873506ee1cbc1b182a525120c6413c95f904fe21cc13e472f8aee01fc397854d0de22fa2397c4532b4220fa351c0050ceb1f1c4e3464181de078a13cd51d0db6190416d8279221917a60f985e88c43339c4ad8cc48bd301fc2bb8005138e14842a58d550bd23544af2823f2bc517a669c84c79cce05bc48f44bb84e200a2216c16f21510bee400837f22964f248e4842d272a0beca24445d8266509a1a2c3612a4611743af81190fb2076c2978344866305bc37390a8847f19ac35180f3047e16040e0833d01a604641c79238846b0d7c1bb8319054a4ac4a9182db289251941638209098d01fe002823500fe12ec0f987db06621f6c2c48621128607cc2f446218fb615240f984531082422449644bb800a08d403f836503e6152425d85730b2220fc87786750c4209ac221872f05de03bc3be472f86ca110c135858906fe1be436682ab28161c643e682f68e33037c066838f0bf518863ed862115cd19d61f592610df203bc46a940a8977093c1f592610df203bc2ba93e50f62502a229c5730b210fae1b2867480ff08d41f5845300fe00143b481f3179615cc9f2883f10961f543c3954327922f14370830f06de05bc861949488a70fac03f8235000a1da41aa81f30a92550c22986631082212c3d787871fe61724a4a8c89108e326a229c1f3103624a2212c31525610fae03f81f3046a152400295d507d62f2c2b9859110961e1ca4a8bc50df2502c337854903e61644aea884b0f0e52545e2883f21de12a4b3580ef17c248bc5de43eb80fe08d400283eb03e6152433188410f5e57544258787292a422423d8719118224b4372822f124a30a21f5c1f3066315243978841211202ac65b407f846a07cc03f858b0ed212247e58493080a0fdc20183eb07963abc7da8fd31f7e00cc9b042ef86fe208c22341cb8096114a0d6c37f0e6e09aca2e80fb214a111c25d829480ff07cc11a87370a92001419885730b2220fc420884310961f543d787ab0f0e18843cf835f039609aca509289054210945fd830f06de05bc1778bbd035a089c191807f2581109613583552c1202eca4a88de83972f842a4857303e6164442088210f5e20fc0e59079025230d42128cf28f3f15242b981f30b2220fc42087af21de16a4244879f10b2147c5de48599fe62bdc62180fb0e951e7e3cf8be08c4315cc31045a990961e1c2d48bfb05fa2fb22d4c84b0f0e21043d783551fe6525468544258daa) (ReplayFast.packedGroup 6 0xaf22abc7d924610f8624680f70fb204fc3ba4307831249620a3c37f29ca16140a3870503220c1c18a81768687054c5d6426d84da48c2069c14d114d031e84e931101a6031c1a1415da112273435786750c921ebc2a5815d20f25824616812901764faa1cbc397076e0f82259c54b0a9a2fb21c6c6e71cce20149d740df871a07c42ab8ad915360c9406f8ac4816f47240bc92610d0a162439b856b0a2612cc05b8543095e16fc2e286ef0e390e362ab838d158a0fa456c881d11fa24642f4960f15be213c56d8ae90d83122437393ca8b4b2f447338bc4871b155c56c8325158a0fa41af80df15ce2a6c1c68ab1108208343a9948115c105461af832506ee0a942d294652892082206fc15126224fa406f80cd0a5e0e140f29533038519f65908e6715fd180694296032621155e42485568157122486a80aa8aaf155c54145e986fe182a2abc1530aae2b6447e8ac48aaf2b9c2a58ad9158a0fa41dd845315b6210430082348a43083429043e38ad21b021a3c1f31509024e1178375063a1be4380922f26561794aa782f701ea03e409186330052024c131414f813206040e18143029e1f92198d1d10b66435a0bdc17b2aa508e60fe834682ab0cf4093411f82aa007408f421b823a45fa08fc15506ce1cd410d811f04d6094c07d837b00c2507c45c829528ba03540de861d046201e43db85fb0cfa14bcb10416386622014a85411f9866086c1f1819502aa1b3c19187f922a620f415380d901aa058c423951d0db6047c8a981bd0552022c3db82392581086e1f181550aae20042f4826b032a094c07d837b00c20a5410d84c311d517a60aa80fb0899155e40d85e92842155c1f146d78cba1b5c3fa45e98bd20f8c40d83710aaf155c67545e9aa8633fa2abcbdf199614c62ab89b087c7055400e85e886870e14298852f03ce07941a180f70fb20f8c093481ba2a20552198c57b0661205e24695dc8d9312341d2844e8c830ddc36443b98eae021a179d3c922961bbc9ca85132959055617983b919562f346418641193e031465e815516ca07b4ad1811a82ab03ec475817f02f204fc0aa464199060bcc655880b184e17be07d822f08ce48bc22b827321a50f9e18c83e688e7120423943e78d9e0a9410488e087730bcc1b493bf19550cb632d83e685e710642f4832d179a155c0f682f3197a0dc44d88c930772327c187811b0f0a1f9c658888d09fe399c65a43b98d9e0d8c0ca84190e6a0a94944841b0632248c1bb952304f217bc3a742f3979a07b4a4387692a86128c9e48c9f196a1b841b7830f02de0bcc64988472cca32c2196c4190bd206543ed8cbd065a327c98e8c8309c223ac65a93b3023a19c430383b90326309c6498ca504620c8caa0432d8fb632f41b884190bd206541bb823f065a4c749aa840f08fa19c48ca86411fad1fee24388aa8fdb14bc0f543b9aa16205c1dc47eb86861f1e1a48747855224e2378c0f3013205140e146dd86ee09022f4c5e9004232ac3b08cea8bd31b7437880210e8e1d842f48cba8f870c9c3b3c38120351d1e36e86f10bd233f231fc7ff06ca1dac06c853303aa050c06c87d90f8605fc31f41d7829e075a378c6dd00421d1c61387510de230ca3a2c74529d11d1e01086dd01320dc43a380ef0d691d1e37d8112884f1da421346dd80421d1c36e8cff0ec309ac47585c706f603ec0bc817f121606f427146dd818a30cc06283270db90de61bc958a8dbb49848e4944f10f603dc07981790db91d1e65e80c519051bee28d84928de323ac1bd80fb02f205fc3fd46dd812e00a217dc76906ce0bea2afc379225e4b5436e876689c702640854155821602646134145828a05540144427a60e1be43b0831f0a6e14bc33c8677084e021c36595b90e8d11e61ae8b3088bb0d6c1ae8b34842f1e0427140218042117401082170abe11e41bd8a828abf11f4930876d13c21bec3e380ef2296093c2a28a930cde02ac2078579248d11e63f68a94885b160c8e4837f08722784b3642178de200848c98e650b06085c5bd87eb2a5e03bc4489199248242241bb88c90a06505c39a855f06ce4a3c3b7882521624cd487642178042464c732837f0eda10e44f0801b2296143410b8545166610b45bc8b73081e15e40e2865108f11fb61b8847d0ce2466407790348fd72dec1b886b5881e19c435a47d58af24cb23e6d52f16891bc637880208c4b10e431247c78c7a236a23cc49f25290ee62bc840f08f226aa010ca9116ca2ddc1358b9906f603ec47580c5052a2eac03c8371238a224484483b90ff6048c01047b18ffe1e7e29789428efb2db43738b748eaf0dd4117831d0412544238cd11d16991c4ea91961c877f0834859883d077e055a0a4c36127d205240edc11903b504f609e92ee8dfb208c01046f18de22d6237dc63d263d1bc67328a808d470c2c59b467da9aa3c2202fc3670cba017a255c26b06ea12aa312c76d229627842b082168c430d9422145e986ae1e3222eca8b1cca2dc2216cba31cca2dd21dcd4051751085e2c4837f0e6e19f20f7c45d1fe5054e098815303de53e40f9815303de0d8c10b813100fe0ee42b985e90ed24e240b493c90a8a1b84229883f1096209c3c3811b085917a61dc815303de0d8c10b813100fe2fcc1aa866310821ebca6c81691a690ee60a981ef06c6085c098807f000a34dc602836f061e)))) (q (q (ReplayFast.packedGroup 6 0x217414681e303ce03fc11085390146039c20283ff089d0a36a5593b3054e22720f0c65b06c61cd4191837b051a098c0f187c700f20a7413f4007856600242c5800711d6250c082855f09c21e8c29791570e521dc43679611261e0b7a03dc58514fd001e39482b300120dec2c5877106c615a447e96110e8a195432d83490552021c00386170c220a5a003c58b056600243b886cf06f615a4b0888fd06c61d1432d87c701fe0a9c12b807b06921cd432a82a9010e444407781e103ce161c003407bab66528a003c24f0b1614742c587710d9e540c2b496110caa196c47e83630e8a0aa404385fd08320f2c1d28711000610d40278a7f000e05bc26d807b18a1001e7b08f571dc23a447ad80070f7110d653f80a5086a066e0cd88a0886b3d947b08f5d1d22135c78541e18b1607843d1850709d202a424d8483086a16c456546e9864651f49f7804322ad1b6ea9195248d572d747338b688cc7058422988430f56571c0d5448b952a2a345438a890a8e122c4b3415d8426528a033c5731532057456a80670dce598c57f422181fa03fc3af83ed06460882323c2210e8a51143a3415d82ba2b22322c5cb01820b722d3d50109760d24a9145858906169a0c6c18d0b0912ee25d95008c7752ec268460f9ef640440cd8f4a8b0b0c54a9f418d845e119c0c68315031209c4307802888f343d42c2829888bf054c22f84790685055e9d9815688bf054c40f84830b2621048448343261a2d7a1a1c153103e271c1a1427986c609e422f461389122a2a177c349054a0bba307c2132a42055a305cab51cce2b0a2f1c7a32a4a172e1a488228b870bdca0544058806101414645a795822aec2318a96851b03fc07e837b04ca098c14682130e05161614a90cd2196186c0c3455f81f60dec135835f0b3e0374a0f88b88aaf09c4918442986f610a499b82572a2a1a9a290c38d150d13f62db85b30e0d13962a5854d16851196af482de88471e94606410982560c24211409b81360422211c35f0846183a22cc54b138d075631d8e6681e31624078413b8ed60d9401d9091298253f443586ab03aa0d3ca0591ed027509be39b941104de139220dc263006e47021ddc2752cb501ae035926328150e1e420875285e71c2ca8642bd8c261e9210cc2152bcd0576607845302de20fc41393af159d051e22c84dc81bf206440790870b19019e65f83871965002606f8067028e0024a2792612392330443d80f3070a0bcc2a681f106aa41fc4258c7718561e1c04b83092a69002603380df16d608640ae806716d607cc2a6907f10821ebc465814710961e1c08d8cc1001233246158355039e02ec41f90ef090615d406f82190b120dfcaa186f906f20c74666866f0bc631dc3248511123a5564661833d08e60c04077826d071d051e03380df028e0af4179cbd30c7e31da15ec067199e15340f889c684471224374414780ce333c5b584fd028e05765e9908118ed051e0f988fa81e31da42b482f280ff347403f8b84817f03dca96406781be051c15e80f1018e02fc2c2858b02ba019c5ee8bd917aa2f8c2b9891682bb144c06387370b1249848e481790a4228dc2b791ed044652d2033c1f1064a031c05f858500ce1b3c1dd815d218220fc420888d0f5e22fc6168e67186d0eee6408c870b0a07c406380bf04fa1b9c63c40f1857a0eec078815902a62cca078c13116e22dd42a48573091203c42c643bb857a07c41aa815316e22dd42b983bb16f60dfcb358b590c162de21ddcb750ae60d540f8854d06e21224b3593cb16b22de448c877c857b1424002414781be04140a38509057a2f742ba841b24c203bc2898521181e28dc28d84830b1a19bc5eb83bb107d106e0828bdd0b0a2f545f186e7090606c42898bda857b14242c282bd24c2472443d80f3070a024493080ef03e20c945188a370a3622ec845866f107e30bc2ba8c31077743bc23942bd8a1207c42a6806711fa271c643415d83e215344e38cfa80cf1a040f8858b0ee21c147ee806721822104844868b0ce9051e06f8105028e2ccc0f9815d17ba0af42908be107762f542328bc0857b0414461913d27a105760f981050da205742518be1106e152c9c1415d820a07cc5f184ff17b6151c4e3414781be051c20d815d03e222ec42087af20f20af42328c7f026a2d6215ec2bd03e2155c331884110961ebc3c3870120f1155e66a85cb0f1233c20aec5890daa05742e186e50df20c641bc8307031a18742af813f0cfe0b8c3228557071d05761fd81f10de222ec425878702ba0af65a482bd16b105760f8811b19b2057463c441b8836169c41f8841111a1ebc45e85c91189106e1aa81f10a9a162c36a86810db60a9418c82350b4e21043d79089039e41e405d812908364ac416f8771067e1c1433a86492a36191c1d384c1252e08240dc872c8e0b07c42a689c71a011b6e0f8854d20fe58dc1aa81f10a9a20fc425888d0f0e0e0c45e830f138e336a0a3c6db028e0d540f8854d094613fc37887af211241e42ba859110961e1c3808b6d16f254d433a830916b21924b154701826a046c66946f183e21534b2446dba69607c436d85a7107e212c4468787117a13fc08d889e8db707c42f4c54d2c95169e0f888ba8b0b0ddc1529349062e0604120866b0de114861b1837f0d9e1da43058749229653d42d342bd86be0c8c290415982b2) (ReplayFast.packedGroup 6 0x22c0f0421581f60a9418392f102bb0a5c0144015802a094c1a4833f02b9005600a825c82d30dec36a80fb03be1cd41b188472a3a05a42e082430f8e191c1a782710052022ca14827f2215077e2b183a902be08740ef821509a2129449c4187830e023a12ed0730e590576a1b815d09fa50ba0c3c007030e08ce394825c830f061c00382b30012162c1198273060e101c13cc77104b909ce2c580070466158c0c386d505660024139833d067e09e412e8771080e51d416884a7029a104ca3e9581010d09e61c98257094e0534232427385660024003858b0466061c12e87710486101a12ec5110511090e15380d284671b541d4815f2a06144424d9242842b0ea40af95032a35061e0478159800e1594a8e884706c61b5415980090b8219541f384ff030e034c0ac837b06c61cd41a7827102d21b5419182e3113a1efc01493b303c350a413f867a830f0d8c2e085652a3a0dec15387c701fe095c0c983a902be18ea0acc3630aca4e7435e40e782a602360028b6280cf1b4c073403182a62da2003c2b30012019c003803106f609ac1af941f01f6167c45c80d5040200140d682950c3a19ec39d944928ba130c3df40318566002403380fb06f600c414a8253000e00140468323031a08c40ac818703c2078c2e5834483c300142ba858b0ade117c39b8589088e19dca0b8193082e54ea0c3c2b30012001407d825302b215d41bd82950c3a1b4c363808705ee1cec22f836103c6172c1a7415986f60a5430e873506c60d3c26182ef03d619ec29782cb2c210236003807b82a62d1a018c2b3001209cc19f834900ce03ec003800506f6162c018832300f6077ca2282dd042a199c046818702b2455c22341878566002419180fb031a120c002857506f6162c22f877103c60d147e593b304625504249408d869258443fa852f04f207aa03dc3230da61b1c0c3827f013a1472018c2b30012019c062803080df1da49e0403180ce01ec003806f02a6120c00285750566002413880fb06f6162c23c81e10cd2117c3b889431f963f647818fbf0a5e124c031831b27d20f2c04682cf1d5e00c47c741e183c21ca499941e1863203ec1bd81e10b66432c22b824325c20034a9481eb2ba214bc987961083c309cc333879f2c2101ee003806f067e0d24159800901f600141bd81e1286e01ec11981590db6111a119c2b3001200142ba858b08be1dc416c84fd0e5901ee19f834929d21fd4a9386db0fd901be35786cf02a615d4241881f0b26210484489cd16a9019e00381530c26019c19182b300120dec2ba807b053a09ac1af820d21664214a6b941f296e18d412e82330f6e207c2c9884121120aa43fc806f09990aa632486af0e360f0c39f914b068509261bd829508ce111c12493b305bd0a76003808e81cf039c17b914a80f7001c1598009000a019c2c58499064601ec154827f24160a7431a851c853b00142c5829c85530acc004837b000e019c14d829508ce49841598009000a4d7c337858b0932054c191829d0c6a122a14ec2652546217a03dc2b30012001c03d427f846618c4131423784d60e4a047c153150101ee0a9826b150101a6888920a80cf001c0a98a7e80af311c62e84c7169d001e159800900ae16244a1800700ae4f24159800906f650cc8a582f70e2a16241f191c904b21ba403d4057800e0acc004858b00ae080415286d106320ef4978806721f23efc03480fb11d6250c0c4852f0a7204fc2ab838f0d921472034c2e50566002414483cb011e08bc35086351f361c347e98069247e3f82047c575184a2ebc3d2835510821ebc53d8b4680cf0a941bd83610b5a45d41a54057800e0acc004805706120c8c03388eb020a157c27087a322ae3c8c6128baf026a0e545ab406780ae0c8c00382b300120f8c03384290552093a033c00700ae0c8c1f1807a80af001c6f782b300120f8c02b823700ce041414e82890462023caa0423786f609ac1af820d2b2e433ca2e941f046e5372033c58b00ce03ec27088170a39019e1448507049e019c54042218e3e0b7a02bc0071bde0acc0048057044203ec08282f284430acc00480071bde015c1f1837b00f610a42b5933727d2093c13f812903c605b4110405786f609ac1af90a328ba0e4c07e80ff04ae015cac2439386f654140f142f386f607a40f185872a0a0cfc2f142a98ae605842c8883f111a182a0c7c0fb06f645340c7818b0d4e0a5e09f8556851b0a6414a8611030d09fe1b080fd01fe0e4c17942218cc629fa0f0c349067e05720efc349067e548a0aed5ff286d005630895b7105e19ec20183fd0b2d001e15980090b16001c10082a506324bc414e80150ee2162493086e505220de200ac319054a0d8c35e827f201d001e1598009000e1624a7f80c504b20054191807a802b001c518800729fe0acc004858904b2077c159800901ce498407e85890fe209648e4837b0dd207840ae8407002a1c2c16f82dd04920cfc14b875b055e0bda0f0c2b3001249841318291146d077e1598009018a01ea073c6d30d8e1c242e14007856600241bd858b000e0c8c3b883630ad2584432d80e701f623ac08287c704fd039e003858b056600243b885692c22196c32a86cf06c60c8c073870f0c6219ec04394290552077c14e87131139039e2c582b300121dc42b496110cb623f436783630e6a0c8c1bd81e102ba)) (q (ReplayFast.packedGroup 6 0x57e23d840f0b1a20fc877882708e251c49d7415d83e22f04069859b0b8e03262ba95f90906163441f888d0191034e069854d0a8e2f22069c1f101a505669a5824e81a7034c54c414d91064cac181830102ee08f419e88f9010e1b2ca3b414585561f62093c4770229043e8f6828e81ab15d45f0885517b5034e0f88bc100de031447580fb02fe05e409f810d09c611dc0f885750b1a009e41f888d2a5e2efa00ac0270a9a151c2a480d3002a054c59d93f1172d00560698015021e4fc406a410f81a60054013810f020a001a087c5470a9a07cc59e40d3804e151484e960f004e151484e80d30a2657e2069c2b30012023e03788eb01f605fc0bc80c6804f005401380d3011e001e9a993f10566002412c800708524cdc2c4801901fe4cfc12787bf02da07cc5468521152903d60a9883f111a039e0f887cc81a7009c1598009002a034c16c80d481a70acc013800901ce120c2ba80c50b1a00140a980d316c503b606b848d012a0432073c015004e041406ac1f103e62cc2063c13f0215009e00a8027056600242e380c5018e0dec9a084830aea163441f888d03e203262d28bca804f009c94293112c3e427429793f1064a0acc004837b02e607a4b018257235e1b1c170851b0e365a5438f85f901922ada013c01505660024013806707ea0c84af04027802a0acc004837b2682009c06a824f090615cc0ea81f1153d03560f88aac81a720fc44686aa819720fc4468e6716b90056159801500110326109956280d7152c2a68bce80d301cca8940578992015a00ac01500d20004475817f02f203ec271813f2b76162c37d40698002005419288eb02fe05e42e3837b01f601a41b186cf0b4d01a6000801500de0c9447585c7018a03ec0ca858b0a3606ccb4a87711d5e3efc034871f00d61e647e940699e463e9c7f0806909ae000c38a8fd280df23ac0bf81790b8e03ec1bd8091013212ea035c2d505924a2c08540699e463e9c7f082df0d3a218c94b8f9b1f6a477c9cd83d11f7d0056000801500960004192801500ce498407f80fd028a0b7c3008069146e202c03786772219019e363806680d3005400083250b1603f407f81450a1228c451b851b049e01ac1488483093615cc1318ab718522ebc2d890e3252e518a025c1b7239100561bd82b3000200549429311213a4d04297817303d2464402595f3064a580c38d871f0a363ed47c78fd305264abc7df4027854a06040138317030a42449a4853701fa05140e181270f7e01142e64015800200542c5851b0ee20a2202ecd3d1cce357a00ac73d0002162c3678509002a144c24c851b144e0acc0008325032a3e847e58fc70a361ddc7d585e10e221c940018fc10d3a1aec43788670fbe215c189966905d63edc1498f5e802b0004289848305660004367801506420d8c02e83e30832142412783250e7a06542c5851b0e221c94316849b253e000c41f88411f423f047d58fc70d3a223441387af0baa1aec437886d10ce1f7c8908857062600f4b348e6705d641e43d08c10802b0d8c367805d002a0f8c0008509064a0dec2c586bd06920a9c3e380fd01fe095c034814505be4a5c022851b0e221c9424d8483000613e47d08f191f560b5c7e340b98aea1e92045c27101ea105406580b8802b16cc2da832c800f15ac336831a80030acc0048007002a022c002837b06be09aca0f800101f606b42cf82951172187406a80c9298e09ac1bd82950daa034c8a982310e15034e100837b04d60a5430e86d52a02541488580190bf6421429b852f058e1444af64001800a08041af826b0daa0dec06980fd01fe00040fd828101ce4f7c1f640e7a316057c3d1804d03ce14dc483400181fe03f400093df0ebd00061af826b2c2a4dd400040d38402034c191823681a7001410086d501a5022e1598009002a157c003807506f61b54100808b046600061af826b06f6034c07e80ff04ae1c0c92c8001291d034e135837b03c60e4c2e591528117158c1d4815f21e213443d194ba80f715342a48b3a802b00540a9807b06462d1a03dc0070daa01ec1718015030e4fc400282b3001203ec0698447031a505c076858b01f6063422386d506f61444249810f0116092419f864480f7005403d40d3802a0acc0048187000e4fc4073857301f61b541bd845f06c654742b282cb045a199c88585f304a64e74a224057a52e132c16f4015830e0acc00480c5002a1cac1598009000e061c00a831909fe14441918057036a23aa02bc007002a0c6427f85110646034c23f805681a70acc0048007030e005418c837b09fe03ec23c85110b1605643b8832301a605348238ed120ba0f5c02b414d887e17e402b40d3856600240c380fb0215015e02b8c56802b0acc0048007030e13fc08280fb0daa0dec2c581df02d2085400a844705de505c0ae80d3229650cc17b821928fa484406040d38b121cdc1bd86d501f6077c27f856302c200a406984a7029a0cfc21b851109a251f43da8249021d0586908942904320bdc3ad86c482bb0acc0049505067e0b740948161175e15d41aa933d039900561bd86d501f6077c10a816909fe158c3b8801502ba0d2415385cb052a07ac1188539005204fc05c415d86f61b5407d81df042a13fc0ae814d0a220b7c16e833f052a0a6c89b825c82bb03ec0f0921102b907861bd917505ba0b6c16382710052) (q (ReplayFast.packedGroup 6 0x244223857502da0514162812b17121d2c5a8412b888a2e3c3a58b54812300742cf866f06a602442cf837b01f609ac14a861d0cde007403d800501660d9c226814503d606b4885852f2c2e1d343a786af0bad03de05e8009003a04ac07b801d0aea0bec0598b71088a2de207bc01d00f602cc0d683c916f5024603d80b3012203dc23d8b9d030a2e6a07bc005016615d42c99617107e21045ce8ba712562eb487787af2112103c25481cf039a1d0c849846d015a00d4096864d0ca61acc005409180f62d1404896168077212c3c3884106a62ccc5bd803b16f103d60f88b42817b03dc00e8169018a250c07d88eb0a5e05b405e88ef0ffe00540b9800501662e045c18b87071a2df205ec9430ae2031400e80b3017a03d20b4c0f7038205a20efc58906f10706004801d000a02cc5ba801d038204ac00e80b3035e04a45bc81c387222dca0e0c01d21b202ec0598b71035a14940598575017a10aa0b4c01d038503de07b80b3003a0314475816d02d256f49f8823f16b605ce00280b302a905a600e80c50166250c2b88169031a03d20b4c9430ae214e429788eb01f60dec062801d000a051400a8169047e007c1b4931d00a7014c0e0917500d2432c333874c82d300740b440f7803a00140b9873724c216241bf80f301ee070c2b3823f0b020f1c9508a36838702cc2c7417382e6060600e95bd025505ce00e8005016605cc0f88b3e82e700742b9816980f602cc07ac0f5035a16320aacb6916c625745ae414584d6113437e412b81662d62048c47b1675007601387610122009ca2782fb004e055400e851303e2153483f81f1108203543d7836f2a72334a048c483004e055400e80912c6e07c42ba85ff02560c2c2898cd2812315d404840d583e2210442580ab0f5e1e1ca9c80291a79024600e81f1063e15349a481810b2221043d790790252070c04c8091028a1b72055c3591082557c425401d804e18fc0ef80ab0a962f840558549003a05ca055c16903be02ac28980d4815702ac17d8026815702ac0ef89c717c5077e3b0802682d3055401341618c4e1a6a055c0270c7e05842ba876102d20bec0558be082d3009c31f876103be2f620b0c0270ec218fc0ef816102d250140ae887e82d3009c31f817282c3009c31f81690a92009c31f857509061d840b0858c83bf1064013908102d2144c013908102aa1d8439e80d4800f001c00040ab8aaa02aa0eec54f0ff5076e1ba932683af15e423941d585b21cba0e3c55124a906de31f83ea803f005c00f40f1863a03c20dac5b70ead046e0f6811a8363184c01041ad8906008205ec0bd004101ee059807a831b207c01041878012332a0a9c19500010346068826c8263065409840b3832a054a00fc01f016506160f8823a82ef0fdc3da416983e205a40b9c0270ec22f620b4c027003a1d845f0401d803a009a0b0c83f02bb223446141558ec200220a7c483010b15d4042414383ba0212086c577021905062a4848507320504420858d0a52149c22d41419012208448841278e4e1d4a086c371004903c61be86f9028102d640880b481bf202c3d940d397f6469c5fa40b7912e206405ac57525fd023e04782e72815023e17385d280771e6c306402983e20bf2013c513004e00ec5674027804e00a463f803b804e023c34280b7049e472405a803b02da498407785730a8e057c56f40b7804e023c3ed8685007602d400480b719d21e4467c40b78ae6009c04791c902f249843ec809106fe1624a608119016a00242a3803b02da03bc3ed815f0ae633b40938084816b009c0478685018a093c3ed84830ae602d40428ad48077060c01d80b6819f037c44b408f811e2b3c0478ac501a6033c04780270b36093c1bd80f108f611fc28d8b0881e315dc2a3858d124206c4848818126920c7c370852f2a8e508a069c027011e2b1401dd5a9007605e42d5838480770dec3df81e7028600ec29b8154819f023c56b40b98a362c3a047c027005231fc0138029019e320404780290306321c63e890f18f1023e01490910cd60ddc18f852f029e090419e82ab03b500a64a188eb01f614bc29c817f02f2046405981d70051009e05c850901a6009c0e3875310821ebc04780092a722a62047c0d3004e071c3a9884b0f0e210484487af011e00540789539158d03c654e91a705fa2aac2138a9e811f023c05cc027159d023e0478547004e034c56b8577016a4cf4a9c40b5802a2b1a047ca99004f023c01380c518fd023e01380d3011e031405c408f804e1a140628bdd0a8e009c93091c90d0a05e40b6837f289e031439b80d3002a05843a9883f104e4ebc370940b016a47b4158834f01e20daa013c08f004e31fa064ce6721060bf2047c02701a600542cd806f11d603ec2e3857502da03242a6808f021a044c08584770176164c8728794821b341c6928d211a2e0dcc36040c997d630445fa895d1819031e185918e804f034c01380c701730024a9c87af108202e2063cbc1004f009c475817902fe166c2ba85c701f601bc0698015018e04340648139116254e209cc015192104362a380c91aae346469b8139073503262a3875310821ebcb05810a804f23ac0bc817f0b36171c07d806f0a8e034c0648575027e04342718477004e164a069c1f1153207c45e481f102ba031434280d32bf22f740b0c575239205b493080ef178e) (ReplayFast.packedGroup 6 0xacc31688430f5612e40d540df8086162406f811d26a6250c2c7411d81be00740138043056604ec08e81f1090602142898aa4823b07c455540df81be03140a740df8302050c0a7848301be152c1a98a810aea41fc135844521ee21040558a8b0c920dbc9ab947528be29fc54382110771037e0a780df003e202c08e40df829e050c2c5848301be2a4a0a7c143029e002c0c281d52ad22dcc27f8b7483ab050c0218b32830b053c0058143023a128c5ba41818286010c53e414f9506050e0a7879302860acc013801d02760fa40c081270a2622ecae080d483031e4c2a6801d004e0fa42b984830b26210442587af0f0e54e417e85131a79053e00e802707d2053c093851315c1053e1598027003a04ec5734143829e1e4c00e81430a96010c54f830520fd053e00e814580862a6a0a1c2b3004e007409d8043155504ee1bf87692a860d9c40093c90dde061208ec01d028a010e159813b003a007c06d814f03e614b402993bf210204a419d85890d1e250c8e4800b24c253041d9811d0086013c02895af16ce2d8c0b8934b27760cc41f0845103fe11dc394825b14621c640a188811725053e09d801f029e060445185890d1e250c8408c7e830304ec00f8589128642040c0414f8276007c347814f062204ec00f801d056616241bf87db2392420429694c1232a0474021804f00a256bc0ea8cb70a5a472408e858906fe5304930908112861f6c0b893bb06620f84912872904b628c42dc8c5a83ab007c2968129239204740b6858906fe530484089430fb6007426981930356077c3d583311086597423b93ce829f04ec00e85890fb6250c5bc414b8a8e1d4c24f84be827716241bf87db0276052c0f9814f151a10041b28a80829f053c549414b83d607540f0814b02b713fc127414b83aa07ac09d8a8106220784059854b0b120d4c159858b08a6210442190890f561d043a18649158a056c0a585110906466c24d8f890a6a22a20f5c1d50fb62b520eac3e903fa0754072c54b0ae60d4c059831108a650ac0728269108204a419987d121120afc3a182032b0d07560fe81eb07d215cc03a813b088a2a2c0ea8a8283fb07ac09d87db0b122a4c05983112856120c9e788430f56056c57341eb82760fa42b981eb024e42040598445172d07ae3ed813b039a2a4a0f0c0271502228c567414b811e055407081e10296101a0f0c1bf0a2214f424d95ee83ab0dfc2c4942b0c424f7c0a582570bf61fbc2e5413b86fe16241598737004e1e5c09d41cfa102009a0e6d0810165070e3d78386800b001403a80268383002c00f858f16ea14b49a5812905862db20d6c01516b506162c4826e8303009c5ac4173a8b60fd20b4c00115090556288902a825f0f0483085bf0dbd04b610b881482571e8c8ca40f58a5611b2065d321026102f600581f3003e00243ae93d100770d4c188884110961f443c384cf06662f045f080dd0255002e00f801d0076002405e800b21022d6a005c01d0076002405e8b3503e2032c5c2845d0e6215340e2890101f60dec2b9801f090641fc4e390f716b620fc4208b870c92192c327859f04d6209c3d79089088e0a549dc94cd291605b401a86af01ce2e0409787d50f421ac4208800a81cf1ebca668129218e0cf49ab80dd2a360e9c26081652b024502065c01d0076002405e801f0a9a07c44e3880b170d02f600f855f002900ee00f801d019600c42c4803b0d1e250c2968129038502d605a81d6807700c406280cb0ae62154065801d00762dcc0f8835b0a9615cc00f801d090641fc87b8b591082211432480dd0f5e422440394cd291604a435786950a22546c1cb8b6e807700745994031819600ec00f852d02520e44840801d00622d8400e84d30076007c475816d210202f2018c0cb0076007c296812907224efc19d908109a6007401881e302da2d8405ec23f02a900ee065854b0ae6134c00e80bd01ce00ec1bd80fb0a960acc00e858b138e41fc5b480ab04d60dbc14a8b91045e1dca01dc54b0e7a00ec37140e7938e2d12065c01f003a039c065812d01ea00740a2c4e520fe212c3c3801d05fa2e3c5bc809316a903d600e80f4825b1624269801f0ad2202c1fd87692822452c2e2841326b60b44257412b8cc20a1416090b881ef037433083672179032e00f801d0196039e990908116cd032e065801d01ce2eb427289c681cf00740738b45003e007486088410f5e54e45d0956f16d1039e064837106a61ccc00e80e701f603dc0e2854d21820e5491e8841103219bc3d7825328f2099c15a833881ef2cdc2268b3081cf0dc4599854d1381032e2b9801d03e22d1407384830ce222543c180bd0a46151c2368b3d076e144459c40bd803a02dc073409186220432029d321003d00c60fe8b72803f024407b89430a5e1ffc2b880c501f6007405e8001016606b400f818d011a00c42c988ef0195007e07d89430a5e14e400f87ff11d603141bd8369263a075402984b681ef02440c081c08123007403d80bd0002001405980f706f603ec0488b3516fe2e0c1aa84890ae62d6cb35859f00fe19bc0a29617088e2e1a048c01d000a02cc0488b63012202cc00e812b16be00742b980b3088a4f944258b670f0e0bf4aa18b5c8257007404880fb01662d7c2b9801d01664f9441f888d16d21aac41a8b46812303ec1bd801d000a02cc1358295044e))))) (q (q (q (ReplayFast.packedGroup 6 0x2cc09c83e9011901fe012803b17fa023c69f4079804a02cc03f80b50271009609d803b00f204c407680db0086022c01281530b16032c11f8771277e160409b921102870c3c61c413b80f2054c01280cb027646940a1804302960dc413e923d021a1b843378309061e307c2f28c88829704ec012807902a600ec64b41438a8e152c69140cb80f2032c076c02500f2054c563802500f2054c076803b0262010c1c5845915ed03b6012807902a6034601d8af8804b010c01d807902620c4401280d10b1603b43b8813781b6022c11f93bf0a5a3e9c2c09211065103b601d807902624c8406840e581fa5452068c0d109fe0092068c24f00f20444068807900762cb40728ad681a301e4012803b0262037c56b402580f20444068804309c201e401d8131004a42046594025826e00ec03c80d106a60c442a388a31ac215cc076802506de351a09bc0d100f2032e01d80ca81a301e40688111ab461bca068c0790076034459088a316590346068807900860d4c01d81310222120cb1f9495028903461a98079062200ec12785730286151c45181370f4a034401288430d5e1eac1b781ab02da2b0c596803b00f204c402187f5028a195432d82091441051601d8b06828700ec590413b839a01e2088d4e503220dd42b583690dfe4e740a640ed80f2134c01d8131032a010c2c5808b01f61904076851c80f304441b8813b0aee01e400e80010086050c291854b170a0d4c241882b0ce203bc5b386ad055a21d20a1c9c7022104ee0298078822301e400e80430076044408ec4e1174d0446005807980f200ec54a811108b22a4a088c07902220fa45404111807601e454a816901922a1c540807900762a54021838b151606c42a496170cde434453f407980861e5c0134043823a002402186f30fd21ebc2568079007605743f3404380f20474004803b00862f8a048c353012101e601d8681023a04c42c5811100f24c8461f4079958a00ec03c811c8223047401d813100124f444258ae90f0e4c8484082fd194608fc088411d823a04e401d8b7b138e15342a38b5916662dccade8a828273009c00e83e8823b002c09c8409023904e60058139039e2a0a09cc11d0016120c2c58499007607d208ec00b00762ba2088c009007634044518cf481cf2d0ca9c8b9e81bf00ec2c5828a81a304dc0a540bd8076007c39e8642816b00ec5908aad011f070ca9c407f8076007c54a4079a10204c2033c03b0a9a151c608403b80761cdc03c807f002a16241bf8009239249843f880c528ba429412b807503260c94033945a80ff00ec03f80c5001101fe047803b00fe02d40138346816b498407791c902da00ec004837f0b12420403a83650f2e02cc1278575080206345bf815f1701023e01d8009018a1f6c03fc1f1153901e60478079002a0004192806702e501e605a803b00fe12cc05e801d00f246940d680d120fe212c4738c8881a3023c05a803b00fe12cc05e8079003a007c0d680d101f6111c04580bf29ca06241c78139027e114c42087af211219d44e686490d5e2f0c241846320f2323c094832e81a300ec64a4079817a023c00e803b016a01fc259837d01f6111c068835700f2037c241857501f6111c135837d052a007c01d835700f20444231859f0b2643dc420884b0c9242243c389cd292a1abc0738d06822303ec08840dfa0fe212c3c3949517621d2c5f2407984d603ec14a8079003e00740058b830aea120c0c7819121ee187ca8040d189662e145f6907f06aa212c3c3949518861d2c68540bd80762b1c01d80b5011e0fa42b980bd090603448e4926101fa2bdc1ab90f70b5219245598aeb2ab20e3a068c03b01be2a1401d80b500fe12cc0478483017a0d5c1f4857321ee19249ab8593108242244e686af0b12212c3c3803b153a1e4c575953503b24f9caac945f042208ac04382af0bf6095c068838481bf00ec05a8af6817b0fa42b9803b016a2bdc1ab966b15dd01fe04780c500762b1c05a808f00760fa42b9908101661e5c03f85f516fd02d6047880b011e00ec40080b3004e2d6a047c0090077037c0f980df0076010e2f484ac807702d42a580df0166047401d80fb06a6010c05e808f027613fc2ba848320fe43dc42586490f0e0bf45e5814317ed04ee01d80bd011e02d406f83110a96047407d844702da02cc02184530b52210442288432112201c3d586750356192409486970d2a144409d8bc501262eba09dc0dd0286546c1cb8bf0817b037c05a88a3023a00ec07d844702da02cc405837f06a6010c09d848301ba09ac2ba90f7052a192411390bd058a0cf45fa80f1177102d608e803b01be02cc4058043090658fc17e8bfb01262ef201dc04301be00ec4518bdb09fe2f7401d80df0a96010c1a988a317b60474059857308a616a44208bd509062f0484481df21ee1d0433786490d5e050c28880ef016a2f5a01dc145023a037c0598043007602f483f8c1509fe303a0a2c11d01be02cc021873d09460fec01d80bd0aea108a0a1c0d1088e03741c783a92a36013c142411d81be06540219353062247240b6811d0a9a07ba08ec04301be06549a980b3028a202c08e824f07d213fc09dcbcf11462f2208ec0430b16037c0ca9261028a03f4059880b239205b49a9811d011e2aac2d48a9f0df2077c1c792790cf22a641d480e30cb2055208ec311032a) (ReplayFast.packedGroup 6 0x2bd40038b28800b146400080050f2e2b4a005c3c10c2a04ba004d4bd0e81001e8d38b1c800b000428c8ae4800300040f8800903e600540028007167e13845994009800e001400f8015000207cc082800b00f20022005c001000a007c8408007002a07cc00584e116c5002e0058001000a007c8408007002a07cc00e802504722d8a012c001002a07cc5b9401d800a005400081f3234e1ae444287d30381002e002801f00024204029801503e62d9a003c005000207cc0054005802a00040f99353003a093c002934b0b0e001c5438a8506162a0c42e80e50fe203849aa92450b022a4c09481c71519007600081f3002a2a0400a800103e6009c5428025152600741bd803b152a4d4c1b2908104d606c40428a8d27be150420081e30dda14ec0b6838f069e2a1c15080c6804f005400081f300762a542bb935327e2001c241960109aa2a2a012c001002a07cc540800103e6005400e837b26a60da40128a8d0a82078c1599355263a4364269803b00c209ac06682f9071e0e2414f40258566000400a935303e600741bd803b152a15dc25884b703c603bc241952f0ce2033a00ec00103e62a0c00ac00103e2005400e803b155a583c05b952e802b009c3cb8001003a07c401280150012000400e802703e200ec5569101090602145904015800200740f88015004b2a6c00e803b09ee009c03a824f0ae644048409601090619c423a40158002007401381f100762cb455690d9263a440484080bb02522c8458c814101710006014800102720054021803106e215cc0848029002a000402180310a9600740a88139004a2a7c373827c808700c447d803100520054000801d02a204e4012960f15562a7c47e86e704462a8a018c043006200a400a8001003a054409c857300762c1c1b78108808700a4000801d00762cb401486cf0076005400088fd064a00c42a681390ae6007458c93e510821ebc45f8ac2806300a4000801d00cd00a603f8029007600c400e8b8700d601ec1ae804301f60dec2a6801f0aea41fc64b82bd109634943c385630236023c3a58d0c80f701ec03fc8fb00d501ee0188043003e00a401d8d2d01ee325a03cc4e1170501ae012802900d612cc01d89c717dd01ae0148025008600c400f80f7178500c6018802911f60342018c029004a2a72014c043005201ac03c87330aee01ec0e2854d06b2164441f88410f5e12b403f801d007600c42708b8a80ff0dcc151923d0fc219bc133825280f700a403c811100f501e603580790a9a240c014801d008600ec018811c80f3009401d8bfd06820bf2035c02900f215dc035854d0b2201fc02188410f5e12b400e803b006227e43ce8ba480ff010c01480790aee01ac2a6859110821ebc256801f01ee0074021803b006227e45b1407b803a0094021803b0062138459f406b8052007c03f856300f601e40218375003a009401d85ef011e01ac046408f81f60374135859f052a43348658165083e104c3b1964480ff01ec03c8029003a0094607808c80f701ec088807880f700a400e80250086007c07b8b3080f301e42a6890300fe00a403d804280ff00a403c875d001501ee00e803b13f22e9a03cc0290076009402185ef177d01760dc841a805300a402e803b0b1609e2014c079005215dc02e851300f615342c8884110961ebc3c384ad05fa2a1a03dc02900ba144c012960f012229f203cc079005201ec03f854d0aee164442087af095a2a0203fc02900f201fa03dc0790052017406f808f016606c4012807b072a09f4b0b83090dc219bc065408f804a01ec046407f804a02d203cc51300b900a603380790052153401d8a950efe2c1a014c1392182212c3c3802880f3019c03c815900761d7454a407980ce01740138139218220fc87780df027215cc013804300762c6428f8ac280cf00ec0128aac80bb009401d8079181e023c03385770b2220fc420884b111a1ebc3c380ab00fe54e405e805c8157009403c8c0f00ce15dc2c888412112023c0698025181e15dc1828590811f009403c8c0f00ce15dc2c8884110961ebc3c3808f095a02ac07380bd8f363182055c02500f2303c03385770b2221043d7808f2a72010c0138371247a02ac33790d118d5023e0128079181e019c0468025181e010c013813906e248f433790d101d901e601280670aee01e4047813900fe0d4c05e960f021902f618886a2811f032405e808f15fd02f60648025153d01fe09c80250a9a164442087af097251e203cc15900ce01e403f8027017a1d740478a8c817b009401380b5ac1e02361b88353004a010c13e810d247a1b841848311165e19bc2f2407f804a583c021826b06e248f433790d12b05019e012803b00ce0d4c05a807f0272226c05e808d0f5e1fa4014c029028902f6012803b066e2ff203fc353004a019c2b9807f06de125205ac159004a02d2046c139007612b454a4079804a010c00295f900f2093c2b98591107e210444687af2112023473380bd004e0dc491e866f024e434406a80d2824f03b404780ab18d503b60128bb9024e2ef205ec005049e02cc01280e7024e2a32046c025007602f437b4079804a57e403c85770b2220fc446835306e209f4086923d0dc20c24337808d1cce009401d80cb0cfa023c54f40cb8166010c2f28a7f03b608f41ba802702f60d9c13586cd0f6e0a1c0e58282811b)) (q (ReplayFast.packedGroup 6 0x3bc2c4837f28de012c062944f10f61a1403f85190a2628dc518866f211603dc01880d0811303ec27195bb027e124a042c1810cd2124c240906280df01bc04c80f080ff01ec08f80b5010a0dec07d807f0ec209ac0868295044e1ec406f812d011e111c0b68089028a1d2c065408983da046c16287e928d20222096c26b00aa047c05a812d028a046c0f6888f0fd2517c04481fb28cd04b608f80b5214a0ab4044888f01bd01ee096807b1cca143467a850319e215ec338952f112622543c08783028e145466f414789020edc0eb846d01de14ac4d19240825b14348e4816d24c203bc281807b1cca33c42bc877919ce11f420781d50eda073c9e4846f0dc204b203dc07b028e140c7328cfb03862f748c98c808387399428c8b75038326142e4414780f6146473291c902da27845ba8439038633545ee830f06aa07b4b32407b893e39942bc81470d0201ec2a7840f039612440e681c10e6619c4a9788910f9e168473841c18922146420c80211cca339468083990bda07020e6c40f0a9e5014328862310fe221c19a888d101a47140ee8ce4839714640a3807b08320084207847d0a9e39943408579093e07340e88be30396464c39e86510c4619a472441d18e6619c4a978e4d1ded072e24f8579028e01ec23e8519083200840e581cd838a07b42e48ddd0895072e7328d01038319945f141478c12051c8e4816d24c203bc2bc80310a2a4c7c93080ef1cca45640e0403180624d0c0eb41c199c633740b1c1c112c1051e8e4816d24c203bc1bf85790a32399423b8491091e00840a3840f268a0edc278866f12c2204c3d790890b9250145eb85cf19c5051e28c848f0042124423b91c902da4984077873709a612c4732858319ba07440189345105220b420687af0f0617240eb8bd90cde15840e98765281501ee2bc849f09a61464732858300f61244247802119de3374338952f03a2058c4498cd10f020ddca4c84de80f7160c0a3807b03cd051e732833b06da0ddc0a381cb19de336c9df830f0f0a2f8a0e5c67102c6072c66893bf17a9051e1bb833b1cca1a042bc849f09a614640108b7b121a4efc338952f0efa2ccc44981c50aa61e040a3871120c901ee28c8e6502da01ec5bd952f112614543c0803116dd01ee0b68e650d02134c0ec8cef121a14543b787252d2a339468081cd00f612041db855106ae21fc6e4903c83b33994a97889111261ebc3c085c90062145466e8bd7210231ea0eace650a2a143466f41d19cca0edc67441cf876e33c20e6c88d104e54bc0188cfa839717243c287ad061e2234a978cda838f146401041c38ef21892072ca9901ca39945e041c1a80e204a004c5591cce002444886af0f5e074416f41bd80720e8a0d8c0a50362231c74841b1834e3c3478541ad819205a40938607015506ae063865102a5065625586d8832342046b3418f85a62194348869920d102f632880bc831b0cf4a5c40018002556a0c2c00118e5047e000811e804300040104181800256620bec0012aa105ee000942082e700045b2416980022c0a0b2c0011905057e0008b7682bb000467e4159800230620a9c0011629053e0008cd6829b00045fc414b800234220a2c0011a6105060008d42827700046a2413980022c7209bc001182504c60008c92825f000468d412780022bd208ec001171904460008b40821f00045d4410d80022e52084c0011975040e0008caa81f300045a940f7800231b207ac001188103c60008c3281db000461340e7800231c2072c001179903860008c1a81bf00045ff40d58002301a069c001155103460008c68819f00045dd40cd80022afa065c00118b103260008a90818f000459440bd800233aa05cc00117bd02de0008cf6816b00046a540b380023562058c0011ac502ae0008b2a8123000465e408f80023532046c001161502260008d10810b0004670407f80023292035c0fd071d00de035874b045e0c7431a8037002501ae04290d100d601fc19e808e80d70214868807f067a01ac43b80f1221501ae04290d100fe0cf4ac9874b04d64344042806b011a0244142912301f60dd404494d7014502261f884f901122c22048d0d1010a083c142822f2256179c18e8036811b1d2c8688497020e021403f833d045e0234047c22f06ea1c54aa7406b810a43443a5808f00d60a141078012811f0214868807f06ca1d2c4bf820f01f60cf4ac98d6701fa12d2046c31d04c5021625e874b045e021413d88890162040caab4085a1a21d2c117826b06ea021407c81bd0556110c1a790cb22561a7a042c0b1126a55d48c5955702fa083c89585e704bd01fe1359591217901ee1db8481208101e62bc8759112622543c0878301ea137203ac4810b6101ae2f3912a80cf1ce439d808680a71db4029806186fa1182029c7f72649010e0008b0306162bd201dc33b253100c62bc849f116900a62b093e8804f009c28c80012392031493080f3070a513c43d802900620c9c61940318002025c619402980024724062926102f2513c1bf8737023e0dac0878a36804f000428c811f0ee2000401480310ec2009c64940318002556c34080311fb9009e000876111d605b40138cbc80630004aad86810f8630ca014c001063e171caad86810ece3f72013c001196a257464f4025887e494a00fc00115a500760008ae4802b000469540078002) (q (ReplayFast.packedGroup 6 0x31c2bc83790cde058c0a9801f04d6020c07d80d3024e031ca278191019255a48e48133027201ac20e80e3075219240aa404b833a3a2a01fc1a3033a3c4201dce8f032e3a72019c1ed1549009e76c86871db5008ea5b92a4802b047c00e4001807e059401381af0ffe0364297800102d6081ca5f85de8003000401d85070029000601f803b0c7e56f40198021035e047c3b88023002a0004340948501e2027476d819d02563e02011c7ff0a5e03641b281af0c7e00cc01f811f06ee23bc01181e70376025402780f10f4e0c74132403b8066047c39b837f0096009c8e481b706ca036402b818b040e1f742808170804f00cc01d80210a36009a01dc03b007e00cc044404b806600fc01d944f0042012c04480bf239206bc1b280d90312059a044c0b903da02f4048405780ae06ba025c033023e077c43b803f23a100ce06e808b210200fc0259081007e02e406e808b210200fc01d8089011e024c0118032812700ec01f80dd0116022404886490a1603c2048c55906ae1d0c20e8091111604a43c3811b029e03c418a83b4811f037401f808e812310740998186811f123408a809d01e1022e04d80268113057c01fc03b018a03ec00a803f012254bc4489089280a040c40b80ec807f031400a837b01f600ec2cf87610f6209ac33790cb219a255c20f861d0d3e00fc3a590a5019e03e40c2888f01e900fe1ab808901c204440a6952f0afa0c3c44886ad211200fca02881701a902261358559011204ec08e888f2a5e07b40a588910c5e519a044c17d011202ec06e802103da1f8a044c8e5050900ee04580c5023e02c4a9788990f0e00ec045810901ce1d843d888dd021e056404480a10281022e08f815c810f403404390170d264052043d00d010e1a3480940878d124032042c3f3247501be265821a80d30ceca3940639ec63aa40cc8f1c807f07b4067403d8a66493a01cc371027900ce0bd80b910a6061a011d34b002a4fcc39487250e3601fc24086f903be009c28e8023076e02dc04980f6804712c400a80bf244a0b942c487370ea201fc0118039092600f420c843b00c600fc8278ec3203e1a742f080330ef61afa01fc6290c5600fc76483dd204d00fe34e803e8073411481e90430d3a18a4315803e804749e411f8015017e48941728027056600e4800903d20861a5415d82b9207e3cec7c48023009e467c1814039807600542c487370ea201fc249843b007a220403182bb057200e479e80571fcd00e635b86290d2a00e2031d025209a0f74763403d820e498201cc43b0d6600e4262806308621fcc8d1802a807300e43f988710dd6401c15d8f408073158c20c84b109a2129c09f8069074600f401c8edc80d33cc415d8ff680c7106425884c5099610c42199021037a3bc202bc04f076500fe3dd86ea80770054930811f01f60572018c6e700f10056018811f00fe1dc400a80010d02059403480f121021204833803b0c9210f4220843102ba02e4037938d20ae221c43081612072015483683dd0e4248ec76d403b8b760374840811f0ee2009c838803b2c8a1a54108906d226e09547fa901b0e2a18c483b808705d254440a5811d028204ec447814c802b047c3b88031004e01fc1bd80fb011e19bc86590cd010a022c13582951272441c01f84930902411c78290630d2a41744178037002a03543288158802b1dc404c80b1011200541aa84690d5900fe013807f08320374b22803f226e015c78390511dea3b5403180ad005a1ff406140998926008424090630ca204bc44780b2811700c408f8771010a009c045408581f60dec08f802700fe13843d888ef03c6021429680db1225023e08f87710062009c03f859f04a6021419f93bf0b3e022e08f80e502120244098888f02e501be833938d20e2221c21e886120720f3c34d4031806219bc000859f0ce20242018c11f004e01fc3b880310d0201bc034408982b207b4087406f820a1a0408f877100963f72034c49300dd012e05c81ed02bd00c608f8771004e01fc01880fb0532441c82b837b269e0a6c4a188eb09c214bc03481490096044c0858edb092610fc1e890388097441c01f804b045e09340ab404b814e0f14020804a80af1a5482a869507ae3b62018d0cd219603ec1bd8055006209ac85190a512724f0c485403191d6250c27a85390a5e432c08f8771004e01fc86b803100da015c41780a7008e010422a84930902234202bc11f0ee2138447590cd0a3a0c8c36a85ef28fe4ecc13b872c806323ac4a184f50a6e138486690cb01f60dec08f8771004e01fc01881130216124c21f808b01ae17e41c7851d051a1b5411880c1037d00c6475894309ea047c3b8802700fe20bc2fc929709c20dec28e84cb00ae132418c95d11215009e28c802700621a043b088eb02fe05e404480ec80df1204833404b9fba415c7a98ef903920edc09b40318a3201bc0138519006200041bd80fb11d64d3c089810b070a035c2494031804e146408f877100fe3b6c018903907b60f741e8906720da415c9568615268e0f02018c0270a32047c3b88edb00fe00c483683df0d2a419c838843d092500c60138519023e1dc47ee85eb23963d4c018810b022a3be424981c9030603ec05c4031a3aa21e4838869720cd009e28c858906fe4724342804b298205e401880270306046496f4031a4c203cc1f291c902da) (ReplayFast.packedGroup 6 0x2c5c447837106aa233400280eb0f0a19cc2ed8b1109f6093c2bd878b007218e430284a081b7001400d8b190a1a140c58894f3049d00fe00d8b19000a0c343038b1109f6093a00dc01b01b6008200dc37f000a0dbc06e8acd00362c5c1878785162213ec01f824e81bb001455191c924c21d54566403f86ba001406e8afd007e037e2868b1081bb10e400240db8a32001206cc43915f9035e0d481a5033e3b2c7a182251ee90356a9491e681a719c482b4037806e2c5a066c00101a5027e04f80cc81a72abc03a86c323262ac2068c55d243903263088637105e47d438a80c8819f40e482b80951db5008e011902e819b40b481f80951d9d032e7bc8fc3033a3b3a064c32b00c23f9204fc09f0122026475e409fa042027c76240c79d42027475340c59d12025c74240c3818a030c04f809d1d6d03167fc8eb5006a402a061ceb101163fea060cf77013e3db205fc72b044102f605e809101323afa05ececb013e40a205dd059013e3b4a05cc09d006a3b3a05bceaf1f6a02547df4063802a4152025c0630096068c0cb8e9a8097012c78740b3867644ba02ec05d01663eb40488fb88167027404b8fa8815f402c7fc8093200101fe352872c80bb3edc7d580931f81008e7688095208d004e059805d004201fc00980b7087214542788053015e197c38a926109b203fc05c8023282902e602e82cd14fd02de059807f0026001203fc07f02bd017602e8172816b00547df407f80421db4486842c80bb0dfc2c494c103ce498403f87370042157421c85150eda13c40c983c7282e243423085dd024a048c209805d14fd02ce54a801316f5017638b805c81630adc7a440ad815a3a8475380931d4501060208045031902be3b68060815b02b47d680951f7102b604d80351f5102ae284878e814f00341d840a58c3658a201ac3dd006902862408034813f0f6c01a409d87b200d204dc3d7006902661ea8034812f0f4c01a409587a200d2049c3cf006902461e6803481170f7c01a4009854a002201fc1ed011500ee01f803a80df06cc037408f8b8a06d203dc4f30d51000603d8000806f4bec01b40838622050a03fc9e100eb000400240738a1a16742cc929080bf19c45744057a37252aa021c487006900de08f8004803f00d42ca8fb4803b17c48b64015876e00d2004c3192c69001e20580750069001600f8005000e080400e4007800e0014004873706fe007c00e80cd28ba21f420340098156568c00a80c706ae05a400f8009019207dc0c8878d02a500560b48037000e15b400296110156007c1b980050d9e42e40a9865d0e6a1ad407780150fd6528201bc00729f2001600f8127000e0014064831106a6010c055837100ae0e0c0c880cd003a21f442e824f035a065401b40578086568c0554043803a010c127805f0272001c00f8365024e0014064831108860a847f68057018d010e0938007000a032402f813912b6010a02fc01f024e001c00280c906220d4c02f80ab00e6031ca97867111221bd484481912ad6054a039c05f000e001403981ad02b501ce00f800706ca1d3432b956f02a61b5c02f80ab06e2082435a80ef019a48bc00e405f800e091c00f4057a6aa2172021c7db018d00d603f8add00be02440218e6506f62b2c58786c30e6e006c0398c01161a0714398808315da4294a50805705420dbc04787e70fd21f843d7908927725334a02938d006a02bc32581f90185023e0218e65012207dc047408380be2c3c048804301261fa417e80828127010c04887af0c06023e28c8a88811b0c541d0405f80fe2adc1b8805f011a01cc97a807f0122010c6308acb061254bc04787c11619023e448807f06e20244ab0946715d9023602f807f011d017e046809300e601fc1b8809100862c345848357261a222c56e8acb0f0e017c01b838300420c3c02b4093811a01fc049809500ae2b2c01b8adc812b02441b8807f16122b2c328839d01d602ec184830b077e2bb2049c07f161902360468042812301fc04885190085024684c804315ba1b0c565408fa1022b2a046c66500e61464010850d06e2023429883110f0a3522046c50d25f6343c0e0866500e5022e0b7830f2cc9005e1e085bf0b7a445400b80191005022605281b1033e066a041c43900ad01ce03f8aa080bf464c002405780fe2bea027c4fb0759010e000808c802739940004009800a001e009800702d2007c069804f015603340048327024e010c1518057049e1b9c733895d112622540b687d70f060074178837b044e078c33880ef03ae023404f954080af166c00e400986aa02ac066835f064a007402f80c7041a22b405d800900ad017e1bd835f04d6507c19287350d9e5174a2d8257019a09ac1af820d00be24e4a6e404fa4c200741fa80cd064e0d42009c00702d2007c06980c91ace0d541b7830f00264984035801d0e6e09ac40080fd018e020c42980eb024e1924a50849d0e15004e85d80aa800f007c06980071232550c09380ab06e2004c06480730a62054a009c01f063e0074066874b045e025c0094007809e02ac00f808902a254bc44885132112001a044c0c7003e034c0648d67011202ac027d261009e0072044c88f024e08d435786d528ae04d409c407391fa55bc09380730271020e39e81ab01d501ce2a989b080d74724039926080af166c127404f81f64d2c127858901de)))) (q (q (ReplayFast.packedGroup 6 0x1417f8f89008202c4563403d812e069402e402d811a0374054800901b20164016800d097100b67948f2501223c9a007c08d00120122006c7150e3e02fc212824b01650026004808301c603dc072808d017a0364006837703ce03fc007802d085e0152007c08301c603dc000808d01b257ec89c85eb085e09d42a191770b7e023c31b400d801203dc000808d017a037406c800d00ca57ea006c0dd011a002400080f701b200942358c21017a00f4023800f001a1e8c08040478012038c072808d017a037406c83b1109a0eb4396842f09fa0b448e4806b2b5d00f60f4810700d22b12004c08d01b2308405e80eb0002011c0048051239200f4017826480a3037405e800901d6000402880658f4607940f3837b04e9014606c808d01d6011c1d8929f0045002607580470002023406c8008808f023406c872500a244e2004c065008e03ac1bb81e701fe3084004826104e9019694f83ad021a046403a404d80261b9c543404b95762b0435c8ab2808700040214009817a013405280952436002401cc72900c9002604a921b000200e406c800901ba012c53f404d81ba036404a803900123084026807b0b5e1c6c031c0df00c5012e050804a809f0084002804b8096013a026c0d90002093c03780952d2a00e4004921b0972013400a8f3c80df036404a8039001203ec8ea818e80133084037824506c2002203dc31905bd01562a190b100f61cb2026c0c5025a022c79d403d821600e605e8055009a00f438d8055009a00f404a80d9184203743d1929f0762033408a872900de432c16f8039010d015604a80d901be0eb406e87a2809b013404a80d901ba1e8c114404d812a03640269253076216dc8bb805501d6112204ac0010129025e0988112812b4514b4a80068103046c060803501163daa032c081024e019404c8ed481034174823809b1da1019604b812680c703ac0734059815e0164048809d200501667fd80971fed014606f80e6809f3ad408e8ea48097012c79481a91e31012e0d181a71f41009e02780270096027c06c913901be57ec02692ab01ce1c94027c04b004e013c7628ecf012e3b4a027c04f01160264824404fa0b2026c81f404b804e039400080bd00c6093a015c08301c603dc1fc8051099610fc2178177023e16dc015812101e212ba016c0e301ee0eb41d5800f0b6e16d407480948057014409090972c39009e065802b005a012c76980e5004e02f4919404bad2a00d472b80e301ee000403b402d819600ac05c80ba8057013c02580ed00b2041405591071fe203ccb4a88511efa00ac17680650f8a1f2488f87a90102134c07c84e701ea46c42248c211e9a3bcc7f59075005a17442d9820b22260acc419408190a200ac8838ff12d2a3df403287cb236a029c26580811e9902ae0558105809640c4065c0bd2c79013e025804f206258f496c80ca809f0ebc027800d222616cc07a83aa81db395c71585eb07dd032e0788135004102ae2f5963d222e003407a83b08097012c02ccebd017a0412025c08b026e016402583af01da029c2658f4703325a547bc404b80b2022c277804b01da032a025c3f90095016604580ab01da03cc08284d301ea13b42778c2100563de47c490f3220e01642ec8fef05da01943e287c9223e1ea410591b102ea0acc7a38117043d041606c80a7a22a029c1e040f381e203cc0829115014f16cc05340ab804203cc05540ed81c603dc21780ed023e139c88a83c10032573a09bc08b205a039481b41359ede3ebc0ce8ebc82670ffc1cf41318262025c04e8f3082633cf40488f34818b0314743412f8c22179c8e88053221504b604d80971d0d049e828808b1d9503b6076812682571a54345906c821f45dc08f4095882e047a049c09320a240a401a8eca80c3043c03091ec81270254049809b1d7d04a606c80bd0a7e01cc8bb8088824f03dc260811f8106150a04aced5012a40ca08ec1a51d0d044e0898f4482373a5c74a809d1d3101de07e81e700ee1ef41bd92190e41044e79d80931e65034610284eb022502c645480b080eb034403a40c9819201d202bc05700e901ce0398074809f013c03a403d807a01d2014c02900e9014e029807480c3018403a4119869a01d208ac8db00e904463418074821f0cac03a410d896a01d202dc05b00e9042e21c8074821322bc03a410791fe01d2082c51700e9040e17a807481ff466403a40fda48201d207dd1b700e903e62bf807481ef166403a40f589f601d2079c50f00e903c6282807481db156c03a40eb8b0601d2073c5a300e903962d0807481c7167403a40e18ac201d206fc55d00e9037628c807481b719c400940d98a1a01d205ec50300e9023628a8074810701d428a80548093001c392801a808718f403a403f9ed63dcc0498f768073020c38c40058086001201bcea5033e3ad2011d0cb031d006e05e8022800b00140e3801b06ee036c57e401b806e2bbc188801b162e0d4c002858303ce173c0b68aa303da599406f401b806e2bbc00d8b19000a00e4010803f111e2bf45518421159900e600d8b190072093c01b8aef000a160c8358afd12ba05b40f3837b15bd00e62818004806f00140e3801b1632001401b8aa30c324fc41b0802915fa2c4417a804929e6093c42e8ade806f00dc0f6801b16321cf401c830f15fa2ae40468acc8037001400d80d88073) (ReplayFast.packedGroup 5 0x4184a9483030006022402640058032001400680e52632004c00880010012023405e80dd01b20054219810306c2002c01b80ac8033001400680e52632004c0088009011a02f406c80290016007a00ac00d01ee001406f811f0022020c07280bd01b2006a009c001017a093c0468015007a006433780d901ba02f40468005001a00d40088001049e039423b800900261d442be8681151a0dc400a952f093e024c0188079112602a454386e10f02268c5104019817a0004127808d002a02f40468005001a00d400880e500120064019803d811a003400080e5000a00d406b90088067037406d40198066006201ac08301ee000406f969500ed00ce82580352045006682b80851db500460088715007e502c05e808d001a58f4000824f01ca002402f9057019e00647c084db20ed006600880050002023405e80dd01520eec01e805680231c5405e808d001a1c7c07b80dd00220abc434808f0bee04240c940118e2a00fc05e808d001a58f400080e50012037400c8011016e02a42f2802e802300640b6800d000a037405e808d2c7a00fc02280110082104c2068001049e039423b80d9020e03bc0218033002600540694033806600549a24043819a040c19e81b88033003407b85f6802300fc05e808d001a58f404180e50002002406e80d90a7a45dc2578073002200640518042808b00fc05e808d000a0034b1e808301ca000400480dd01b210cc0209177095e01cc00c94b7008702240098671019d010607b80df023d00fe002800d01ee037c308803f0cf6104c08f800d007e433407b80d922ee455201fc08d000a003409780c90c66184438a80f701ca037c00480bd01ba03643a8805300c2004c33f841326b6115409484af003201f2006c00d0e4a018c002403d8c6218cc03380eb01be04940919589037100de41991e6801b0024046800d000e5a5404680bd00120034003802d8f7a03f2006c0bd010a0234004805907020172002c009011a02f406e8021000a00f4006803f01c600b404280c30342067c0638036807f020c04680bd000a03640758016807b0234b4a8004805b023405e80052212081406e80d901c2038ca9480d1009d003605e800d011a58f4002400d800a002404680bd01b2003404080f701c6020c00b401b80e60484985807e801b001405e8084800b00b4046800900861c9400d802d01ba008401e87250086003404680d900020354002860e807b00b43928043022100b60218009011a017404680090086016400680dd0042067c007c0a1007d003602180dd0042002404680bd001e01b400091c1015200bc11294b7008a0ddc07d802d007a1c7c38a800d04a2)) (q (ReplayFast.packedGroup 3 0x2f406c80e301ee020c01a80168017000404680dd0016001407b85f7077603f2005c00901ee000c394872b011a02f406e80d90022004c2358027002a0064005915502550066000800301ba0c7453f401580060364046802501f61c8c235805b00021ca405e80dd0076002c18c831d0972012c7aa401380061ca4395808d0125004600187290e5602340158092801b000c04680dd01b202a419180368017038c07b87a307620eb42db842f021d002600080bd049e0234001872901690016001808d017a0374054831d005d000e0468009001a03940088013003e02f40468013000a000412780dd01b244cc0429695222a) (q (ReplayFast.packedGroup 2 0x45401140018012002c00187290e56023405e80dd000e00040068005002a02140078197012d001e001800b0e56001c009808d017a00b200ac0630041004e00580030e56001c04696948023002c04680030e5600e2004c00b00061ca4395808d017a03640048fcb1fa602740458fb500e23aba005c00b011a) (ReplayFast.packedGroup 1 0x6000404680bd01b2029c00840038002002c001872b01b200748b6813301be)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34363 : (runProg 6 (evenMask 217) (s34363,get4 s34363 0) p34363).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1.H2 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6229 := (m.poolC false [9, 63] [12] 0 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6319 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 51] [12] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [27, 34] [12] 0 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [12] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 51] [12] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 53] [12] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 54] [12] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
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
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h24 h32 h39 h56 h64 h79 h80 h96 h103 h108 h120 h124
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u88 := (R u24 Z1201 24)
  have u23 := (R u56 (R u32 (R u24 Z1210 24) 32) 56)
  have u22 := (R u56 (R u32 (R u24 Z1216 24) 32) 56)
  have u20 := (R u56 (R u32 (R u24 Z1219 24) 32) 56)
  have u8 := (R u56 (R u32 (R u24 Z1221 24) 32) 56)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s34363 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3644,Z7697,(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4476,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1860,Z5155,Z1860,Z1860⟩,⟨(R u49 Z2578 49),Z6420,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R (R Z162 u8 8) u20 20),Z3874,(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨(R Z1142 u88 88),(R (R Z4736 u8 8) u22 22),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u56 (R u39 Z2036 39) 56),(R (R Z5425 u22 22) u23 23),(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨(R (R Z2837 u103 103) u120 120),Z6753,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R Z349 u103 103),Z4069,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1409,(R Z4843 u8 8),Z1409,Z1409⟩,⟨(R u108 Z2272 108),(R Z5586 u23 23),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3038,(R Z7080 u80 80),Z3038,Z3038⟩⟩,⟨⟨(R u79 Z544 79),(R Z4294 u20 20),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u32 (R u24 Z1623 24) 32),Z4984,(R u32 (R u24 Z1623 24) 32),(R u32 (R u24 Z1623 24) 32)⟩,⟨(R u109 Z2411 109),Z6020,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3333,(R Z7394 u64 64),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3708,Z7736,(R u65 Z29 65)⟩,⟨Z932,Z4564,Z932,Z932⟩,⟨Z1937,(R (R Z5317 u20 20) u22 22),Z1937,Z1937⟩,⟨(R u113 Z2616 113),Z6533,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z188,(R Z3974 u8 8),Z188,Z188⟩,⟨Z1254,(R Z4758 u8 8),Z1254,Z1254⟩,⟨Z2107,(R Z5452 u22 22),Z2107,Z2107⟩,⟨(R u49 Z2907 49),(R Z6783 u80 80),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u65 Z441 65),Z4103,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1453,(R Z4888 u8 8),Z1453,Z1453⟩,⟨(R u45 Z2298 45),Z5632,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u124 Z3093 124),(R Z7200 u80 80),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z573,(R Z4343 u22 22),Z573,Z573⟩,⟨Z1736,Z5041,Z1736,Z1736⟩,⟨(R u108 Z2478 108),Z6136,(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨Z3385,(R Z7436 u80 80),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3759,Z7772,(R u65 Z62 65)⟩,⟨Z985,Z4616,Z985,Z985⟩,⟨Z1964,(R Z5347 u20 20),Z1964,Z1964⟩,⟨(R u113 Z2714 113),Z6596,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z269 u8 8),(R Z4002 u8 8),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1329,(R (R Z4797 u8 8) u20 20),Z1329,Z1329⟩,⟨(R u108 Z2164 108),(R Z5509 u23 23),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R Z2972 u60 60),Z6848,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨Z485,Z4138,Z485,Z485⟩,⟨(R u93 Z1488 93),Z4916,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2325 109),Z5697,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3181 u64 64),Z7263,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u108 Z611 108),(R Z4384 u23 23),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R Z1812 u103 103),(R (R Z5088 u22 22) u23 23),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2513 113),(R Z6229 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3496,(R Z7462 u80 80),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3829,Z7810,(R u1 Z100 1)⟩,⟨Z1039,Z4686,Z1039,Z1039⟩,⟨(R u39 Z1987 39),(R Z5384 u20 20),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨Z2780,Z6676,Z2780,Z2780⟩⟩,⟨⟨Z291,(R Z4032 u8 8),Z291,Z291⟩,⟨Z1358,(R (R Z4819 u8 8) u23 23),Z1358,Z1358⟩,⟨(R Z2212 u44 44),(R Z5546 u23 23),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2999,(R Z6917 u80 80),Z2999,Z2999⟩⟩,⟨⟨Z506,Z4172,Z506,Z506⟩,⟨(R u93 Z1532 93),(R Z4959 u22 22),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2359 109),Z5862,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3259,(R Z7301 u80 80),Z3259,Z3259⟩⟩,⟨⟨(R u79 Z768 79),Z4432,(R u79 Z768 79),(R u79 Z768 79)⟩,⟨(R Z1839 u44 44),(R Z5113 u23 23),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u49 Z2530 49),(R Z6325 u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3589,(R (R Z7487 u64 64) u80 80),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3672,(R Z7704 u64 64),(R u1 Z14 1)⟩,⟨(R (R Z906 u20 20) u22 22),Z4488,(R (R Z906 u20 20) u22 22),(R (R Z906 u20 20) u22 22)⟩,⟨(R u108 Z1864 108),Z5163,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u49 Z2588 49),Z6440,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R (R Z167 u8 8) u20 20),Z3878,(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,⟨Z1146,(R Z4741 u8 8),Z1146,Z1146⟩,⟨(R u56 Z2044 56),(R Z5431 u22 22),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u56 Z2843 56),Z6758,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z392,Z4074,Z392,Z392⟩,⟨Z1413,(R Z4859 u8 8),Z1413,Z1413⟩,⟨(R u124 (R u108 Z2278 108) 124),Z5593,(R u124 (R u108 Z2278 108) 124),(R u124 (R u108 Z2278 108) 124)⟩,⟨(R u124 Z3079 124),Z7165,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4311 u20 20),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z4993,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 (R u79 Z2424 79) 109),Z6036,(R u109 (R u79 Z2424 79) 109),(R u109 (R u79 Z2424 79) 109)⟩,⟨Z3341,(R Z7403 u80 80),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3718,(R Z7740 u64 64),(R u65 Z34 65)⟩,⟨(R (R Z957 u20 20) u23 23),Z4582,(R (R Z957 u20 20) u23 23),(R (R Z957 u20 20) u23 23)⟩,⟨Z1946,(R (R Z5325 u20 20) u22 22),Z1946,Z1946⟩,⟨(R u56 Z2634 56),Z6548,(R u56 Z2634 56),(R u56 Z2634 56)⟩⟩,⟨⟨Z192,(R Z3979 u8 8),Z192,Z192⟩,⟨(R u93 Z1287 93),(R Z4763 u8 8),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2121 109),(R Z5475 u22 22),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2933 113),(R Z6788 u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z459,Z4116,Z459,Z459⟩,⟨(R Z1460 u96 96),(R Z4896 u8 8),(R Z1460 u96 96),(R Z1460 u96 96)⟩,⟨(R u45 Z2303 45),Z5642,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u124 (R u108 Z3097 108) 124),Z7240,(R u124 (R u108 Z3097 108) 124),(R u124 (R u108 Z3097 108) 124)⟩⟩,⟨⟨Z582,(R Z4351 u22 22),Z582,Z582⟩,⟨Z1756,Z5049,Z1756,Z1756⟩,⟨(R u49 Z2497 49),(R Z6168 u64 64),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3427,(R Z7444 u80 80),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3763,Z7782,(R u65 Z66 65)⟩,⟨Z1018,Z4652,Z1018,Z1018⟩,⟨Z1968,(R Z5354 u20 20),Z1968,Z1968⟩,⟨Z2734,Z6609,Z2734,Z2734⟩⟩,⟨⟨Z276,(R Z4011 u8 8),Z276,Z276⟩,⟨Z1342,(R (R Z4801 u8 8) u22 22),Z1342,Z1342⟩,⟨(R u108 Z2176 108),(R Z5515 u23 23),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z2979,Z6854,Z2979,Z2979⟩⟩,⟨⟨Z491,Z4144,Z491,Z491⟩,⟨(R u93 Z1493 93),(R (R Z4938 u20 20) u23 23),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2331 45),Z5754,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3206,Z7269,Z3206,Z3206⟩⟩,⟨⟨Z682,(R Z4402 u23 23),Z682,Z682⟩,⟨(R Z1817 u103 103),(R Z5095 u22 22),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2517 113),Z6272,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3503,(R Z7466 u80 80),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3845,Z7833,(R u1 Z104 1)⟩,⟨(R (R Z1065 u22 22) u23 23),Z4691,(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨(R u39 Z1995 39),(R Z5398 u20 20),(R u39 Z1995 39),(R u39 Z1995 39)⟩,⟨(R Z2784 u120 120),Z6684,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z295,(R Z4047 u8 8),Z295,Z295⟩,⟨Z1369,(R (R Z4825 u8 8) u23 23),Z1369,Z1369⟩,⟨(R u108 Z2219 108),(R Z5553 u23 23),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R Z3020 u60 60),(R Z6940 u80 80),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z510,Z4186,Z510,Z510⟩,⟨(R u93 Z1536 93),(R Z4965 u22 22),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2363 109),Z5956,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u124 Z3291 124),Z7351,(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R (R u79 (R Z774 u77 77) 79) u80 80),Z4446,(R (R u79 (R Z774 u77 77) 79) u80 80),(R (R u79 (R Z774 u77 77) 79) u80 80)⟩,⟨Z1848,Z5118,Z1848,Z1848⟩,⟨(R u113 Z2550 113),(R Z6341 u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3615,(R Z7545 u64 64),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3680,(R Z7711 u64 64),(R u65 Z21 65)⟩,⟨Z922,Z4496,Z922,Z922⟩,⟨(R u45 (R u39 Z1886 39) 45),Z5177,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R u113 Z2602 113),Z6497,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z178,Z3882,Z178,Z178⟩,⟨Z1193,(R Z4746 u8 8),Z1193,Z1193⟩,⟨Z2074,(R Z5437 u22 22),Z2074,Z2074⟩,⟨(R u56 (R u24 Z2850 24) 56),(R Z6764 u80 80),(R u56 (R u24 Z2850 24) 56),(R u56 (R u24 Z2850 24) 56)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4088,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨(R u32 Z1425 32),(R Z4869 u8 8),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u124 (R u108 Z2282 108) 124),Z5612,(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩,⟨(R u124 (R u108 Z3084 108) 124),(R Z7187 u64 64),(R u124 (R u108 Z3084 108) 124),(R u124 (R u108 Z3084 108) 124)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4318 u22 22),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5001,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2458 u44 44) u64 64),Z6068,(R (R Z2458 u44 44) u64 64),(R (R Z2458 u44 44) u64 64)⟩,⟨Z3359,(R Z7413 u80 80),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3733,Z7754,(R u1 Z38 1)⟩,⟨Z968,Z4596,Z968,Z968⟩,⟨Z1953,(R (R Z5334 u20 20) u23 23),Z1953,Z1953⟩,⟨(R u124 Z2663 124),(R Z6568 u64 64),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z3990 u8 8) u22 22),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1304,(R (R (R Z4785 u8 8) u20 20) u23 23),Z1304,Z1304⟩,⟨Z2136,(R Z5489 u22 22),Z2136,Z2136⟩,⟨Z2952,Z6829,Z2952,Z2952⟩⟩,⟨⟨Z470,Z4120,Z470,Z470⟩,⟨(R u29 Z1472 29),(R Z4906 u22 22),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2314 109),Z5667,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7248,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z594,(R Z4364 u22 22),Z594,Z594⟩,⟨Z1762,(R Z5075 u20 20),Z1762,Z1762⟩,⟨(R u49 Z2505 49),Z6184,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3454,(R Z7450 u80 80),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3773,(R Z7786 u64 64),(R u65 Z70 65)⟩,⟨Z1025,Z4666,Z1025,Z1025⟩,⟨Z1973,(R Z5362 u20 20),Z1973,Z1973⟩,⟨(R u56 Z2748 56),Z6620,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z283,(R Z4016 u8 8),Z283,Z283⟩,⟨Z1348,(R (R Z4807 u8 8) u22 22),Z1348,Z1348⟩,⟨Z2187,(R Z5523 u23 23),Z2187,Z2187⟩,⟨(R u124 Z2986 124),(R Z6862 u64 64),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z497,Z4156,Z497,Z497⟩,⟨Z1500,(R Z4943 u20 20),Z1500,Z1500⟩,⟨(R u45 Z2335 45),Z5800,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3211,Z7285,Z3211,Z3211⟩⟩,⟨⟨Z696,(R Z4414 u23 23),Z696,Z696⟩,⟨Z1822,(R Z5101 u22 22),Z1822,Z1822⟩,⟨Z2522,(R Z6300 u80 80),Z2522,Z2522⟩,⟨Z3564,(R Z7477 u80 80),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3850,(R Z7845 u64 64),(R u65 Z118 65)⟩,⟨(R u93 Z1082 93),Z4704,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u39 Z2001 39),(R Z5410 u20 20),(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u56 (R u39 Z2795 39) 56),(R Z6697 u64 64),(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨(R (R (R Z321 u8 8) u15 15) u23 23),Z4052,(R (R (R Z321 u8 8) u15 15) u23 23),(R (R (R Z321 u8 8) u15 15) u23 23)⟩,⟨Z1382,(R Z4831 u8 8),Z1382,Z1382⟩,⟨(R u108 Z2225 108),(R Z5566 u23 23),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u124 Z3028 124),Z7004,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z528,(R (R Z4258 u20 20) u23 23),Z528,Z528⟩,⟨(R u32 (R u29 Z1557 29) 32),(R Z4970 u23 23),(R u32 (R u29 Z1557 29) 32),(R u32 (R u29 Z1557 29) 32)⟩,⟨Z2382,Z5989,Z2382,Z2382⟩,⟨(R (R Z3314 u96 96) u120 120),Z7359,(R (R Z3314 u96 96) u120 120),(R (R Z3314 u96 96) u120 120)⟩⟩,⟨⟨(R u32 Z793 32),Z4451,(R u32 Z793 32),(R u32 Z793 32)⟩,⟨(R u108 Z1852 108),Z5128,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u113 Z2554 113),Z6360,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3620,Z7618,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3686,Z7725,(R u65 Z25 65)⟩,⟨Z927,Z4510,Z927,Z927⟩,⟨Z1924,Z5185,Z1924,Z1924⟩,⟨(R u113 Z2612 113),Z6516,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z184,Z3886,Z184,Z184⟩,⟨(R Z1197 u88 88),(R (R Z4753 u8 8) u22 22),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R (R Z2080 u103 103) u120 120),(R Z5445 u22 22),(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R u56 (R u24 Z2859 24) 56),Z6773,(R u56 (R u24 Z2859 24) 56),(R u56 (R u24 Z2859 24) 56)⟩⟩,⟨⟨(R u1 Z408 1),Z4098,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u124 Z1443 124),(R Z4875 u8 8),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u124 (R u108 Z2287 108) 124),Z5619,(R u124 (R u108 Z2287 108) 124),(R u124 (R u108 Z2287 108) 124)⟩,⟨(R u124 Z3089 124),(R Z7194 u80 80),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z567,(R Z4324 u22 22),Z567,Z567⟩,⟨Z1723,Z5024,Z1723,Z1723⟩,⟨(R u108 Z2466 108),Z6092,(R u108 Z2466 108),(R u108 Z2466 108)⟩,⟨Z3376,(R Z7421 u80 80),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3739,(R Z7765 u64 64),(R u1 Z42 1)⟩,⟨Z972,Z4603,Z972,Z972⟩,⟨Z1960,(R Z5340 u20 20),Z1960,Z1960⟩,⟨(R u49 Z2682 49),Z6580,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z244 u77 77),(R (R Z3996 u8 8) u23 23),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1322,(R (R Z4790 u8 8) u20 20),Z1322,Z1322⟩,⟨Z2156,(R Z5498 u22 22),Z2156,Z2156⟩,⟨Z2965,Z6839,Z2965,Z2965⟩⟩,⟨⟨Z478,(R Z4132 u22 22),Z478,Z478⟩,⟨(R u29 Z1483 29),Z4911,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2319 109),Z5678,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7256 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u108 Z601 108),(R Z4370 u23 23),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u39 Z1782 39),(R Z5081 u20 20),(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u113 Z2509 113),Z6212,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3489,(R Z7455 u80 80),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3797,Z7803,(R u1 Z90 1)⟩,⟨Z1035,Z4671,Z1035,Z1035⟩,⟨(R u39 Z1978 39),(R Z5377 u20 20),(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨Z2770,Z6660,Z2770,Z2770⟩⟩,⟨⟨Z287,(R Z4027 u8 8),Z287,Z287⟩,⟨Z1354,(R (R Z4813 u8 8) u23 23),Z1354,Z1354⟩,⟨Z2207,(R Z5530 u23 23),Z2207,Z2207⟩,⟨Z2990,(R Z6877 u64 64),Z2990,Z2990⟩⟩,⟨⟨Z502,Z4167,Z502,Z502⟩,⟨(R u29 Z1506 29),(R (R Z4952 u22 22) u23 23),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2339 45),Z5810,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3237,(R Z7296 u80 80),Z3237,Z3237⟩⟩,⟨⟨(R (R Z720 u77 77) u80 80),(R Z4420 u23 23),(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨Z1830,(R Z5106 u23 23),Z1830,Z1830⟩,⟨(R u49 Z2526 49),(R Z6313 u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3578,(R (R Z7482 u64 64) u80 80),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3861,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1128,Z4731,Z1128,Z1128⟩,⟨(R u39 Z2031 39),(R (R Z5419 u22 22) u23 23),(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨Z2831,(R Z6712 u64 64),Z2831,Z2831⟩⟩,⟨⟨Z332,(R Z4064 u22 22),Z332,Z332⟩,⟨Z1400,(R Z4837 u8 8),Z1400,Z1400⟩,⟨Z2241,(R Z5575 u23 23),Z2241,Z2241⟩,⟨(R u124 Z3032 124),(R Z7033 u64 64),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4276 u20 20),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u93 Z1592 93),(R Z4977 u23 23),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6000,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3325,Z7372,Z3325,Z3325⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4464,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1856,Z5133,Z1856,Z1856⟩,⟨(R u113 Z2558 113),(R Z6400 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3637,Z7689,Z3637,Z3637⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3649,Z7699,(R u1 Z5 1)⟩,⟨Z883,Z4479,Z883,Z883⟩,⟨(R u108 Z1861 108),Z5158,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u49 Z2579 49),Z6428,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R (R Z164 u8 8) u20 20),Z3875,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨(R Z1143 u88 88),(R (R Z4737 u8 8) u23 23),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u56 (R u39 Z2038 39) 56),(R (R Z5426 u22 22) u23 23),(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨(R (R Z2838 u103 103) u120 120),Z6754,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z380,Z4070,Z380,Z380⟩,⟨Z1410,(R Z4844 u8 8),Z1410,Z1410⟩,⟨(R u124 (R u108 Z2274 108) 124),Z5588,(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,⟨Z3043,(R (R Z7081 u64 64) u80 80),Z3043,Z3043⟩⟩,⟨⟨(R u79 Z545 79),(R Z4295 u20 20),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R (R u32 Z1629 32) u64 64),Z4985,(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨(R u109 (R u79 Z2412 79) 109),Z6024,(R u109 (R u79 Z2412 79) 109),(R u109 (R u79 Z2412 79) 109)⟩,⟨Z3335,(R Z7400 u80 80),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3710,Z7737,(R u65 Z30 65)⟩,⟨Z933,Z4568,Z933,Z933⟩,⟨Z1940,(R (R Z5318 u20 20) u22 22),Z1940,Z1940⟩,⟨(R u113 Z2617 113),Z6536,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z189,(R Z3975 u8 8),Z189,Z189⟩,⟨(R u29 Z1255 29),(R Z4759 u8 8),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2110 109),(R Z5453 u22 22),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u113 Z2921 113),(R Z6784 u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4104,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u124 Z1454 124),(R Z4889 u8 8),(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u45 Z2299 45),Z5636,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 (R u108 Z3094 108) 124),(R (R Z7201 u64 64) u80 80),(R u124 (R u108 Z3094 108) 124),(R u124 (R u108 Z3094 108) 124)⟩⟩,⟨⟨Z576,(R Z4344 u22 22),Z576,Z576⟩,⟨Z1737,Z5042,Z1737,Z1737⟩,⟨(R Z2485 u80 80),Z6148,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3413,(R Z7438 u80 80),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3760,Z7773,(R u65 Z63 65)⟩,⟨Z986,Z4619,Z986,Z986⟩,⟨Z1965,(R Z5350 u20 20),Z1965,Z1965⟩,⟨(R u113 Z2719 113),(R Z6597 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z270 u8 8) u22 22),(R Z4003 u8 8),(R (R Z270 u8 8) u22 22),(R (R Z270 u8 8) u22 22)⟩,⟨Z1330,(R (R Z4798 u8 8) u20 20),Z1330,Z1330⟩,⟨(R u108 Z2165 108),(R Z5511 u23 23),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u124 Z2973 124),Z6850,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z486,Z4140,Z486,Z486⟩,⟨(R u93 Z1489 93),Z4919,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 (R Z2328 u77 77) 109),Z5700,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨(R Z3182 u64 64),(R Z7264 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R Z612 u80 80),(R Z4386 u23 23),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R Z1813 u103 103),(R Z5089 u22 22),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2514 113),(R Z6231 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3498,(R Z7463 u80 80),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3830,(R Z7811 u64 64),(R u1 Z101 1)⟩,⟨(R Z1040 u88 88),Z4687,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u39 Z1989 39),(R Z5385 u20 20),(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R Z2781 u120 120),Z6680,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z292,(R Z4042 u8 8),Z292,Z292⟩,⟨Z1359,(R (R Z4820 u8 8) u23 23),Z1359,Z1359⟩,⟨(R Z2214 u44 44),(R Z5549 u23 23),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3011,(R Z6936 u80 80),Z3011,Z3011⟩⟩,⟨⟨Z507,Z4182,Z507,Z507⟩,⟨(R u93 Z1533 93),(R Z4960 u22 22),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2360 109),Z5868,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3260,(R Z7302 u80 80),Z3260,Z3260⟩⟩,⟨⟨(R (R u79 (R Z771 u77 77) 79) u80 80),Z4435,(R (R u79 (R Z771 u77 77) 79) u80 80),(R (R u79 (R Z771 u77 77) 79) u80 80)⟩,⟨Z1845,(R Z5114 u23 23),Z1845,Z1845⟩,⟨(R u49 Z2531 49),(R Z6328 u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3595,(R (R Z7488 u64 64) u80 80),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3674,Z7706,(R u1 Z18 1)⟩,⟨(R Z907 u20 20),Z4491,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1867,Z5164,Z1867,Z1867⟩,⟨(R u49 Z2589 49),Z6444,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z173,Z3879,Z173,Z173⟩,⟨(R Z1147 u88 88),(R Z4742 u8 8),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u56 Z2047 56),(R Z5433 u22 22),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u56 (R u24 Z2844 24) 56),Z6759,(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4083,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u32 Z1414 32),(R Z4863 u8 8),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u108 Z2279 108),Z5596,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨(R u124 Z3080 124),(R Z7173 u80 80),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4312 u20 20),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z4996,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2435,Z6040,Z2435,Z2435⟩,⟨Z3351,(R Z7405 u80 80),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z35,Z3719,Z7742,Z35⟩,⟨(R (R Z959 u20 20) u23 23),Z4584,(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨Z1948,(R (R Z5327 u20 20) u23 23),Z1948,Z1948⟩,⟨(R u56 Z2640 56),Z6552,(R u56 Z2640 56),(R u56 Z2640 56)⟩⟩,⟨⟨Z193,(R Z3980 u8 8),Z193,Z193⟩,⟨(R u93 Z1292 93),(R Z4766 u8 8),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2122 109),(R Z5476 u22 22),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2934 113),(R Z6790 u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z460,Z4117,Z460,Z460⟩,⟨(R u29 Z1468 29),(R Z4897 u8 8),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2306 45),Z5645,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u124 (R u108 Z3098 108) 124),Z7242,(R u124 (R u108 Z3098 108) 124),(R u124 (R u108 Z3098 108) 124)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4352 u22 22),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1759,Z5050,Z1759,Z1759⟩,⟨(R u49 Z2500 49),(R Z6173 u80 80),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3434,(R Z7445 u80 80),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3764,Z7783,(R u65 Z67 65)⟩,⟨Z1019,Z4654,Z1019,Z1019⟩,⟨Z1969,(R Z5356 u20 20),Z1969,Z1969⟩,⟨(R u56 Z2736 56),Z6612,(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨Z277,(R Z4012 u8 8),Z277,Z277⟩,⟨Z1343,(R (R Z4803 u8 8) u22 22),Z1343,Z1343⟩,⟨(R u108 Z2177 108),(R Z5516 u23 23),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u124 Z2983 124),(R Z6855 u64 64),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z492,Z4151,Z492,Z492⟩,⟨(R u93 Z1495 93),(R Z4939 u20 20),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2332 45),Z5781,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3207,(R Z7271 u64 64),Z3207,Z3207⟩⟩,⟨⟨Z693,(R Z4403 u23 23),Z693,Z693⟩,⟨Z1818,(R Z5096 u22 22),Z1818,Z1818⟩,⟨(R u113 Z2518 113),Z6280,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3505,(R (R Z7467 u64 64) u80 80),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3847,Z7835,(R u65 Z115 65)⟩,⟨(R u93 Z1070 93),Z4692,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u39 Z1996 39),(R Z5401 u20 20),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2785,(R Z6688 u64 64),Z2785,Z2785⟩⟩,⟨⟨Z296,(R Z4048 u8 8),Z296,Z296⟩,⟨Z1370,(R Z4826 u8 8),Z1370,Z1370⟩,⟨(R u108 Z2220 108),(R Z5554 u23 23),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R Z3021 u60 60),(R Z6941 u80 80),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z511,Z4187,Z511,Z511⟩,⟨(R Z1552 u96 96),(R Z4966 u23 23),(R Z1552 u96 96),(R Z1552 u96 96)⟩,⟨(R u109 Z2364 109),Z5968,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3293,Z7354,Z3293,Z3293⟩⟩,⟨⟨(R u79 (R Z776 u77 77) 79),Z4447,(R u79 (R Z776 u77 77) 79),(R u79 (R Z776 u77 77) 79)⟩,⟨(R u108 Z1849 108),Z5120,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u113 Z2551 113),(R Z6343 u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3616,Z7552,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3682,Z7718,(R u65 Z22 65)⟩,⟨Z923,Z4506,Z923,Z923⟩,⟨(R u109 Z1905 109),Z5178,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2603 113),Z6500,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z179,Z3883,Z179,Z179⟩,⟨Z1194,(R Z4749 u8 8),Z1194,Z1194⟩,⟨(R (R Z2077 u103 103) u120 120),(R Z5438 u22 22),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u56 Z2852 56),Z6768,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4094,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R (R Z1437 u20 20) u60 60),(R Z4870 u8 8),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u124 (R u108 Z2284 108) 124),Z5615,(R u124 (R u108 Z2284 108) 124),(R u124 (R u108 Z2284 108) 124)⟩,⟨(R u124 Z3085 124),(R Z7191 u80 80),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z562,(R Z4319 u22 22),Z562,Z562⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5014,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2459 u64 64),Z6080,(R Z2459 u64 64),(R Z2459 u64 64)⟩,⟨Z3372,(R Z7414 u80 80),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3735,(R Z7758 u64 64),(R u1 Z39 1)⟩,⟨Z969,Z4599,Z969,Z969⟩,⟨Z1954,(R (R Z5335 u20 20) u23 23),Z1954,Z1954⟩,⟨(R u124 Z2669 124),Z6569,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z3991 u8 8) u22 22),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1307,(R (R Z4786 u8 8) u20 20),Z1307,Z1307⟩,⟨Z2144,(R Z5493 u22 22),Z2144,Z2144⟩,⟨Z2953,Z6830,Z2953,Z2953⟩⟩,⟨⟨Z471,(R Z4126 u20 20),Z471,Z471⟩,⟨(R u29 Z1473 29),(R Z4907 u23 23),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2315 109),Z5671,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7249,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u108 Z595 108),(R Z4366 u22 22),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1763,(R Z5076 u20 20),Z1763,Z1763⟩,⟨(R u113 Z2506 113),Z6192,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3456,(R Z7451 u80 80),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3774,Z7789,(R u65 Z71 65)⟩,⟨Z1029,Z4667,Z1029,Z1029⟩,⟨Z1974,(R Z5373 u20 20),Z1974,Z1974⟩,⟨Z2751,Z6624,Z2751,Z2751⟩⟩,⟨⟨Z284,(R Z4022 u8 8),Z284,Z284⟩,⟨Z1350,(R (R Z4808 u8 8) u22 22),Z1350,Z1350⟩,⟨Z2189,(R Z5525 u23 23),Z2189,Z2189⟩,⟨(R u124 Z2987 124),Z6869,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z498,Z4162,Z498,Z498⟩,⟨(R u32 (R u29 Z1501 29) 32),(R Z4947 u20 20),(R u32 (R u29 Z1501 29) 32),(R u32 (R u29 Z1501 29) 32)⟩,⟨(R u45 Z2336 45),Z5801,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R Z3232 u64 64),(R Z7289 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z715,(R Z4415 u23 23),Z715,Z715⟩,⟨Z1824,(R Z5102 u23 23),Z1824,Z1824⟩,⟨(R u49 Z2523 49),(R Z6308 u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3566,(R (R Z7478 u64 64) u80 80),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3854,Z7846,(R u65 Z125 65)⟩,⟨(R u93 Z1083 93),Z4707,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u39 Z2002 39),(R Z5411 u20 20),(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R u39 Z2801 39),(R Z6700 u64 64),(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4058 u20 20),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1383,(R Z4832 u8 8),Z1383,Z1383⟩,⟨Z2231,(R Z5570 u23 23),Z2231,Z2231⟩,⟨(R u124 Z3029 124),Z7022,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R Z533 u15 15),(R Z4262 u20 20),(R Z533 u15 15),(R Z533 u15 15)⟩,⟨(R u29 Z1566 29),(R Z4972 u23 23),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2383 45),Z5992,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3318,Z7362,Z3318,Z3318⟩⟩,⟨⟨(R u32 Z796 32),Z4452,(R u32 Z796 32),(R u32 Z796 32)⟩,⟨(R u108 Z1853 108),Z5129,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u113 Z2555 113),Z6388,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3632,Z7625,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3697,(R Z7729 u64 64),(R u65 Z26 65)⟩,⟨Z928,Z4511,Z928,Z928⟩,⟨Z1931,Z5186,Z1931,Z1931⟩,⟨(R u113 Z2613 113),Z6520,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z185,Z3902,Z185,Z185⟩,⟨(R Z1198 u88 88),(R (R Z4754 u8 8) u23 23),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R (R Z2081 u103 103) u120 120),(R Z5447 u22 22),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R (R u56 Z2861 56) u64 64),Z6774,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R u1 Z415 1),Z4099,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1447,(R Z4883 u8 8),Z1447,Z1447⟩,⟨(R u124 (R u108 Z2288 108) 124),Z5620,(R u124 (R u108 Z2288 108) 124),(R u124 (R u108 Z2288 108) 124)⟩,⟨(R u124 (R u108 Z3090 108) 124),(R Z7196 u80 80),(R u124 (R u108 Z3090 108) 124),(R u124 (R u108 Z3090 108) 124)⟩⟩,⟨⟨Z568,(R Z4330 u22 22),Z568,Z568⟩,⟨Z1729,Z5027,Z1729,Z1729⟩,⟨(R u108 Z2467 108),Z6096,(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3378,(R (R Z7422 u64 64) u80 80),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3741,Z7766,(R u1 Z43 1)⟩,⟨Z979,Z4604,Z979,Z979⟩,⟨Z1961,(R Z5342 u20 20),Z1961,Z1961⟩,⟨(R u49 Z2687 49),Z6584,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z247,(R Z3998 u8 8),Z247,Z247⟩,⟨Z1323,(R (R Z4792 u8 8) u20 20),Z1323,Z1323⟩,⟨(R Z2157 u44 44),(R Z5501 u22 22),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R Z2968 u60 60),Z6840,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z480,(R Z4134 u23 23),Z480,Z480⟩,⟨(R u93 Z1484 93),Z4912,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2320 109),Z5679,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7257,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z605,(R Z4371 u23 23),Z605,Z605⟩,⟨(R u39 Z1783 39),(R Z5083 u20 20),(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u113 Z2510 113),Z6216,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3491,(R Z7458 u80 80),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3799,Z7804,(R u1 Z91 1)⟩,⟨(R Z1036 u88 88),Z4672,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u39 Z1982 39),(R Z5380 u20 20),(R u39 Z1982 39),(R u39 Z1982 39)⟩,⟨Z2777,Z6664,Z2777,Z2777⟩⟩,⟨⟨Z288,(R Z4028 u8 8),Z288,Z288⟩,⟨Z1355,(R (R Z4814 u8 8) u23 23),Z1355,Z1355⟩,⟨Z2209,(R Z5531 u23 23),Z2209,Z2209⟩,⟨Z2991,(R Z6880 u64 64),Z2991,Z2991⟩⟩,⟨⟨Z503,Z4168,Z503,Z503⟩,⟨(R u29 Z1507 29),(R Z4953 u22 22),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2356 109),Z5816,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3242,(R Z7297 u80 80),Z3242,Z3242⟩⟩,⟨⟨(R (R Z721 u77 77) u80 80),Z4422,(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨Z1831,(R Z5108 u23 23),Z1831,Z1831⟩,⟨(R u49 Z2527 49),(R Z6316 u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3581,(R Z7484 u80 80),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3866,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1138,Z4732,Z1138,Z1138⟩,⟨(R u39 Z2032 39),(R (R Z5421 u22 22) u23 23),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R (R Z2834 u103 103) u120 120),Z6748,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4065 u23 23),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1402,(R Z4839 u8 8),Z1402,Z1402⟩,⟨(R u108 Z2269 108),(R Z5576 u23 23),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u124 Z3033 124),(R Z7072 u80 80),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z541,(R Z4277 u20 20),Z541,Z541⟩,⟨(R u93 (R u79 Z1593 79) 93),(R Z4978 u23 23),(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u45 Z2394 45),Z6008,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3326,(R Z7376 u64 64),Z3326,Z3326⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4466,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1857,Z5136,Z1857,Z1857⟩,⟨Z2574,Z6408,Z2574,Z2574⟩,⟨Z3639,Z7691,Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3651,Z7702,(R u1 Z7 1)⟩,⟨(R (R Z904 u20 20) u22 22),Z4486,(R (R Z904 u20 20) u22 22),(R (R Z904 u20 20) u22 22)⟩,⟨(R u108 Z1862 108),Z5159,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u49 Z2586 49),Z6432,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R Z165 u20 20),Z3876,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R Z1144 u88 88),(R Z4738 u8 8),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2041,(R (R Z5429 u22 22) u23 23),Z2041,Z2041⟩,⟨(R Z2839 u103 103),Z6755,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z383,Z4071,Z383,Z383⟩,⟨Z1411,(R Z4847 u8 8),Z1411,Z1411⟩,⟨(R u108 Z2275 108),Z5589,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3044,(R Z7151 u64 64),Z3044,Z3044⟩⟩,⟨⟨Z546,(R Z4296 u20 20),Z546,Z546⟩,⟨Z1659,Z4989,Z1659,Z1659⟩,⟨(R u109 Z2420 109),(R Z6028 u64 64),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3337,(R Z7401 u80 80),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3712,Z7738,(R u65 Z31 65)⟩,⟨Z934,Z4570,Z934,Z934⟩,⟨Z1943,(R (R Z5320 u20 20) u22 22),Z1943,Z1943⟩,⟨Z2626,Z6537,Z2626,Z2626⟩⟩,⟨⟨Z190,(R Z3976 u8 8),Z190,Z190⟩,⟨(R u93 Z1281 93),(R Z4761 u8 8),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2115 109),(R Z5468 u22 22),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u113 Z2927 113),(R Z6785 u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4114,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u124 Z1455 124),(R Z4892 u8 8),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u45 Z2301 45),Z5637,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u124 (R u108 Z3095 108) 124),Z7238,(R u124 (R u108 Z3095 108) 124),(R u124 (R u108 Z3095 108) 124)⟩⟩,⟨⟨Z577,(R Z4346 u22 22),Z577,Z577⟩,⟨Z1751,Z5045,Z1751,Z1751⟩,⟨(R u49 Z2492 49),Z6152,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3417,(R Z7442 u80 80),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3761,Z7774,(R u65 Z64 65)⟩,⟨Z988,Z4650,Z988,Z988⟩,⟨Z1966,(R Z5351 u20 20),Z1966,Z1966⟩,⟨(R u113 Z2720 113),(R Z6600 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z273 u8 8) u22 22),(R Z4004 u8 8),(R (R Z273 u8 8) u22 22),(R (R Z273 u8 8) u22 22)⟩,⟨Z1335,(R (R (R Z4799 u8 8) u22 22) u23 23),Z1335,Z1335⟩,⟨(R u108 Z2166 108),(R Z5512 u23 23),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u124 Z2975 124),Z6851,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z488,Z4142,Z488,Z488⟩,⟨(R u93 Z1490 93),Z4920,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2329,Z5701,Z2329,Z2329⟩,⟨Z3195,Z7266,Z3195,Z3195⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4395 u23 23),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1814 u103 103),(R Z5090 u22 22),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2515 113),(R Z6232 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3500,(R Z7464 u80 80),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3842,Z7813,(R u1 Z102 1)⟩,⟨(R Z1041 u88 88),Z4688,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u39 Z1990 39),(R Z5388 u20 20),(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R Z2782 u120 120),Z6681,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z293,(R Z4043 u8 8),Z293,Z293⟩,⟨Z1360,(R (R Z4821 u8 8) u23 23),Z1360,Z1360⟩,⟨Z2215,(R Z5550 u23 23),Z2215,Z2215⟩,⟨Z3012,(R Z6937 u80 80),Z3012,Z3012⟩⟩,⟨⟨Z508,Z4183,Z508,Z508⟩,⟨(R u93 Z1534 93),(R Z4961 u22 22),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2361 109),Z5886,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3261,(R Z7304 u80 80),Z3261,Z3261⟩⟩,⟨⟨(R (R u79 (R Z772 u77 77) 79) u80 80),Z4442,(R (R u79 (R Z772 u77 77) 79) u80 80),(R (R u79 (R Z772 u77 77) 79) u80 80)⟩,⟨(R u108 Z1846 108),Z5115,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u49 Z2532 49),(R Z6332 u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3613,Z7514,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3675,Z7707,(R u65 Z19 65)⟩,⟨Z920,Z4494,Z920,Z920⟩,⟨Z1871,Z5172,Z1871,Z1871⟩,⟨(R u49 Z2590 49),(R Z6448 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z174,Z3880,Z174,Z174⟩,⟨Z1186,(R Z4744 u8 8),Z1186,Z1186⟩,⟨Z2069,(R Z5434 u22 22),Z2069,Z2069⟩,⟨(R u56 Z2846 56),Z6761,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R Z401 u80 80),Z4084,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1416,(R Z4866 u8 8),Z1416,Z1416⟩,⟨(R u124 (R u108 Z2280 108) 124),Z5597,(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,⟨(R u124 (R u108 Z3081 108) 124),Z7177,(R u124 (R u108 Z3081 108) 124),(R u124 (R u108 Z3081 108) 124)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4314 u22 22) u23 23),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z4997,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2456 u44 44) u64 64),Z6052,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3352,(R Z7409 u80 80),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3721,Z7743,(R u1 Z36 1)⟩,⟨(R Z960 u20 20),Z4588,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1949,(R (R Z5328 u20 20) u23 23),Z1949,Z1949⟩,⟨(R (R Z2652 u20 20) u60 60),Z6556,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z3986 u8 8) u20 20),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1293 93),(R Z4767 u8 8),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2128 109),(R Z5479 u22 22),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2942,(R Z6791 u80 80),Z2942,Z2942⟩⟩,⟨⟨Z465,Z4118,Z465,Z465⟩,⟨(R u29 Z1469 29),(R Z4903 u8 8),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2312 45),Z5652,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u124 Z3100 124),Z7244,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4362 u22 22),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1760,Z5056,Z1760,Z1760⟩,⟨(R u49 Z2502 49),(R Z6176 u80 80),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3451,(R Z7447 u80 80),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3765,Z7784,(R u65 Z68 65)⟩,⟨Z1023,Z4655,Z1023,Z1023⟩,⟨Z1971,(R Z5357 u20 20),Z1971,Z1971⟩,⟨Z2742,Z6613,Z2742,Z2742⟩⟩,⟨⟨Z281,(R Z4013 u8 8),Z281,Z281⟩,⟨Z1344,(R (R Z4804 u8 8) u22 22),Z1344,Z1344⟩,⟨(R u108 Z2178 108),(R Z5519 u23 23),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u124 Z2984 124),Z6857,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z495,Z4152,Z495,Z495⟩,⟨(R u93 Z1497 93),(R Z4940 u20 20),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2333 45),Z5782,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3208,Z7278,Z3208,Z3208⟩⟩,⟨⟨Z694,(R Z4404 u23 23),Z694,Z694⟩,⟨Z1819,(R Z5097 u22 22),Z1819,Z1819⟩,⟨(R u113 Z2519 113),(R Z6292 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3506,(R Z7474 u80 80),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3848,(R Z7839 u64 64),(R u65 Z116 65)⟩,⟨(R u93 Z1076 93),Z4702,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u39 Z1998 39),(R Z5403 u20 20),(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R Z2786 u120 120),Z6692,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z298,Z4050,Z298,Z298⟩,⟨Z1380,(R Z4828 u8 8),Z1380,Z1380⟩,⟨(R u108 Z2223 108),(R Z5557 u23 23),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R Z3023 u60 60),(R Z6944 u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z512,Z4188,Z512,Z512⟩,⟨Z1553,(R Z4967 u23 23),Z1553,Z1553⟩,⟨(R u109 Z2365 109),Z5980,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R u124 Z3296 124),Z7356,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R u32 Z789 32),Z4448,(R u32 Z789 32),(R u32 Z789 32)⟩,⟨Z1850,Z5125,Z1850,Z1850⟩,⟨(R u113 Z2552 113),(R Z6344 u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3618,Z7559,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3683,Z7719,(R u65 Z23 65)⟩,⟨Z924,Z4507,Z924,Z924⟩,⟨(R u109 Z1906 109),Z5181,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2604 113),Z6504,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z180,Z3884,Z180,Z180⟩,⟨(R Z1195 u88 88),(R Z4750 u8 8),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z2078 u103 103),(R Z5441 u22 22),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u56 (R u24 Z2853 24) 56),Z6769,(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4095,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1441,(R Z4871 u8 8),Z1441,Z1441⟩,⟨(R u124 (R u108 Z2285 108) 124),Z5616,(R u124 (R u108 Z2285 108) 124),(R u124 (R u108 Z2285 108) 124)⟩,⟨(R u124 (R u108 Z3086 108) 124),(R Z7192 u80 80),(R u124 (R u108 Z3086 108) 124),(R u124 (R u108 Z3086 108) 124)⟩⟩,⟨⟨Z565,(R Z4320 u22 22),Z565,Z565⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5016,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2460 u44 44) u64 64),Z6084,(R (R Z2460 u44 44) u64 64),(R (R Z2460 u44 44) u64 64)⟩,⟨Z3373,(R Z7415 u80 80),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3737,Z7761,(R u1 Z40 1)⟩,⟨Z970,Z4600,Z970,Z970⟩,⟨Z1956,(R (R Z5338 u20 20) u23 23),Z1956,Z1956⟩,⟨(R u124 Z2674 124),Z6572,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z3992 u8 8) u22 22),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1310,(R (R Z4787 u8 8) u20 20),Z1310,Z1310⟩,⟨Z2145,(R Z5494 u22 22),Z2145,Z2145⟩,⟨Z2963,Z6831,Z2963,Z2963⟩⟩,⟨⟨Z472,(R Z4128 u20 20),Z472,Z472⟩,⟨(R u29 Z1475 29),Z4908,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2316 109),Z5673,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7251,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z599,(R Z4367 u22 22),Z599,Z599⟩,⟨Z1765,(R Z5078 u20 20),Z1765,Z1765⟩,⟨(R u113 Z2507 113),Z6200,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3458,(R (R Z7452 u64 64) u80 80),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z88,Z3793,(R Z7790 u64 64),Z88⟩,⟨Z1030,Z4668,Z1030,Z1030⟩,⟨Z1975,(R Z5375 u20 20),Z1975,Z1975⟩,⟨Z2768,(R Z6628 u64 64),Z2768,Z2768⟩⟩,⟨⟨Z285,(R Z4023 u8 8),Z285,Z285⟩,⟨Z1351,(R (R Z4811 u8 8) u22 22),Z1351,Z1351⟩,⟨Z2203,(R Z5526 u23 23),Z2203,Z2203⟩,⟨(R u124 Z2988 124),(R Z6873 u64 64),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z499,Z4164,Z499,Z499⟩,⟨(R u32 (R u29 Z1503 29) 32),(R Z4950 u20 20),(R u32 (R u29 Z1503 29) 32),(R u32 (R u29 Z1503 29) 32)⟩,⟨(R u45 Z2337 45),Z5805,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3234 u64 64),(R Z7291 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R (R Z718 u77 77) u80 80),(R Z4416 u23 23),(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨Z1825,(R Z5103 u23 23),Z1825,Z1825⟩,⟨(R u49 Z2524 49),(R Z6309 u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3572,(R Z7480 u80 80),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3855,(R Z7848 u64 64),(R u65 Z126 65)⟩,⟨Z1091,Z4708,Z1091,Z1091⟩,⟨(R u39 Z2003 39),(R Z5417 u20 20),(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R u39 Z2804 39),Z6704,(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨Z329,(R Z4062 u22 22),Z329,Z329⟩,⟨Z1391,(R Z4833 u8 8),Z1391,Z1391⟩,⟨Z2233,(R Z5571 u23 23),Z2233,Z2233⟩,⟨(R u124 Z3030 124),(R Z7026 u64 64),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z536,(R Z4266 u20 20),Z536,Z536⟩,⟨(R u93 Z1590 93),(R Z4973 u23 23),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z5993,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3319,(R Z7369 u64 64),Z3319,Z3319⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4462,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1854,Z5131,Z1854,Z1854⟩,⟨(R u113 Z2556 113),Z6392,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3633,(R Z7629 u64 64),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3704,Z7733,(R u65 Z27 65)⟩,⟨Z929,Z4556,Z929,Z929⟩,⟨Z1934,Z5192,Z1934,Z1934⟩,⟨(R u113 Z2614 113),Z6524,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z186,Z3938,Z186,Z186⟩,⟨(R Z1199 u88 88),(R Z4755 u8 8),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z2082 u120 120),(R Z5448 u22 22),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u49 Z2895 49),(R Z6778 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u65 Z434 65),Z4100,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u124 Z1448 124),(R Z4884 u8 8),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u108 Z2290 108),Z5623,(R u108 Z2290 108),(R u108 Z2290 108)⟩,⟨(R u124 Z3091 124),(R Z7197 u80 80),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z570,(R Z4335 u22 22),Z570,Z570⟩,⟨Z1730,Z5028,Z1730,Z1730⟩,⟨(R u108 Z2472 108),(R Z6100 u64 64),(R u108 Z2472 108),(R u108 Z2472 108)⟩,⟨Z3382,(R Z7434 u80 80),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3756,Z7770,(R u1 Z44 1)⟩,⟨Z980,Z4614,Z980,Z980⟩,⟨Z1962,(R Z5343 u20 20),Z1962,Z1962⟩,⟨(R u113 Z2708 113),Z6588,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z256,(R Z3999 u8 8),Z256,Z256⟩,⟨Z1327,(R (R Z4793 u8 8) u20 20),Z1327,Z1327⟩,⟨(R Z2158 u44 44),(R Z5502 u22 22),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R Z2969 u60 60),Z6843,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨Z482,(R Z4135 u23 23),Z482,Z482⟩,⟨(R u93 Z1485 93),Z4914,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2322 109),Z5691,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3158,Z7259,Z3158,Z3158⟩⟩,⟨⟨(R u108 Z606 108),(R Z4374 u23 23),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1789,(R Z5086 u20 20),Z1789,Z1789⟩,⟨(R u113 Z2511 113),Z6220,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3493,(R Z7459 u80 80),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3823,(R Z7807 u64 64),(R u1 Z92 1)⟩,⟨(R Z1037 u88 88),Z4675,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u39 Z1983 39),(R Z5381 u20 20),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z2778,Z6668,Z2778,Z2778⟩⟩,⟨⟨Z289,(R Z4030 u8 8),Z289,Z289⟩,⟨Z1356,(R (R Z4816 u8 8) u23 23),Z1356,Z1356⟩,⟨(R Z2210 u44 44),(R Z5542 u23 23),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z2992,Z6908,Z2992,Z2992⟩⟩,⟨⟨Z504,Z4170,Z504,Z504⟩,⟨(R u29 Z1510 29),(R Z4954 u22 22),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2357 109),Z5842,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3245,(R Z7298 u80 80),Z3245,Z3245⟩⟩,⟨⟨(R Z722 u77 77),Z4423,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨Z1834,(R Z5109 u23 23),Z1834,Z1834⟩,⟨(R u49 Z2528 49),(R Z6319 u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3582,(R (R Z7485 u64 64) u80 80),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3868,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1139,(R Z4733 u8 8),Z1139,Z1139⟩,⟨(R u56 (R u39 Z2033 39) 56),(R (R Z5422 u22 22) u23 23),(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨(R Z2835 u120 120),(R Z6749 u80 80),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4066 u23 23),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1407,(R Z4840 u8 8),Z1407,Z1407⟩,⟨(R u108 Z2270 108),(R Z5579 u23 23),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u124 Z3034 124),(R Z7073 u80 80),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z542,(R Z4280 u20 20),Z542,Z542⟩,⟨(R u93 Z1594 93),Z4979,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6012,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3328,Z7383,Z3328,Z3328⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4467,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u108 Z1858 108),Z5137,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2575,Z6412,Z2575,Z2575⟩,⟨Z3641,Z7694,Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3656,Z7703,(R u1 Z11 1)⟩,⟨(R (R Z905 u20 20) u22 22),Z4487,(R (R Z905 u20 20) u22 22),(R (R Z905 u20 20) u22 22)⟩,⟨Z1863,Z5160,Z1863,Z1863⟩,⟨(R u49 Z2587 49),Z6436,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R (R Z166 u8 8) u20 20),Z3877,(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨(R Z1145 u88 88),(R Z4739 u8 8),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u56 Z2042 56),(R (R Z5430 u22 22) u23 23),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u56 Z2841 56),Z6756,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z386,Z4072,Z386,Z386⟩,⟨Z1412,(R Z4848 u8 8),Z1412,Z1412⟩,⟨(R u124 (R u108 Z2276 108) 124),Z5591,(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩,⟨Z3051,(R Z7162 u64 64),Z3051,Z3051⟩⟩,⟨⟨Z548,(R Z4306 u20 20),Z548,Z548⟩,⟨(R u49 (R u1 Z1669 1) 49),Z4990,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 (R u79 Z2421 79) 109),Z6032,(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩,⟨Z3339,(R Z7402 u80 80),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3716,Z7739,(R u65 Z32 65)⟩,⟨Z936,Z4572,Z936,Z936⟩,⟨Z1945,(R (R Z5322 u20 20) u22 22),Z1945,Z1945⟩,⟨Z2628,Z6540,Z2628,Z2628⟩⟩,⟨⟨Z191,(R Z3978 u8 8),Z191,Z191⟩,⟨(R u93 Z1286 93),(R Z4762 u8 8),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2116 109),(R Z5474 u22 22),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u113 Z2928 113),(R Z6787 u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z455 u77 77),Z4115,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u124 Z1459 124),(R Z4893 u8 8),(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u45 Z2302 45),Z5641,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u124 Z3096 124),Z7239,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z579,(R Z4350 u22 22),Z579,Z579⟩,⟨Z1755,Z5046,Z1755,Z1755⟩,⟨(R u49 Z2493 49),Z6156,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3422,(R (R Z7443 u64 64) u80 80),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3762,(R Z7775 u64 64),(R u65 Z65 65)⟩,⟨Z1017,Z4651,Z1017,Z1017⟩,⟨Z1967,(R Z5353 u20 20),Z1967,Z1967⟩,⟨Z2731,Z6608,Z2731,Z2731⟩⟩,⟨⟨Z275,(R Z4010 u8 8),Z275,Z275⟩,⟨Z1341,(R (R Z4800 u8 8) u22 22),Z1341,Z1341⟩,⟨(R u108 Z2175 108),(R Z5514 u23 23),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u124 Z2976 124),Z6853,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z489,Z4143,Z489,Z489⟩,⟨(R u93 Z1492 93),(R (R Z4937 u20 20) u22 22),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2330 45),Z5707,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3205,Z7267,Z3205,Z3205⟩⟩,⟨⟨Z671,(R Z4396 u23 23),Z671,Z671⟩,⟨Z1815,(R Z5093 u22 22),Z1815,Z1815⟩,⟨(R u113 Z2516 113),Z6264,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3501,(R Z7465 u80 80),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3843,(R Z7814 u64 64),(R u1 Z103 1)⟩,⟨Z1042,Z4690,Z1042,Z1042⟩,⟨(R u39 Z1994 39),(R Z5389 u20 20),(R u39 Z1994 39),(R u39 Z1994 39)⟩,⟨(R Z2783 u120 120),Z6683,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z294,(R Z4044 u8 8),Z294,Z294⟩,⟨Z1368,(R (R Z4824 u8 8) u23 23),Z1368,Z1368⟩,⟨(R u108 Z2217 108),(R Z5552 u23 23),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3018,(R Z6938 u80 80),Z3018,Z3018⟩⟩,⟨⟨Z509,Z4184,Z509,Z509⟩,⟨(R u93 Z1535 93),(R Z4964 u22 22),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2362 109),Z5942,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3263,(R Z7305 u80 80),Z3263,Z3263⟩⟩,⟨⟨(R (R u79 (R Z773 u77 77) 79) u80 80),Z4444,(R (R u79 (R Z773 u77 77) 79) u80 80),(R (R u79 (R Z773 u77 77) 79) u80 80)⟩,⟨Z1847,Z5117,Z1847,Z1847⟩,⟨(R u113 Z2549 113),(R Z6336 u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3614,Z7533,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3677,Z7708,(R u65 Z20 65)⟩,⟨Z921,Z4495,Z921,Z921⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5176,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u49 Z2591 49),Z6496,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z177,Z3881,Z177,Z177⟩,⟨Z1190,(R Z4745 u8 8),Z1190,Z1190⟩,⟨Z2071,(R Z5436 u22 22),Z2071,Z2071⟩,⟨(R u56 (R u24 Z2847 24) 56),(R Z6763 u64 64),(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩⟩,⟨⟨(R Z402 u88 88),Z4087,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u32 Z1419 32),(R Z4867 u8 8),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u108 Z2281 108),Z5610,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨(R u124 Z3083 124),Z7183,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4315 u22 22) u23 23),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5000,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2457 u44 44),Z6060,(R Z2457 u44 44),(R Z2457 u44 44)⟩,⟨Z3357,(R (R Z7410 u64 64) u80 80),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3722,(R Z7747 u64 64),(R u1 Z37 1)⟩,⟨Z967,Z4595,Z967,Z967⟩,⟨Z1951,(R (R Z5330 u20 20) u23 23),Z1951,Z1951⟩,⟨(R u124 Z2662 124),Z6560,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z3988 u8 8) u20 20),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u93 Z1299 93),(R (R (R Z4784 u8 8) u20 20) u22 22),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2133,(R Z5480 u22 22),Z2133,Z2133⟩,⟨Z2946,(R (R Z6792 u64 64) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z466,Z4119,Z466,Z466⟩,⟨(R u29 Z1471 29),(R Z4905 u20 20),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2313 109),Z5666,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3105,Z7245,Z3105,Z3105⟩⟩,⟨⟨Z593,(R Z4363 u22 22),Z593,Z593⟩,⟨Z1761,(R (R Z5073 u20 20) u22 22),Z1761,Z1761⟩,⟨(R u49 Z2504 49),Z6180,(R u49 Z2504 49),(R u49 Z2504 49)⟩,⟨Z3452,(R Z7448 u80 80),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3771,Z7785,(R u65 Z69 65)⟩,⟨Z1024,Z4656,Z1024,Z1024⟩,⟨Z1972,(R Z5361 u20 20),Z1972,Z1972⟩,⟨(R u56 Z2745 56),Z6616,(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨Z282,(R Z4015 u8 8),Z282,Z282⟩,⟨Z1347,(R (R Z4806 u8 8) u22 22),Z1347,Z1347⟩,⟨Z2182,(R Z5520 u23 23),Z2182,Z2182⟩,⟨(R u124 Z2985 124),Z6858,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z496,Z4155,Z496,Z496⟩,⟨(R u93 (R Z1499 u77 77) 93),(R Z4942 u20 20),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u45 Z2334 45),Z5796,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3209,Z7280,Z3209,Z3209⟩⟩,⟨⟨Z695,(R Z4413 u23 23),Z695,Z695⟩,⟨Z1821,(R Z5100 u22 22),Z1821,Z1821⟩,⟨(R u113 Z2521 113),(R Z6296 u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3524,(R Z7475 u80 80),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3849,Z7844,(R u65 Z117 65)⟩,⟨(R u93 Z1077 93),Z4703,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u39 Z1999 39),(R Z5407 u20 20),(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨Z2787,Z6696,Z2787,Z2787⟩⟩,⟨⟨Z300,Z4051,Z300,Z300⟩,⟨Z1381,(R Z4829 u8 8),Z1381,Z1381⟩,⟨(R u108 Z2224 108),(R Z5558 u23 23),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u124 Z3026 124),(R Z7000 u64 64),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z522,(R (R Z4254 u20 20) u22 22),Z522,Z522⟩,⟨(R u32 (R u29 Z1554 29) 32),(R Z4969 u23 23),(R u32 (R u29 Z1554 29) 32),(R u32 (R u29 Z1554 29) 32)⟩,⟨Z2381,Z5988,Z2381,Z2381⟩,⟨(R u124 Z3302 124),Z7357,(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨Z790,Z4450,Z790,Z790⟩,⟨Z1851,Z5126,Z1851,Z1851⟩,⟨(R u113 Z2553 113),(R (R Z6348 u64 64) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3619,Z7607,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3684,Z7723,(R u65 Z24 65)⟩,⟨Z926,Z4508,Z926,Z926⟩,⟨(R Z1920 u103 103),Z5182,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2605 113),Z6512,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z181,Z3885,Z181,Z181⟩,⟨(R Z1196 u88 88),(R (R Z4752 u8 8) u20 20),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R (R Z2079 u103 103) u120 120),(R Z5442 u22 22),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R u56 (R u24 Z2856 24) 56),Z6771,(R u56 (R u24 Z2856 24) 56),(R u56 (R u24 Z2856 24) 56)⟩⟩,⟨⟨Z406,Z4096,Z406,Z406⟩,⟨Z1442,(R Z4874 u8 8),Z1442,Z1442⟩,⟨(R u108 Z2286 108),Z5618,(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨(R u124 (R u108 Z3088 108) 124),(R Z7193 u80 80),(R u124 (R u108 Z3088 108) 124),(R u124 (R u108 Z3088 108) 124)⟩⟩,⟨⟨Z566,(R Z4322 u22 22),Z566,Z566⟩,⟨Z1712,Z5022,Z1712,Z1712⟩,⟨(R (R Z2461 u44 44) u64 64),Z6088,(R (R Z2461 u44 44) u64 64),(R (R Z2461 u44 44) u64 64)⟩,⟨Z3375,(R Z7417 u80 80),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3738,(R Z7762 u64 64),(R u1 Z41 1)⟩,⟨Z971,Z4602,Z971,Z971⟩,⟨Z1957,(R (R Z5339 u20 20) u23 23),Z1957,Z1957⟩,⟨(R Z2677 u120 120),Z6577,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z3994 u8 8) u23 23),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1321,(R (R Z4789 u8 8) u20 20),Z1321,Z1321⟩,⟨Z2146,(R Z5497 u22 22),Z2146,Z2146⟩,⟨Z2964,Z6833,Z2964,Z2964⟩⟩,⟨⟨Z475,(R Z4130 u22 22),Z475,Z475⟩,⟨(R u29 Z1476 29),Z4909,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2318 109),Z5674,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7254,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u108 Z600 108),(R Z4368 u22 22),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u39 Z1770 39),(R Z5079 u20 20),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2508 113),Z6204,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3488,(R Z7453 u80 80),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3794,(R Z7793 u64 64),(R u1 Z89 1)⟩,⟨Z1031,Z4670,Z1031,Z1031⟩,⟨Z1976,(R Z5376 u20 20),Z1976,Z1976⟩,⟨Z2769,Z6656,Z2769,Z2769⟩⟩,⟨⟨Z286,(R Z4024 u8 8),Z286,Z286⟩,⟨Z1353,(R (R Z4812 u8 8) u22 22),Z1353,Z1353⟩,⟨Z2204,(R Z5527 u23 23),Z2204,Z2204⟩,⟨Z2989,Z6876,Z2989,Z2989⟩⟩,⟨⟨Z501,Z4166,Z501,Z501⟩,⟨(R u32 (R u29 Z1504 29) 32),(R Z4951 u20 20),(R u32 (R u29 Z1504 29) 32),(R u32 (R u29 Z1504 29) 32)⟩,⟨(R u45 Z2338 45),Z5806,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R Z3235 u64 64),(R Z7293 u80 80),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R (R Z719 u77 77) u80 80),(R Z4419 u23 23),(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨Z1828,(R Z5105 u23 23),Z1828,Z1828⟩,⟨(R u49 Z2525 49),(R Z6312 u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3575,(R Z7481 u80 80),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3857,(R Z7851 u64 64),(R u65 Z127 65)⟩,⟨Z1127,Z4730,Z1127,Z1127⟩,⟨Z2030,(R (R Z5418 u22 22) u23 23),Z2030,Z2030⟩,⟨Z2828,(R Z6708 u64 64),Z2828,Z2828⟩⟩,⟨⟨(R u79 Z331 79),(R Z4063 u22 22),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1394,(R Z4836 u8 8),Z1394,Z1394⟩,⟨Z2235,(R Z5572 u23 23),Z2235,Z2235⟩,⟨(R u124 Z3031 124),Z7029,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R Z537 u15 15),(R Z4274 u20 20),(R Z537 u15 15),(R Z537 u15 15)⟩,⟨(R u93 (R u79 Z1591 79) 93),(R Z4974 u23 23),(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u45 Z2385 45),Z5996,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3320,Z7371,Z3320,Z3320⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4463,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u108 Z1855 108),Z5132,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u113 Z2557 113),Z6396,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3635,Z7688,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3707,Z7735,(R u65 Z28 65)⟩,⟨Z930,Z4563,Z930,Z930⟩,⟨Z1936,(R (R Z5314 u20 20) u22 22),Z1936,Z1936⟩,⟨(R u113 Z2615 113),(R Z6532 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z187,Z3954,Z187,Z187⟩,⟨Z1200,(R Z4756 u8 8),Z1200,Z1200⟩,⟨(R u45 Z2084 45),(R Z5449 u22 22),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u49 Z2901 49),(R Z6782 u80 80),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u65 Z440 65),Z4102,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u124 Z1449 124),(R Z4887 u8 8),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u45 Z2297 45),Z5624,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u124 (R u108 Z3092 108) 124),(R Z7199 u80 80),(R u124 (R u108 Z3092 108) 124),(R u124 (R u108 Z3092 108) 124)⟩⟩,⟨⟨Z571,(R Z4342 u22 22),Z571,Z571⟩,⟨Z1735,Z5040,Z1735,Z1735⟩,⟨(R u108 Z2473 108),(R Z6112 u80 80),(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3384,(R Z7435 u80 80),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3758,Z7771,(R u1 Z45 1)⟩,⟨Z983,Z4615,Z983,Z983⟩,⟨Z1963,(R Z5345 u20 20),Z1963,Z1963⟩,⟨(R u113 Z2713 113),Z6592,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z268 u8 8) u22 22),(R Z4000 u8 8),(R (R Z268 u8 8) u22 22),(R (R Z268 u8 8) u22 22)⟩,⟨Z1328,(R (R Z4794 u8 8) u20 20),Z1328,Z1328⟩,⟨(R Z2159 u44 44),(R Z5508 u22 22),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z2970 u60 60),(R Z6847 u64 64),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z483,(R Z4136 u23 23),Z483,Z483⟩,⟨(R u93 Z1486 93),Z4915,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2323 109),Z5692,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3179 u64 64),Z7262,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u108 Z607 108),(R Z4376 u23 23),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1811,(R Z5087 u20 20),Z1811,Z1811⟩,⟨(R u113 Z2512 113),Z6224,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3495,(R (R Z7460 u64 64) u80 80),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3827,Z7808,(R u1 Z99 1)⟩,⟨(R Z1038 u88 88),Z4676,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u39 Z1984 39),(R Z5383 u20 20),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨Z2779,(R Z6672 u64 64),Z2779,Z2779⟩⟩,⟨⟨Z290,(R Z4031 u8 8),Z290,Z290⟩,⟨Z1357,(R (R Z4817 u8 8) u23 23),Z1357,Z1357⟩,⟨(R Z2211 u44 44),(R Z5544 u23 23),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z2997,(R Z6916 u64 64),Z2997,Z2997⟩⟩,⟨⟨Z505,Z4171,Z505,Z505⟩,⟨(R u93 Z1531 93),(R Z4957 u22 22),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2358 109),Z5852,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3258,(R Z7299 u80 80),Z3258,Z3258⟩⟩,⟨⟨(R u79 Z767 79),Z4424,(R u79 Z767 79),(R u79 Z767 79)⟩,⟨Z1837,(R Z5110 u23 23),Z1837,Z1837⟩,⟨(R u49 Z2529 49),(R Z6320 u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3587,(R Z7486 u80 80),Z3587,Z3587⟩⟩⟩,⟨⟨⟨Z141,Z3873,Z141,Z141⟩,⟨Z1140,(R (R Z4735 u8 8) u20 20),Z1140,Z1140⟩,⟨(R u39 Z2035 39),(R (R Z5424 u22 22) u23 23),(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R (R Z2836 u103 103) u120 120),Z6750,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4068 u23 23),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1408,(R Z4842 u8 8),Z1408,Z1408⟩,⟨(R u124 (R u108 Z2271 108) 124),(R Z5580 u23 23),(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,⟨(R u124 Z3035 124),(R Z7076 u80 80),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4288 u20 20),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u93 (R u79 Z1595 79) 93),Z4982,(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u109 Z2409 109),Z6016,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3331,Z7390,Z3331,Z3331⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4468,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u108 Z1859 108),Z5152,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u49 Z2577 49),Z6416,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3642,(R Z7696 u64 64),Z3642,Z3642⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34363 ok34363)
