import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s11119 : Store4 := (node (node (node (node (node (lf 141841429446666) (lf 16040911023) (lf 139646432772126) (lf 141841429446666)) (node (lf 11745468587) (lf 3408159) (lf 94564442865708) (lf 11745468587)) (node (lf 1925323) (lf 139651063988240) (lf 1135017065582428232) (lf 1925323)) (node (lf 8523620447) (lf 6442696720) (lf 8523620447) (lf 8523620447))) (node (node (lf 11208351879) (lf 68727597867061) (lf 8053489694) (lf 11208351879)) (node (lf 11142328850567594852366) (lf 3522875) (lf 95665565106222) (lf 11142328850567594852366)) (node (lf 1071978770662473870) (lf 107213927415852) (lf 1135039055815180400) (lf 1071978770662473870)) (node (lf 8929278100447367282850) (lf 1135001672419213328) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 17043571204107) (lf 208915598835772) (lf 117655797940254) (lf 17043571204107)) (node (lf 499765) (lf 3482023) (lf 1135002771931267118) (lf 499765)) (node (lf 1098999269653364932) (lf 139651063988278) (lf 1163278) (lf 1098999269653364932)) (node (lf 16577781927) (lf 117653515976720) (lf 16577781927) (lf 16577781927))) (node (node (lf 1351717) (lf 3219847) (lf 95663954444328) (lf 1351717)) (node (lf 1663171) (lf 4496539664) (lf 117655797940276) (lf 1663171)) (node (lf 6510256201) (lf 1144031966183538774) (lf 7674737355146901635140) (lf 6510256201)) (node (lf 132507057873069) (lf 1144031961552699408) (lf 132507057873069) (lf 132507057873069)))) (node (node (node (lf 1597573) (lf 1657386792662171728) (lf 94564442800158) (lf 1597573)) (node (lf 11068532865973856059428) (lf 3375405) (lf 94564442882092) (lf 11068532865973856059428)) (node (lf 1495239061718728716) (lf 117653516083230) (lf 1135024762163822678) (lf 1495239061718728716)) (node (lf 1827031) (lf 139646432690192) (lf 1827031) (lf 1827031))) (node (node (lf 9597722763) (lf 134706416615636) (lf 8053506078) (lf 9597722763)) (node (lf 130853629116558) (lf 3359067) (lf 95665565122606) (lf 130853629116558)) (node (lf 6510223377) (lf 95663954444323) (lf 90169349013516) (lf 6510223377)) (node (lf 15638241445) (lf 963865983540641808) (lf 15638241445) (lf 15638241445))) (node (node (lf 5435957263) (lf 16980476124) (lf 8053850142) (lf 5435957263)) (node (lf 1024061) (lf 3391869) (lf 1135002771931463726) (lf 1024061)) (node (lf 1761367) (lf 1080973874818842696) (lf 135250937036836) (lf 1761367)) (node (lf 132506789404873) (lf 1080973869248479248) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 125355399856260) (lf 3514795) (lf 6442893352) (lf 125355399856260)) (node (lf 14430052551) (lf 109964249595920) (lf 8053850164) (lf 14430052551)) (node (lf 190221820510282) (lf 139646433230915) (lf 190221820510282) (lf 190221820510282)) (node (lf 139104127590573) (lf 139646433230864) (lf 139104127590573) (lf 139104127590573)))) (node (node (node (lf 1597575) (lf 132507192074449) (lf 95661001654302) (lf 1597575)) (node (lf 95119165653132) (lf 3424565) (lf 9298122878036193493036) (lf 95119165653132)) (node (lf 14027382927) (lf 138546787147806) (lf 1135024762164019286) (lf 14027382927)) (node (lf 1892581) (lf 8053391376) (lf 1892581) (lf 1892581))) (node (node (lf 139277) (lf 66528440148023) (lf 1135017065582231582) (lf 139277)) (node (lf 3691405351) (lf 3375457) (lf 954858786567913518) (lf 3691405351)) (node (lf 62128917192721) (lf 6442999860) (lf 135249326424076) (lf 62128917192721)) (node (lf 16443547813) (lf 1135002771930857488) (lf 16443547813) (lf 16443547813))) (node (node (lf 5838921759) (lf 1720444884563509310) (lf 1135039055815114782) (lf 5838921759)) (node (lf 4228243487) (lf 3506557) (lf 6442893364) (lf 4228243487)) (node (lf 135254830145746) (lf 116554675683395) (lf 127554489745446) (lf 135254830145746)) (node (lf 131957033566408) (lf 116554675683344) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 126455045701766) (lf 3211543) (lf 131948912312360) (lf 126455045701766)) (node (lf 598087) (lf 10939531280) (lf 138546787582004) (lf 598087)) (node (lf 1827027) (lf 2684600336) (lf 1827027) (lf 1827027)) (node (lf 16175194347) (lf 139646433427472) (lf 16175194347) (lf 16175194347)))) (node (node (node (lf 7158066364012550996100) (lf 16577896691) (lf 109955995041822) (lf 7158066364012550996100)) (node (lf 61026049810471) (lf 3424567) (lf 1144008871808598060) (lf 61026049810471)) (node (lf 999913480043151502) (lf 6442778659) (lf 1144046255204073568) (lf 999913480043151502)) (node (lf 1990887) (lf 963864884028997648) (lf 1990887) (lf 1990887))) (node (node (lf 11543879818) (lf 139654554599654) (lf 116556286296094) (lf 11543879818)) (node (lf 417835) (lf 3514795) (lf 9298122879135705120814) (lf 417835)) (node (lf 16309215443) (lf 117660831105078) (lf 90169483231246) (lf 16309215443)) (node (lf 15638257831) (lf 6442876944) (lf 15638257831) (lf 15638257831))) (node (node (lf 1351843) (lf 17114775774) (lf 1144052852273938462) (lf 1351843)) (node (lf 614467) (lf 3408255) (lf 1135017065582231604) (lf 614467)) (node (lf 6510272597) (lf 1080981571400237142) (lf 1704016) (lf 6510272597)) (node (lf 68727060930605) (lf 117654187327504) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 7046766629) (lf 3473693) (lf 783720896652492844) (lf 7046766629)) (node (lf 114362699792580) (lf 8053612560) (lf 8053850166) (lf 114362699792580)) (node (lf 16980353237) (lf 3624124432) (lf 16980353237) (lf 16980353237)) (node (lf 140203907735727) (lf 6442778654) (lf 140203907735727) (lf 140203907735727))))) (node (node (node (node (lf 1106053) (lf 17114718383) (lf 94561490010142) (lf 1106053)) (node (lf 11611234443) (lf 3473695) (lf 94566053478444) (lf 11611234443)) (node (lf 7315529741) (lf 107214061027358) (lf 1080980466855444564) (lf 7315529741)) (node (lf 6510338079) (lf 131948911771664) (lf 6510338079) (lf 6510338079))) (node (node (lf 13356032135) (lf 139104664576213) (lf 138546787024926) (lf 13356032135)) (node (lf 96218677297294) (lf 3547567) (lf 1135002771930906670) (lf 96218677297294)) (node (lf 1712209) (lf 1144008871808360492) (lf 1144046255204139120) (lf 1712209)) (node (lf 15906709733) (lf 1144008871808172048) (lf 15906709733) (lf 15906709733))) (node (node (lf 25840603766799) (lf 208915598770236) (lf 1135024762163740702) (lf 25840603766799)) (node (lf 8389107765) (lf 3424633) (lf 1144009971320225838) (lf 8389107765)) (node (lf 120960574963908) (lf 954873085252239432) (lf 91270471270436) (lf 120960574963908)) (node (lf 15503777959) (lf 6442893328) (lf 15503777959) (lf 15503777959))) (node (node (lf 29140078370853) (lf 3416479) (lf 95665565057064) (lf 29140078370853)) (node (lf 1728707) (lf 13086474256) (lf 1135024762163740724) (lf 1728707)) (node (lf 8120967253) (lf 8053850179) (lf 108864805060676) (lf 8120967253)) (node (lf 139104396091621) (lf 131948912312336) (lf 139104396091621) (lf 139104396091621)))) (node (node (node (lf 1138823) (lf 1657386792662138960) (lf 1080958476085461022) (lf 1138823)) (node (lf 11068532865973856059404) (lf 3457325) (lf 954857685445673004) (lf 11068532865973856059404)) (node (lf 1495254455284219916) (lf 6442999838) (lf 1144031961552781398) (lf 1495254455284219916)) (node (lf 17114587351) (lf 109955994943504) (lf 17114587351) (lf 17114587351))) (node (node (lf 11476787339) (lf 2023543) (lf 954873077803057182) (lf 11476787339)) (node (lf 3691421747) (lf 3391835) (lf 900815589428756526) (lf 3691421747)) (node (lf 7583965201) (lf 1080971124630487086) (lf 90169349013516) (lf 7583965201)) (node (lf 16443613413) (lf 95663954444304) (lf 16443613413) (lf 16443613413))) (node (node (lf 5435957261) (lf 139104597410012) (lf 138546787385374) (lf 5435957261)) (node (lf 4228309039) (lf 3416479) (lf 1144009971320422446) (lf 4228309039)) (node (lf 974935) (lf 1144024269602144328) (lf 1343524) (lf 974935)) (node (lf 131957033582820) (lf 109959216431120) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 1368103) (lf 3383707) (lf 116554675683368) (lf 1368103)) (node (lf 15503909063) (lf 116553870237712) (lf 138546787385396) (lf 15503909063)) (node (lf 1827037) (lf 1144046255204073539) (lf 1827037) (lf 1827037)) (node (lf 1135039063399416036) (lf 131949449314320) (lf 1135039063399416036) (lf 1135039063399416036)))) (node (node (node (lf 1204363) (lf 132507124990184) (lf 95663954444318) (lf 1204363)) (node (lf 129753983303844) (lf 3506485) (lf 1080958476085887020) (lf 129753983303844)) (node (lf 16040730767) (lf 138551552344094) (lf 9372081014206750490710) (lf 16040730767)) (node (lf 1925349) (lf 94561490010128) (lf 1925349) (lf 1925349))) (node (node (lf 3020038157) (lf 69826975031351) (lf 1144024264971190302) (lf 3020038157)) (node (lf 7986405427) (lf 3408225) (lf 963865984212058158) (lf 7986405427)) (node (lf 16174948553) (lf 13087014964) (lf 1146892) (lf 16174948553)) (node (lf 15369543845) (lf 1144009971319816208) (lf 15369543845) (lf 15369543845))) (node (node (lf 18656968758) (lf 1720444884026638398) (lf 1144046255204073502) (lf 18656968758)) (node (lf 8523341871) (lf 3539325) (lf 131948911968308) (lf 8523341871)) (node (lf 135254360342726) (lf 116561319559252) (lf 1359910) (lf 135254360342726)) (node (lf 16040960235) (lf 1080980466318344208) (lf 16040960235) (lf 16040960235))) (node (node (lf 1035923583015338118) (lf 3375389) (lf 8053850152) (lf 1035923583015338118)) (node (lf 7047028805) (lf 6442999824) (lf 116554675683382) (lf 7047028805)) (node (lf 1827019) (lf 94560953024528) (lf 1827019) (lf 1827019)) (node (lf 140203907735783) (lf 95660598951966) (lf 140203907735783) (lf 140203907735783)))) (node (node (node (lf 11074117765) (lf 16577880243) (lf 116553870114846) (lf 11074117765)) (node (lf 61026049810447) (lf 3359035) (lf 954858784151732270) (lf 61026049810447)) (node (lf 1071971074081079438) (lf 6442999848) (lf 138546787582048) (lf 1071971074081079438)) (node (lf 1892547) (lf 94564442800144) (lf 1892547) (lf 1892547))) (node (node (lf 94567463469188) (lf 135805928259798) (lf 1144030862041055262) (lf 94567463469188)) (node (lf 1414164371881738282) (lf 3375473) (lf 9371909855430677545006) (lf 1414164371881738282)) (node (lf 14430134419) (lf 6442893347) (lf 91268994875406) (lf 14430134419)) (node (lf 16577847527) (lf 8053489680) (lf 16577847527) (lf 16577847527))) (node (node (lf 1368227) (lf 17114710238) (lf 94564442800168) (lf 1368227)) (node (lf 680003) (lf 3441023) (lf 1144024264971190324) (lf 680003)) (node (lf 8120885333) (lf 117655797940291) (lf 1900648) (lf 8120885333)) (node (lf 7584194605) (lf 1080981565829988368) (lf 7584194605) (lf 7584194605))) (node (node (lf 1333122667058085924) (lf 3490077) (lf 783720899605282860) (lf 1333122667058085924)) (node (lf 127556839325892) (lf 13087211536) (lf 138546787385398) (lf 127556839325892)) (node (lf 16913244372) (lf 109955994861584) (lf 16913244372) (lf 16913244372)) (node (lf 16175194287) (lf 131948911853598) (lf 16175194287) (lf 16175194287))))) (node (node (node (node (lf 1138821) (lf 9372026984762366017710) (lf 954857684640038942) (lf 1138821)) (node (lf 15772000427) (lf 3490079) (lf 1135001672419278892) (lf 15772000427)) (node (lf 7315431437) (lf 109964249595934) (lf 1080981565830070358) (lf 7315431437)) (node (lf 8523604055) (lf 8053309456) (lf 8523604055) (lf 8523604055))) (node (node (lf 4899282961) (lf 139104664461525) (lf 139646432870430) (lf 4899282961)) (node (lf 130853629149350) (lf 3457357) (lf 1144009971319865390) (lf 130853629149350)) (node (lf 6510223433) (lf 1144021519279570988) (lf 1144052852273938552) (lf 6510223433)) (node (lf 16443580645) (lf 95661001654288) (lf 16443580645) (lf 16443580645))) (node (node (lf 95667109314694) (lf 16980541676) (lf 1144031961552699422) (lf 95667109314694)) (node (lf 499757) (lf 3449251) (lf 9298239972726016966702) (lf 499757)) (node (lf 134154714497220) (lf 963880284506996808) (lf 114360215797796) (lf 134154714497220)) (node (lf 66528037642281) (lf 8053506064) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 94569074278532) (lf 3449251) (lf 1144009971319816232) (lf 94569074278532)) (node (lf 125907571875973) (lf 107213926793232) (lf 1144031961552699444) (lf 125907571875973)) (node (lf 8120967241) (lf 138546787385411) (lf 8120967241) (lf 8120967241)) (node (lf 132507057823917) (lf 8053850128) (lf 132507057823917) (lf 132507057823917)))) (node (node (node (lf 1204359) (lf 1657386792527921232) (lf 1135001672419213342) (lf 1204359)) (node (lf 95119232770189) (lf 3359023) (lf 963864884700430380) (lf 95119232770189)) (node (lf 1495254454881517580) (lf 131948912074782) (lf 1080981566367072342) (lf 1495254454881517580)) (node (lf 2089183) (lf 116553870016528) (lf 2089183) (lf 2089183))) (node (node (lf 1155085) (lf 69827109511255) (lf 1080973869248479262) (lf 1155085)) (node (lf 133052920774802) (lf 3490139) (lf 7896161322331974303790) (lf 133052920774802)) (node (lf 62128917192777) (lf 1135014320159031342) (lf 91268860657676) (lf 62128917192777)) (node (lf 15906676933) (lf 1080959575597105168) (lf 15906676933) (lf 15906676933))) (node (node (lf 1225023080250851340) (lf 2089087) (lf 139646433230878) (lf 1225023080250851340)) (node (lf 4228309023) (lf 3441021) (lf 9372080992216517935150) (lf 4228309023)) (node (lf 1108007568553951430) (lf 963886874261880899) (lf 127554355527716) (lf 1108007568553951430)) (node (lf 128108541542600) (lf 1144024264971190288) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 30239724216359) (lf 3408145) (lf 1080980466318344232) (lf 30239724216359)) (node (lf 14430036103) (lf 116561319460880) (lf 139646433230900) (lf 14430036103)) (node (lf 1810643) (lf 139651063988344) (lf 1810643) (lf 1810643)) (node (lf 1957999) (lf 1135039055815114768) (lf 1957999) (lf 1957999)))) (node (node (node (lf 1335435) (lf 132507124990160) (lf 95665565057054) (lf 1335435)) (node (lf 129753983303820) (lf 3359031) (lf 94566053838892) (lf 129753983303820)) (node (lf 16040648847) (lf 139646432993310) (lf 131949449314400) (lf 16040648847)) (node (lf 1990885) (lf 900814488306286608) (lf 1990885) (lf 1990885))) (node (node (lf 368653) (lf 140204310421719) (lf 963886874261880862) (lf 368653)) (node (lf 11437512784544503578662) (lf 3473761) (lf 8855401021365870575662) (lf 11437512784544503578662)) (node (lf 16107839688) (lf 138546787147828) (lf 108861046964236) (lf 16107839688)) (node (lf 16040927463) (lf 109955995041808) (lf 16040927463) (lf 16040927463))) (node (node (lf 19059408908) (lf 14093884494345342271550) (lf 138546787581982) (lf 19059408908)) (node (lf 8523341855) (lf 3359103) (lf 139646432886836) (lf 8523341855)) (node (lf 135254830145734) (lf 116556286296131) (lf 114362363281476) (lf 135254830145734)) (node (lf 1941613) (lf 116556286296080) (lf 1941613) (lf 1941613))) (node (node (lf 2751782949) (lf 3391773) (lf 138546787385384) (lf 2751782949)) (node (lf 598085) (lf 13087014928) (lf 117654187327542) (lf 598085)) (node (lf 1728715) (lf 95660598870032) (lf 1728715) (lf 1728715)) (node (lf 16175194343) (lf 109955994943518) (lf 16175194343) (lf 16175194343)))) (node (node (node (lf 13221601413) (lf 16309182643) (lf 6442876958) (lf 13221601413)) (node (lf 61026049777679) (lf 3391803) (lf 963865983540690990) (lf 61026049777679)) (node (lf 1071978771065159822) (lf 107213926875180) (lf 139646433427552) (lf 1071978771065159822)) (node (lf 1925315) (lf 1080958476085461008) (lf 1925315) (lf 1925315))) (node (node (lf 11543879812) (lf 1693419988264583272) (lf 117654187327518) (lf 11543879812)) (node (lf 1458346) (lf 3408241) (lf 1080959575597514798) (lf 1458346)) (node (lf 1744981) (lf 8053612598) (lf 114358739402766) (lf 1744981)) (node (lf 16040911047) (lf 138546787024912) (lf 16040911047) (lf 16040911047))) (node (node (lf 1400995) (lf 140204243271902) (lf 900815587817930792) (lf 1400995)) (node (lf 1614019) (lf 3506559) (lf 116556286296116) (lf 1614019)) (node (lf 6510272585) (lf 117660831383638) (lf 1949806) (lf 6510272585)) (node (lf 8389500973) (lf 117655797940240) (lf 8389500973) (lf 8389500973))) (node (node (lf 1400875) (lf 3522845) (lf 954857684640104492) (lf 1400875)) (node (lf 127557309112518) (lf 138546787147792) (lf 139646433230902) (lf 127557309112518)) (node (lf 1826911) (lf 116553869934608) (lf 1826911) (lf 1826911)) (node (lf 17114718443) (lf 8053391390) (lf 17114718443) (lf 17114718443))))) (node (node (node (node (lf 1204357) (lf 1974385) (lf 963864884028997662) (lf 1204357)) (node (lf 11068316684945203691532) (lf 3457321) (lf 1144008871808237612) (lf 11068316684945203691532)) (node (lf 1495254455284219972) (lf 116553870237726) (lf 117655798022230) (lf 1495254455284219972)) (node (lf 8523603999) (lf 138546786844688) (lf 8523603999) (lf 8523603999))) (node (node (lf 1006739467) (lf 138554908754148) (lf 6442893342) (lf 1006739467)) (node (lf 130853629149326) (lf 3490125) (lf 95663954509870) (lf 130853629149326)) (node (lf 7584096337) (lf 900827139535339566) (lf 78074720927756) (lf 7584096337)) (node (lf 15638241477) (lf 954858784151683088) (lf 15638241477) (lf 15638241477))) (node (node (lf 1140973581) (lf 16980541660) (lf 131948912312350) (lf 1140973581)) (node (lf 8389107757) (lf 3375485) (lf 9372026949020989390894) (lf 8389107757)) (node (lf 134155184283844) (lf 109964249792584) (lf 127554355527716) (lf 134155184283844)) (node (lf 62129453998121) (lf 954873077803057168) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 125355869642914) (lf 3482023) (lf 6442876968) (lf 125355869642914)) (node (lf 1026937276495052932) (lf 107214061027344) (lf 131948912312372) (lf 1026937276495052932)) (node (lf 778315) (lf 138551552344160) (lf 778315) (lf 778315)) (node (lf 139104396091565) (lf 138546787385360) (lf 139104396091565) (lf 139104396091565)))) (node (node (node (lf 1335431) (lf 132507192107241) (lf 1144008871808172062) (lf 1335431)) (node (lf 130303739125925) (lf 3408175) (lf 963864886311043116) (lf 130303739125925)) (node (lf 16040730823) (lf 8053612574) (lf 9298239994716249522262) (lf 16040730823)) (node (lf 193520556818512) (lf 6442778640) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 3020038157) (lf 69827109511223) (lf 109959216431134) (lf 3020038157)) (node (lf 11363716799950764785700) (lf 3539291) (lf 954858784957300782) (lf 11363716799950764785700)) (node (lf 53331750363153) (lf 1144021519413788718) (lf 114358605185036) (lf 53331750363153)) (node (lf 15906676901) (lf 95665565057040) (lf 15906676901) (lf 15906676901))) (node (node (lf 696373) (lf 1720444884563640382) (lf 131949449314334) (lf 696373)) (node (lf 8523341879) (lf 3473789) (lf 117653515976756) (lf 8523341879)) (node (lf 122060220809414) (lf 963886881576763476) (lf 114360350015526) (lf 122060220809414)) (node (lf 131957033582792) (lf 963886874261880848) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 126455515504802) (lf 3457297) (lf 117654187327528) (lf 126455515504802)) (node (lf 4899528773) (lf 117660831105040) (lf 131949449314356) (lf 4899528773)) (node (lf 1810635) (lf 1144052856904466556) (lf 1810635) (lf 1810635)) (node (lf 69826572574767) (lf 138546787581968) (lf 69826572574767) (lf 69826572574767)))) (node (node (node (lf 1597579) (lf 132507124957392) (lf 3624304670) (lf 1597579)) (node (lf 129753983254668) (lf 3408183) (lf 1135001672419639340) (lf 129753983254668)) (node (lf 1071978771065159878) (lf 139651063988254) (lf 1135039055815114848) (lf 1071978771065159878)) (node (lf 1876163) (lf 954857684640038928) (lf 1876163) (lf 1876163))) (node (node (lf 9463480452) (lf 140204310323415) (lf 1080980466318344222) (lf 9463480452)) (node (lf 516157) (lf 3490145) (lf 963865985822670894) (lf 516157)) (node (lf 14430150867) (lf 117653516083254) (lf 114358605185036) (lf 14430150867)) (node (lf 16577798375) (lf 117653515960336) (lf 16577798375) (lf 16577798375))) (node (node (lf 1288081174635470862) (lf 17114775790) (lf 139646433427486) (lf 1288081174635470862)) (node (lf 565315) (lf 3383707) (lf 109957605818420) (lf 565315)) (node (lf 1108007568553951430) (lf 117654187327555) (lf 127557308317776) (lf 1108007568553951430)) (node (lf 8389533805) (lf 1144030862041055248) (lf 8389533805) (lf 8389533805))) (node (node (lf 7046766631) (lf 3440925) (lf 139646433230888) (lf 7046766631)) (node (lf 663625) (lf 131954482479120) (lf 1135024762163740726) (lf 663625)) (node (lf 122060556353738) (lf 3489906704) (lf 122060556353738) (lf 122060556353738)) (node (lf 17114734831) (lf 116553870016542) (lf 17114734831) (lf 17114734831)))) (node (node (node (lf 13221798021) (lf 2007157) (lf 131948911951902) (lf 13221798021)) (node (lf 11142112669538808283150) (lf 3506491) (lf 95663954493486) (lf 11142112669538808283150)) (node (lf 1071978771065127054) (lf 900827139401121836) (lf 1144052852273938528) (lf 1071978771065127054)) (node (lf 1990851) (lf 94566053412880) (lf 1990851) (lf 1990851))) (node (node (lf 1171471) (lf 2072701) (lf 1080981565829988382) (lf 1171471)) (node (lf 4094074925) (lf 3457393) (lf 95665565466670) (lf 4094074925)) (node (lf 958549) (lf 13087211574) (lf 127552879132686) (lf 958549)) (node (lf 16040911015) (lf 109955995058192) (lf 16040911015) (lf 16040911015))) (node (node (lf 1466531) (lf 3195139) (lf 954858784151683112) (lf 1466531)) (node (lf 1630403) (lf 3539327) (lf 117654187327540) (lf 1630403)) (node (lf 8120967255) (lf 1144031961552699459) (lf 1998964) (lf 8120967255)) (node (lf 139104396091627) (lf 1135024762163740688) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 3154485291) (lf 3359007) (lf 963864884029063212) (lf 3154485291)) (node (lf 1663051) (lf 138551552344080) (lf 9371900862525073948744) (lf 1663051)) (node (lf 6510338135) (lf 117653515780112) (lf 6510338135) (lf 6510338135)) (node (lf 17114718439) (lf 138546786926622) (lf 17114718439) (lf 17114718439))))))
set_option maxRecDepth 524288 in
private def p11119 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x19629980650a9517e604082bf05b20a0413f45f7834a17ba2fac1a9012d17ae13e82d30ae5021e03180868aff06242bf45bd819e07ec2de42bf819209d42b582be84ff035413f42c98a4e0b242e742bf8b8e0afc12145df8016000c01b42c58ad20b122e5c5d105010abe24081f509cd007e00f82ae8aa3001c02f454780fa0a6a297c09501260aae00d82b6847704840748134838303542de41bf8456172a0bbc189055502a601f80a88203070411d40b3820205da053c0b304a1012e05380a3037e01c2023c04b008e0124297428d807214ca019c0330b85055e115815681170314017807f0b52177c0454099819609ec14a80990535021e017807f010d028606882d5051a015c050817d0bd5027e04f82728a870344069844c836f00bc24c407984e6034c16a85d680bb06d40db40298052000c02e407780ee15442a3407780ee01e42a145f38aa601d42a5453d83ce084a293c0c90b8109762df84708097149c025853c82df05ac0b78120836f06dc12e45f1845e15ea2ecc1890bb117be0e58265036e095a2f6c0d1050917ae0f6825a83f700fc0fd80a68b4716542d18256850b07bc2eb82850b3d17a6081824285570aac0a740238b46008c0a945e78a66011c2a040998132093a2ecc5d9029d179602185408bc703a407c409f8086027a2dfc1f7035d07e6230804307f1029604081f90b7e02940e081ce84ff167c13f85bc8bbb0b4413485c0813f0a3404f829a8baf061c2eb45718bba12f2141c5710505026605c80990169178606880568bbf081413c45dd8086111a058c5a90925027e058809e8b6f031c0ee824305a209a42db45db84ea171a2ecc175022d029605280a70043008403845d78086015a2eac4bf008611222e9c2cf043e05122e8c2750b81173e0eb82428b9b09d42d441f58ada0b242d441f183e207d40d0411d831204722e5c0e902a5166606985988b9303142db4251830e09420c2c0cf0309171e064805482a309ec0c3825104560542165c127031d0b06160808684a303541284185830a0b2a2e2c183031e047c15881ed05aa160c01f80568b8704ac026426b84d6015a2e0c03100a916fe0fc82568a7f14fc03b853a8a7314e403a853a864f0c9c101834a8b1b00442c645818b02090a2dec18700ad16ee06482428af7061c2bd45b981ba037c07d45b7806a01520d6c16102c60f2a0d5c0e301be053a0a0c1ad035605022dac1810175079606781e48b6716a42d8c57d031d05ce0ba817302a116be13d82d501aa167c02b81ed007e04822d6c1370b570624074814e8b53031401780548b4f07e412d45a583da01ac05245a38382016a2d0c1ef0b3f03540c382528b3b07142ad459b8316096a150c22f01560a84128427f807e09fa0d7c18d04b5019e0d78066858302e4057424b815602ba0d8c067036206bc12541e583020b020f0c1e503c206822c9c1850b2516660f78252858b061c162428f851e041a2cbc06b016916560df805a8aa301d42a84593845a09422c7c091035e0162106c1c50419082e133820a8b1704dc0a74587845e02ac03682510b1e02d2145c06d016908f60e2823c81130a2c044457b81aa094414280568af3018404845698af20b62120c57b04810b5e14e82dc859708cc12842c5819e0b061178250857302ac14d42a7854e042201ec03d05990a9e1528278851f0a9c16841eb8362019a042c091010a07aa0d9c28f0141039e0d9801f01cd0ade0d8805882ef04dc0bb42af83660162156c3dd07ca05641ea4027804e0002155c17102ea0462151c0c50ad109f6151827c853b0ae414e42a985720ada153c2b9054d0a9616082a4850f0b04143426f858209ba148c2c5052102ee16580ba80df0b2c037429f85ae0a7a14ac2d7052905a61578168853f0aa40b4429d855a05a205dc2ab02d102b614f80ba80df0a7405d406981ba161a02dc05b00dd016602c806880cf0164033405f80be02b2167c0c9048101ce0c682ce8047008c03942cf8406097208fc1810b15046e08d8173023d0a6e16b829b0175051e02d82ce828b05140b681468b23069c0e54177831205da038c05b00e1055613a828082a7054c0b881548aff04dc0a84219843208ea167c0230afd019602c801b00c90a2e167820585820a2a0c9c193040900a6014804485bf15dc05e821b01590a8616f80bb05460a822c7c2db05330b1414c40838126025c041803680bb00a401b401980ba020c00c458d801e0682161c081014509960da81ca807b0994161402b810200ac02240398072001401e4225844a088c0d04261818e0774121425f848e092410c81ab03410006000826104bd162e0c782530b1309ec15840e781ba039a2c3c1ad01cd09fe0f680a684d709fc13585858562063a2c1c081014d16060e8818e83870634101825a80e7016c0e180728aff070c038457d84ea0aca0e8c56b0565073e04080a48323073c0c881d0859309a416842bf805a07542ba42bd837608e2131c2c903b2098c15e820c84cf099c15f456d818a15b22bdc27b058d15e62b58573818215ca2bbc05d00be02f22bac081012915ce11082408ae3099c137804c84eb0b2c13a456f81c2038c0bb456d83b2090a146c2d7051915ae16582c885ab0b5c13f428585ba0ae4142427b85ae0b52134c26904f515a601780550acf013413a82cb04d9159601a8031073d) (ReplayFast.packedGroup 6 0x464158827b00ae167c0688326823303dc147818e80af09ec16a80f701e2037c07080dd0306015c2cf803f0232063407c834a816f060408f818f016e035415985d105c50abe093812905ed0a9e0bf82b8854303bc196428f851e0bdc0978348851f04c409682e88517049c1454227854a0ad20d4c1a90565021e0a281e700ca021a0bdc0ef062505160f38244828705e408bc1e7049103de078811701ee0d9a08bc11701ba038c0bc8142827b00d418f41098456054a082c129031d03d607782fe81e3037406f82a081df03bc07b80f501e103be0a28109024608fc077817b05da149c13a82b30ade05f40c740ef8012005c01b813d01de03dc06485c102ca0bea077c0f701be09f416985bb01de041429a413d824603dc09e82b3031e05940b382fb044e149a09ec0dd0279042607b81610211097606882ae83570a3c2dd411786a60426027833281ef051408480f7056609d42b585c7020a16ea07bc25d01ee063c0be817f030206ac15380df01c204cc08b41ab83560d82153c0df01c6053c1ac813b05dd089e01882a68213037408480f701be03e2084c22704ba05142e3827904ea0a94159818f02ce0422113c25d028a03dc018822702660bda113c0c90572173c0eb8167051d051611f8197033e0374199804f044e05141a9425d81ee048c0fbc0df01ba03e209ec56b0ba503de1a382e902520d1c06f80f7031e04f40be817f0686162c1a240f781ee0aca09fc5e90b8d045e0fb8116827b04f407b825d0566063c0be81aa81ef15ac06e82cf043e04fc0a2834281e3037c06e80f701e21582116c341067208b419f42b9824e075c2c042b783b607741f641ef83de047a157c131008609ae0c1826a854303c407a85628533060c0c7858904a10a2e094812507910a2606a8592850f03542e24285830e16ba13bc1810306100212ec25d068a05641a1425d82ba05841a7424380ea153a106c181030605fc222420b8302060c1c44205808617820b8c189029d02860b880a083ff035423241eb824a0ba20dfc2690b9106de0928129071506d609283ca836716a42074005800a057c0b18434800b10e40ac8440800700140018044835309d42e44193835a0f540b283c68163060c0c740a381960a2a050c1750241021e0cf8197045100ae01581c3031a096c0fe81ff00020e3c1d583b904b208ac1e180ab01960a2c14b856b05ea0bc402783d100f60f942b983e680f705e41128246805700041c083b901820fa41e1802b00660f92015c00107c60fa41d581ef071e0f940e2855d0ab6009613281b50325003e06482750ad6171c121802d053100362b985068017003c05181a08003002c012800100f602840e1818d0b46096403b81a9001a021c05e802b011e000c15b8244804b002c05880130016063412d80010386168c01281a98a7e15c42ce85d4804b0004089811501fa009428082b909ad02c6000800b0386168c2f94013835217ba006c013001a0112051c58d002e011203dc00b00f6000403380a100ee070c2d140a18bde06940d18244810f086c02f407b80f6000400580a3092e112c06081c30982021c03f804301420a22051c0010146002c0f58495044207142af85f70ab5028e28b84e7092602c412e8515019200bc13c82770442081414882c080f70abc275406582f20922005c1b3089a146423b84ed0182019409585c1006209e41378287009a00fc02184c30102160c051820100d601c428e800b0006071401b857900f501960d9847709da12640db806300c906ce0d981bf09ce04ac20e80d5050a127c040846704fe13a415d81c5041a156c0ea85fa837f06cc1508001059200941058413097e12ac06085c101aa09cc13d859304a206fc259420b825600040f780d3050a112406085c1038a082c13c42c9836603042e0827305aa0b24040827f088d0b2625e80d30bae111a146c0d30bad09762388063092506ce0d98481005e0a320d9c1eb092a12240608409006606ca0f5c00100c600bc032406783d6019c122409d813a154a0a8c18902a108ee06680d509f907e605f8032802b062411d811c801f00540078044800300040e1800108ce07e4060803100aa09e413785c304b90ae606485c104fa0b4c2b9813b0a290a660ea8096843b032c15c413b81920b22000c00108ed026610e813b00bd000614c83f90002119c060808101310b6e0f3852f0489001e0098007006d0a8604080c10542026604c827f85aa09ec13f42a18182109c22480cf015608bc2e0827304f60a5412780b503da01ac0e7429988ee119c06083f903f2172c0e0426d84ea031606085c0808302ac020409984e61702045c0c10bba15ca020c22f01310006000845a806708bc06780ab030e09442bd82a105b600fc03e82990b2e028a000c033018a119c1fc80010b8209cc23482d5019a02ac0e184770a8e16f2000c03308e20fe406281c308ee170409582730546010418c831b000209c40458472806700cc22d41b388f6034424080c10b96175a019c03308c216fc2a185cd05020fe42eb8476806700cc230408b81aa09ec2c98251045e014a019c033031a096c0f6808b03660344223812b0545022e2b881db011500ce2e6826d0bfe113428c8043006517fe2a185cd0502175c1fc41b380fe17340d94551843615422fec0c90ba117ee04085750126006c2a5c1a900b1)) (q (ReplayFast.packedGroup 6 0x23c25b8163095902c610680a7031e026e15882b304f609d4062809b09c9029e09581290a09026e27081e5099d021e0ed810a80cb086c080404d83b60822006c00d009a1244019850900ca16a4139827b0b7e144c28881e509ed01960068509006601340328442809b00340198509009a021c0408443014a144c13f82b101e101560608054810f003428480330972110c04782d50562021c0788512810f16fc0264053811e0b5415881830209013600685090066143c098844304ba12e414384e30a2600c4062827904de037c026400d8066026c02984df010e12342d4827d05a60032043c053010e10f405285f90a15014e0298033007200c42994053810e00cc09480a700a6063a053c17d0b4e0832043c033010e04ec28240878066029c0948033010e060c05d843e810f063c15980870b6615ac2b9847e814f00cc09482bf014e0acc05840df807e037a06dc18f03a20982068c0d1031d036606880f081af04bc2d940bb83ea101a04dc0330176026c259843d0a4e09cc16a85bf051a142a04dc0330b7e026a03cc0790a4d026e09480d101e2111425d80310086026a068c5fd056502ee01980bb0a0a12d40948121087d02ee09d80328043160c0e781b90041029e09d843e8137159c2e34087891e07d428640658306143c0ce849080a70afc159403386fe00cc029818d01a20192029c05303060f62029c3d907be032402982b907b5014e2df803387c200cc1d4805307b6168416e82a9030e0b2c1ec4053810e014c1ef811702f201961e7804f076d014e01983a907c2061c06a80c900a60b5413d81c104a6026c03283c080a70b1c02983b6810f0e6401c828e80cb035413d80a70535014e2b983dc80670f841db80c107ba00cc1e0402783520b2a00bc0170ae60b4413480530b8e009c138405784e60ac4163813e802f019400b831100ae077418781d702be05e40bd830880cb015c00b85bf03560b8202bc017023a0c5200bc01700ae0304064833480af07740c180d901b605a413e829d05a2005c02b85bb0b820bf202bc1dd0306036406d816904fa015405d82b30206063a00bc173039604dc0bc8087031601940a082470446096c00b80570299021e0e5817903ba060c124811d03ba075406b808706d5072e0ee818301760acc0c781dd025207820b9c17306b6014419e417383ba074c0bc81dd02be04740de835e823b077406d80d9030216d416c811d039605cc1ad81e5066d05ce06d80d903ba16d416c811d04a208ac140859f03020acc0c781c1007e07b40b9411d83ba036c06c85b5056603c4170410d8b3e070412881ed007e08ac08e401183fa004206bc0d701b207540f3810c83c30774175816305f1043619180350b92043413c4151826e05420eec2f301b2036c0ee829f04e6031419841dd83ba0da40c3830a83bb07741a881e106ae056c1b141dd83ba0d940f5c18d01a107860f08351009e0cc20f0c1dd06ca062c06841dd86c60bcc045833082e7048c08ec1730239075e0eb830683b303b40b8408781ae036409380870595075e0b1830e83a7074c1ad81630699074e0af815906a9072e06d80d905ae052a068c17901a106f60c680d08297052c128410d854a04320d5c30d01ae036409581d7035506ee07881af8afa031205dc0d901b602ea0d0c56903c9067e0c781810306115c0b1843a833b04c42d940d18aee03420bdc57702f500462bb801080af15dc02b40178aee005a004c577001101162bb8044807715dc01d40378aee00da044c26103ba022209fc13f031d066e1208288832f032c2c340118316004412c417b83160346068825a824300c407b4119830216ca083c5a9030209d415982ca81ef023c0218282818f031c0ec812d0b0102760f6809c80eb14b403a852881eb0adc1ce81d7074103860a381ce81bf080c2c140d1802e0962008c237046a0042047c1830409021e113810680f7023c05e4017837609240e9801680af074c0de80108013002403d4045801207c201dc00903c100660048018806f002411240178012097a008c0090341002e26d804f09fd002600582e3007600440048017006e015c0e5804480af03dc0058087055e0bdc01d805701be03842c1812105ce063406881ef0601038e0c085988017002c115805701be095c0a9811881bb034c0f7400b8016066c00880708017015c01d81cf01ba066c0ce819f032e015c01d81cf001602762a0809d0ab9037604380f700ae0cac1818131053206bc19740878076021c2df805701be038c07a8583007e05ec06e857b02e2046207ac087033a066c0cb819f01ea0a8400585e502f5021e043803a81e30604082403b8076048c07b80f105ca0b8c077c18301dd03c607b803b024603c40f581f681e303dc0c0803b0246093407841f7864a0c5c0c185b281e3063c15882b304f609d42d480f083d7015c0d7413d84fe1612078c3250642079418e403b81ee07dc0f581f701e2002400b803b027a14da08cc119045a0db4119835c816f090c2a2405781ee02dc0f5805703ed07ae09481ea816f156402bc0570b7e0ad40f680b6856b03740048017010e00ec192828f806a14ca118c0630a51072e0408197001201640484119845a08bc118836081df16c42e4405780ae04d40cd8197039616e205bc123016d0376077836e80af037c06e80f903da03dc07883050306) (ReplayFast.packedGroup 6 0x32017c5b70032060c06b802f02ca0fba017c0190306035c0098179036200e40b283bb072215941184019803216fc01780df017e021c04782210ae60b34168829104d216a41b88063015e02e4044408f805e037c0768386810f00bc06f8457006b06ec1c2402f8026006401a8039005e03ec0bc81b10a56018c1b881bb080100be00c85bf005e03d41bd402f82ca00bc2df8018805f0e14217808f08ad006600c80c7003202640b380a7005e16a409880868133067405340198032004c04c844f02be16b421f4099802605e40de80270132082a00cc0190162031e2db8450816300640588165086207d41bd40b1870a07d422a4019803207ac0094019818e00641c18453011f04bc08c4019818e0064058812d038e023c22c8107070d031e079837a8033004c0bc8191036200640b28457030206741c2401988320fd400c842e816309dc1ff80c707e900660e280630a99004e0098019080a0e5c0c180e108f901560dd8032809b02c406a4019809e039c009c0d9002603e4026401381b2013400983d307aa0154139819302be00cc00c85bf07ad01361be85a904f209d413382b3009a03dc21b404d8872057c21a8131033e166c0f6804c81ef106c0dd85bf087503b60dd845881b30364076804f01f603e407b40fb80720ddc0178133025214da07cc183011903b607c804f01da058c27740ed81da058c21040f9809e03de0b183ba813306040b38131013200bc043c279054a021a06cc1ad02c2058c217818301b216ca07ac419037610ca079c433020e10b2076c183033903ae165818f02520e72074c15902be140a073c47d02c6120a071c41f084a038c02440e58306038609480c281bf100c2db842281b709ec0a540d9825206d206ac3a30186121a069c131018706bc0c740bb82be05741e540b78022063a058c1290745029e2db8386813b16dc1f7409b82be0ab204cc1b3071101a6034814e812f03d413a856b0b9216ec1d0408f84c615b2024c4a1074a012423c815f000901262088183011e0124251408f894210442d4827304f6057c24e808f02f612941288163045615fc24d408f82f2058c24d408582be0212046c1290b6502160ac84dc80df01bc14b80a28107119c055846880bb0884061819a80b70554102405781020b6a01bc08104fd00760bc8249048e078c0ef8223003a00da02ac5c9072d005e2b982c705aa005c0e0404b81aa0b5413d81c1007e160c16181ed028e042412a40498252036a00ac20901fe00fc0f68014808f032402b40258316169a011c12702520eb200fc12502520e5200ec045003900660748018803b072410b401984f60624142825102ea055a009c183004d0046094808e800b000c002400f85b20a0408640038006020404c808103b205c4069804a800700442d68003001e16fc1058011028605b40b4801302a2026c1c3401385620b1c0c7801302d606dc0cb81b480270ebc1d885730749004600180110b7e003e00785ad01e5003e011800f000600460c981050176040a007c0030316096c008801d032603a400c805d0b56004c0428103024602c40168183001e063a00ec39102c60e3200cc01f00ed003e1598275001e01541de400380060064040809901a605c200cc0030386160c16181470039002e02d85950372084a001c129004a00640148559022200fc011859b008e00640c48003023a166c2c5816302ca002c053842a808f05340c680f901fa033c1358414804b0064001811d0046166c0468123004a045c0a2853d02de069404140258bce00b40128165023e0acc0c78181030610ca012c14d013a025a001c0190b360094079803f008e03a40018023020217ca012c019002a05d40128048812f0364264408d842e085408d81a301d2020e07581cc80d304e40a940478252025a012c5ab026900660128019022a0072012c019022a044c2df808301c9006600c8047004a08440244047804616fc0c8801300ba16b409185f301cd006600c8049021e00760a980df02e100660c485bf00460064087813502e2162c07d80b100d100660c48259046a16fc02e8177008e0a2c076802d000e155c02f80bd011a006405b801d01c203da073c0e7031903f603680310a5903e625481210851039e0b1813e810b068c2fa408381fa03e40d3826480bb03a40c480fd0bc601742c8406981ce0214034808281ef117407b83f4831b118c09083fc829b115c09084ca827304e411c411f8bb609d40a640f3826a0396145855881c303cc2aa40dd8102163c2ba4085803a039404240d3822a038204bc0dd024207fc1354085810a025a04ec0d3013a047a06ec40107e603741fd4099813202f20bec0eb02e105ce09380dc82db0fc40b283cc82d704941df40b182da04e412380b1049101262ac80490a8105a61da8377024a05442c2414d818a13620a0c081017904fe22f83f704ba11b208ec13301d21762038c05f033201c2082c3f102c60f5a081c37d02c60e12080c54b003f007c07d40df82720af2050c0a102e102ee07480a6816307a411440a78312054c0b8822b02ea15ec142803f056205dc091819e81230204048409b86ee0de40d08384811f049c1f54005800a026c006811702f2023c019409b801a045c0b5814504b609640f98218811f04a404d819e800b00cc05881c30066029c00681eb000a060c0c782b105aa))) (q (q (ReplayFast.packedGroup 6 0xaa003c007005e02e407980b1001202ac06080cd04420b14007818b04b200d41158237046a17ac2e3802d001603a42b9803d0479002e012803b01e2025403e806e8013026c03185b7004d001e01980b900a203ca002c05d002d000e00380d501d2000c0f3814300ae091416d800b00fa0014060808301c60214061806d0062010c29680290a75001604180050012038c02780d6801301b401885c10a5a09cc1558029043a14e402180c2800b006402a4003800602dc04c808f009e014404680d302f202cc09b817d0011000e018803900ce000c11880e3018616a413985bf05aa01d404e8051051a07040a380af002600fc0264003810a01a405f8055000602140278065008e1704066805102f209cc043817b0492091c16a8295009200140f18223016a0a340e0804500d602a403940198196019404f85c0800f03a406a805301be039c2df801d045e008403f80310032020403080070aea0374298855100f5001e00d8059032a02f4003805e80c302040488549000e0b7a00cc08100c2024c0488019000e177c05e807100ed01fe05080c101be039c2df801d045e02ac02980ed0146174414b402181be039c05085bf003a08bc06780ab00a6025c05f802101da01fc03740218b7e007407380df004202840fc809681ab009c07480630286036402780b080c7026c07980b1017e00d4031804f01b205e4123821f01aa092a074c00101d103ee2fc8261016d03560df8292802b172413c8267054a04ac0ed82a3002a042a041c013009e0352001c003010500ae001802a8003000c00040f9800608ea07bc00309e903d6001833a81e7000c1e140f180060eaa077c003082503b600184c081d7000c19440e980060f8a073c0030a35039600184a681c7000c26840e1800613e206fc00309f5036e00184fc81b3000c1e840d7800613ca06ac003095d034e001848c81a3000c28340c78006109a061c003083902ee00184488173000c1c040b780061202058c003077102be00184de814f000c27440a1800613aa04ec00309d9026e001839a8133000c24440978006125a047c00308110236001848a8113000c24a4087800611ba042c00308cd01ce001846080d3000c22d406580060fe202ac00308d1014e00184748093000c23b4047800611aa01ac003071d00be00183e4804f000c1f34023800612fa010c0030895007e001844c803b000c28f401180061472007c00307d1003600184c2800b000c2398477045e11a2001c00d000a000c007802302fe015c008801d0bf200bc1bb401d800a057c278400d800a008c0078003001a007c040812900420074013401f804600140af83ba801b00140068425004600140068003001e0204028801e804f0ac413d8185082d004600680050046009c21240058022000c00780050046057c0bf80350bf200bc023403583760fba002c02302be00341f880050a490046011815f001e000c02b817f00920204008801d00690126006852301a60fc2013c00d00a21352001c003004e0016007808d0009009e0138047801e01540024003801e000c002802702be0e140af81bb0841000e00280270006003422c800d0286056421d4027804e003c00280470092014c03280f080a7060c006802f099901260298047804e0124043800f000a060c06d804680930034007800502be0fc2013c00f004e050c0014027801e0014013805302be05642584027801e00140af80510789000e0138003009210fc0af844e8093009c00680490006083416582b104f60acc13a800d018a038a024c027001a0e241c1817306e9009e013805300d206ec02440698092060c00680d3098d009e00180330306003401383b3075a0b2c032c0db0561009e013800d07e205cc1f540278006057c01940038006003a006c00d001e000c0398203039e01940a0402182fe057c05b400d804200340078005037a05e404240218042008e002800e804305fc060800d0b7e01a40de81790042009c16582b304ea013c2e0837c804305fc01180c30041009e12e802680d300342df81bd02f203a2006c08900d2003c001800d011b05fc017408980d2003c044800f00060324153800c8113000c00685bf02be0faa034c00f000600340bf85bf00d201241d880d3098901a6007808700060034034808904ba108a044c131000600340bf80c2810f003c001800d02be0fba034c5bf02be148202ac15f070901360c480a1040201a2013c149013500861d7815b074d007e26a84d3024e00760c0813c8033083c01040138092127a007c0190026007400f80270306011c13d802f07260154168856b0552063c09185bf009a003c04340558ae60e7a017c12901a1009e2df802e803f10341d080e50909007600c8013003a060c07582b304ea025c29380c50909007620683730276102a009c019002605e40de802f03060134013812300aa007400f4055851600442d6815f00a9009e00c801302f206f40178183009a063c1588151004e015602a847e804f060c0c782b304ea0ac413d815f004e0314241402f8806103c0dd8372804f0e8c144839e802f0b1400b40198032060c0468013004e00bc04e815f0b5a0032017c0130032009c0178133003900be0c1808d0b5a00cc0af801101dd009e00c8183002600bc04680270b9202ec13980330b7e05441e640278306009c1e440878296) (ReplayFast.packedGroup 3 0x16a2002c02301e200042df80ef001a03ac002400b800e00042df800b002a002405d80a7004600440c3805101a2012c007401581ca029400480e0801716fc00482070006004403c80ba8013002406380070186007c060800b001f09cc062400b845e033c055827b052a010414d824f016a03bc03e85a48013001c00480f501b6038c00280030bda039400580f7040e038c06080310b82005413980370131002e071800b0511002600480070be20274007808b0005002e13682d88013001c004800b0005003e003800b840e0002004c04300120b441348526801315cc04e80fb0025001e058804f01b2002400380270286)) (q (ReplayFast.packedGroup 1 0x41038003047e16fc0058009019202ec05380890022038407c85a9030e02ac1398269001a02b416a800500fa07ec0e0400581da0014009400d80b6) (ReplayFast.packedGroup 0 0xe))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11119 : (runProg 5 (evenMask 217) (s11119,get4 s11119 0) p11119).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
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
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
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
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  intro h14 h24 h32 h38 h64 h76 h80 h92 h96 h102 h103 h108
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u75 := (R u92 (R u80 (R u76 Z597 76) 80) 92)
  have u74 := (R u92 (R u80 (R u76 Z603 76) 80) 92)
  have u68 := (R u92 (R u80 (R u76 Z608 76) 80) 92)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u79 := (R u96 (R u80 (R u76 Z809 76) 80) 96)
  have u72 := (R u96 (R u80 (R u76 Z820 76) 80) 96)
  have u112 := (R u96 (R u80 (R u76 Z822 76) 80) 96)
  have u28 := (R u92 Z1413 92)
  have u91 := (R u96 (R u92 (R u76 Z1445 76) 92) 96)
  have u90 := (R u96 (R u92 (R u76 Z1451 76) 92) 96)
  have u84 := (R u96 (R u92 (R u76 Z1456 76) 92) 96)
  have u124 := (R u96 (R u92 (R u76 Z1458 76) 92) 96)
  have u29 := Z1466
  have u93 := Z1467
  have u95 := (R u96 (R u92 (R u80 Z1638 80) 92) 96)
  have u94 := (R u96 (R u92 (R u80 Z1644 80) 92) 96)
  have u88 := (R u96 (R u92 (R u80 Z1649 80) 92) 96)
  have u128 := (R u96 (R u92 (R u80 Z1651 80) 92) 96)
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u45 (R u38 (R u14 Z2338 14) 38) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R (R (R (R Z6489 u24 24) u64 64) u88 88) u128 128)
  have u77 := (R (R (R (R Z6490 u24 24) u64 64) u88 88) u128 128)
  have u61 := (R (R (R (R Z6491 u24 24) u64 64) u88 88) u128 128)
  have u125 := (R (R (R (R Z6492 u24 24) u64 64) u88 88) u128 128)
  have u4 := (R (R (R (R (R Z6828 u24 24) u64 64) u68 68) u88 88) u128 128)
  have u10 := (R (R (R (R (R Z7237 u24 24) u64 64) u74 74) u88 88) u128 128)
  have u11 := (R (R (R (R (R Z7342 u24 24) u64 64) u75 75) u88 88) u128 128)
  have u44 := (R (R (R (R (R Z7672 u24 24) u64 64) u88 88) u108 108) u128 128)
  have u2 := (R u10 (R u4 (R u1 Z37 1) 4) 10)
  have u3 := (R u11 (R u4 (R u1 Z90 1) 4) 11)
  have u9 := (R u11 (R u10 (R u1 Z408 1) 10) 11)
  have good : Claims4 f s11119 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),(R u103 Z2832 103),(R (R Z5207 u79 79) u84 84),(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9)⟩,⟨(R u93 Z1070 93),Z3462,(R (R Z5438 u90 90) u112 112),(R u93 Z1070 93)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z4048 u72 72),(R Z5781 u112 112),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u45 Z2385 45),(R (R (R Z4779 u72 72) u79 79) u112 112),(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨(R u65 Z126 65),Z2959,(R (R (R Z5244 u79 79) u90 90) u124 124),(R u65 Z126 65)⟩,⟨(R Z1172 u24 24),Z3596,(R (R Z5518 u90 90) u124 124),(R Z1172 u24 24)⟩,⟨(R u103 Z2029 103),(R Z4360 u124 124),(R Z5869 u124 124),(R u103 Z2029 103)⟩,⟨(R u113 Z2521 113),(R Z4811 u72 72),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z302,(R (R (R Z3181 u46 46) u61 61) u64 64),(R (R Z5300 u79 79) u124 124),Z302⟩,⟨(R u29 (R u14 Z1506 14) 29),Z3830,(R Z5579 u112 112),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R Z2183 u108 108),(R Z4512 u91 91),(R (R (R (R Z7117 u24 24) u64 64) u88 88) u128 128),(R Z2183 u108 108)⟩,⟨(R u113 Z2616 113),(R (R Z4843 u72 72) u91 91),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z883,Z3320,(R (R Z5335 u84 84) u112 112),Z883⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z3983 u72 72) u79 79),(R (R Z5640 u90 90) u124 124),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u44 Z2253 44),Z4692,Z7733,(R u44 Z2253 44)⟩,⟨Z2764,(R Z4893 u72 72),Z2764,Z2764⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z2864 u24 24) u64 64),(R (R Z5217 u79 79) u112 112),(R u65 Z23 65)⟩,⟨(R Z1117 u24 24),Z3527,(R (R Z5449 u91 91) u112 112),(R Z1117 u24 24)⟩,⟨(R (R u38 Z1946 38) u46 46),(R Z4231 u79 79),(R Z5855 u112 112),(R (R u38 Z1946 38) u46 46)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z4783 u72 72) u79 79),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z2996 u90 90) u124 124),(R (R (R Z5255 u79 79) u91 91) u124 124),(R u65 Z221 65)⟩,⟨(R (R Z1199 u88 88) u95 95),Z3733,(R (R Z5529 u91 91) u124 124),(R (R Z1199 u88 88) u95 95)⟩,⟨(R u38 Z2045 38),(R Z4401 u112 112),(R (R Z6947 u24 24) u88 88),(R u38 Z2045 38)⟩,⟨(R u113 Z2552 113),(R Z4820 u72 72),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u4 Z360 4),(R (R (R Z3208 u94 94) u125 125) u128 128),(R (R (R Z5304 u79 79) u112 112) u124 124),(R u4 Z360 4)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z3874,(R Z5584 u124 124),(R u29 (R u14 Z1510 14) 29)⟩,⟨Z2189,Z4576,(R (R Z7510 u24 24) u88 88),Z2189⟩,⟨Z2660,(R Z4864 u72 72),Z2660,Z2660⟩⟩,⟨⟨(R (R Z933 u84 84) u90 90),Z3337,(R (R (R Z5358 u84 84) u91 91) u112 112),(R (R Z933 u84 84) u90 90)⟩,⟨(R u103 Z1796 103),(R Z4012 u72 72),(R (R (R Z5644 u90 90) u112 112) u124 124),(R u103 Z1796 103)⟩,⟨(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61),(R Z4707 u112 112),(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61),(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61)⟩,⟨Z2778,(R (R Z4897 u72 72) u112 112),Z2778,Z2778⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z2872,(R (R Z5222 u79 79) u90 90),(R u65 Z27 65)⟩,⟨(R (R Z1142 u88 88) u94 94),Z3566,Z5497,(R (R Z1142 u88 88) u94 94)⟩,⟨(R u103 Z2010 103),(R Z4247 u79 79),(R Z5860 u124 124),(R u103 Z2010 103)⟩,⟨(R u113 Z2506 113),(R (R (R Z4796 u72 72) u84 84) u124 124),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u38 (R u14 Z262 14) 38),Z3009,(R Z5275 u79 79),(R u38 (R u14 Z262 14) 38)⟩,⟨(R u11 Z1374 11),Z3758,(R Z5569 u124 124),(R u11 Z1374 11)⟩,⟨Z2050,(R (R Z4451 u90 90) u112 112),(R (R Z6980 u24 24) u88 88),Z2050⟩,⟨(R u113 Z2557 113),(R Z4824 u72 72),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u11 Z531 11),(R (R Z3234 u61 61) u64 64),(R Z5308 u79 79),(R u11 Z531 11)⟩,⟨(R u29 Z1567 29),Z3878,(R (R (R Z5593 u90 90) u91 91) u112 112),(R u29 Z1567 29)⟩,⟨(R (R Z2238 u75 75) u108 108),(R Z4655 u112 112),(R (R Z7572 u24 24) u88 88),(R (R Z2238 u75 75) u108 108)⟩,⟨(R (R Z2680 u84 84) u124 124),(R (R Z4884 u72 72) u112 112),(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨(R (R Z986 u84 84) u91 91),Z3424,(R (R Z5408 u84 84) u112 112),(R (R Z986 u84 84) u91 91)⟩,⟨(R u44 (R u4 Z1827 4) 44),(R (R Z4030 u72 72) u112 112),(R (R Z5650 u90 90) u124 124),(R u44 (R u4 Z1827 4) 44)⟩,⟨(R u109 Z2318 109),(R (R (R Z4768 u72 72) u79 79) u84 84),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u103 Z2816 103),(R (R Z4902 u72 72) u124 124),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u113 Z2921 113),(R (R Z5237 u79 79) u90 90),(R u65 Z34 65)⟩,⟨Z1161,Z3575,(R Z5502 u112 112),Z1161⟩,⟨(R u103 Z2025 103),(R (R Z4293 u84 84) u112 112),(R Z5865 u112 112),(R u103 Z2025 103)⟩,⟨(R u113 Z2512 113),(R Z4807 u72 72),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u102 102),(R (R Z3047 u91 91) u124 124),(R (R Z5295 u79 79) u124 124),(R (R (R Z297 u72 72) u78 78) u102 102)⟩,⟨(R u29 Z1477 29),Z3763,Z5575,(R u29 Z1477 29)⟩,⟨(R u109 Z2121 109),(R Z4492 u91 91),(R (R Z7083 u24 24) u88 88),(R u109 Z2121 109)⟩,⟨(R u113 Z2605 113),(R (R (R Z4833 u72 72) u90 90) u112 112),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z3260 u95 95) u125 125) u128 128),(R Z5312 u79 79),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z3882,(R Z5615 u90 90),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u44 Z2243 44),Z4680,(R (R (R (R Z7666 u24 24) u64 64) u88 88) u128 128),(R u44 Z2243 44)⟩,⟨Z2749,(R (R Z4889 u72 72) u112 112),Z2749,Z2749⟩⟩,⟨⟨(R u4 Z1005 4),Z3455,(R Z5418 u90 90),(R u4 Z1005 4)⟩,⟨(R (R Z1866 u68 68) u108 108),(R (R Z4039 u72 72) u124 124),(R (R (R Z5699 u91 91) u112 112) u124 124),(R (R Z1866 u68 68) u108 108)⟩,⟨(R u109 Z2361 109),(R (R (R Z4772 u72 72) u79 79) u91 91),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z2822,(R (R (R Z5203 u79 79) u84 84) u112 112),Z2822,Z2822⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u103 Z2833 103),(R (R Z5209 u79 79) u90 90),(R u65 Z19 65)⟩,⟨(R u93 Z1076 93),Z3464,(R (R Z5440 u90 90) u124 124),(R u93 Z1076 93)⟩,⟨(R u38 Z1940 38),(R Z4200 u79 79),(R Z5847 u124 124),(R u38 Z1940 38)⟩,⟨(R u45 Z2386 45),(R (R Z4780 u72 72) u79 79),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u65 Z130 65),Z2978,(R (R Z5245 u79 79) u90 90),(R u65 Z130 65)⟩,⟨(R (R Z1195 u88 88) u95 95),Z3620,(R Z5519 u90 90),(R (R Z1195 u88 88) u95 95)⟩,⟨Z2030,Z4367,(R Z5870 u124 124),Z2030⟩,⟨(R u113 Z2549 113),(R Z4812 u72 72),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z308,(R (R (R Z3182 u46 46) u61 61) u64 64),(R Z5301 u79 79),Z308⟩,⟨(R u29 Z1507 29),Z3860,(R Z5580 u112 112),(R u29 Z1507 29)⟩,⟨(R (R Z2184 u74 74) u108 108),Z4564,(R (R Z7489 u24 24) u88 88),(R (R Z2184 u74 74) u108 108)⟩,⟨(R u113 Z2617 113),(R (R (R Z4844 u72 72) u91 91) u112 112),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z894,Z3331,(R (R Z5337 u84 84) u124 124),Z894⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z3984 u72 72) u79 79),(R Z5641 u90 90),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u44 Z2254 44),(R (R Z4699 u112 112) u124 124),(R (R Z7740 u64 64) u128 128),(R u44 Z2254 44)⟩,⟨Z2771,(R (R Z4894 u72 72) u112 112),Z2771,Z2771⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z2865 u24 24) u64 64),(R Z5218 u79 79),(R u65 Z24 65)⟩,⟨(R Z1119 u24 24),Z3531,(R Z5489 u112 112),(R Z1119 u24 24)⟩,⟨(R (R u38 Z1948 38) u46 46),(R (R Z4235 u79 79) u112 112),(R Z5856 u112 112),(R (R u38 Z1948 38) u46 46)⟩,⟨(R u109 Z2420 109),(R (R Z4789 u72 72) u84 84),(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R u65 Z232 65),Z2999,(R Z5270 u79 79),(R u65 Z232 65)⟩,⟨(R u29 Z1255 29),Z3735,(R Z5546 u112 112),(R u29 Z1255 29)⟩,⟨(R u38 Z2046 38),Z4408,(R (R Z6958 u64 64) u128 128),(R u38 Z2046 38)⟩,⟨(R u113 Z2553 113),(R (R Z4821 u72 72) u112 112),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u4 Z366 4),(R (R Z3209 u94 94) u125 125),(R (R Z5305 u79 79) u112 112),(R u4 Z366 4)⟩,⟨(R u29 Z1564 29),Z3875,(R Z5585 u124 124),(R u29 Z1564 29)⟩,⟨(R u44 (R u11 Z2199 11) 44),Z4588,(R (R (R (R Z7511 u24 24) u64 64) u88 88) u128 128),(R u44 (R u11 Z2199 11) 44)⟩,⟨(R (R Z2676 u84 84) u124 124),(R (R Z4865 u72 72) u124 124),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨Z936,Z3341,(R (R Z5398 u84 84) u112 112),Z936⟩,⟨(R u103 Z1808 103),(R Z4023 u72 72),(R (R Z5645 u90 90) u112 112),(R u103 Z1808 103)⟩,⟨(R u109 Z2313 109),Z4719,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z2781 u102 102),(R (R Z4898 u72 72) u124 124),(R Z2781 u102 102),(R Z2781 u102 102)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z2888 u88 88) u128 128),(R (R Z5230 u79 79) u112 112),(R u65 Z28 65)⟩,⟨(R (R Z1143 u88 88) u94 94),Z3569,(R Z5499 u112 112),(R (R Z1143 u88 88) u94 94)⟩,⟨(R u103 Z2013 103),(R Z4248 u79 79),Z5862,(R u103 Z2013 103)⟩,⟨(R u113 Z2507 113),(R (R Z4800 u72 72) u90 90),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u38 Z263 38),Z3018,(R Z5276 u79 79),(R u38 Z263 38)⟩,⟨(R u11 Z1376 11),Z3759,(R Z5572 u112 112),(R u11 Z1376 11)⟩,⟨(R u103 Z2062 103),(R (R Z4452 u90 90) u112 112),(R (R (R (R Z6981 u24 24) u64 64) u88 88) u128 128),(R u103 Z2062 103)⟩,⟨(R u113 Z2558 113),(R Z4825 u72 72),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R (R u11 (R (R Z536 u3 3) u9 9) 11) u12 12),(R (R Z3235 u61 61) u64 64),(R Z5309 u79 79),(R (R u11 (R (R Z536 u3 3) u9 9) 11) u12 12)⟩,⟨(R u29 Z1568 29),Z3879,(R (R Z5594 u90 90) u91 91),(R u29 Z1568 29)⟩,⟨(R (R Z2239 u75 75) u108 108),(R Z4656 u112 112),(R (R (R (R Z7577 u24 24) u64 64) u88 88) u128 128),(R (R Z2239 u75 75) u108 108)⟩,⟨(R u113 Z2708 113),(R Z4885 u72 72),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z988 u91 91),Z3451,(R (R (R Z5409 u84 84) u112 112) u124 124),(R Z988 u91 91)⟩,⟨(R u44 Z1832 44),(R (R Z4031 u72 72) u112 112),(R (R Z5688 u91 91) u112 112),(R u44 Z1832 44)⟩,⟨(R u109 Z2319 109),(R (R Z4769 u72 72) u79 79),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2818,(R (R Z5194 u79 79) u84 84),Z2818,Z2818⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u113 Z2934 113),(R (R Z5240 u79 79) u90 90),(R u65 Z67 65)⟩,⟨Z1164,Z3589,(R Z5514 u90 90),Z1164⟩,⟨(R u103 Z2026 103),(R (R Z4295 u84 84) u112 112),(R (R Z5866 u112 112) u124 124),(R u103 Z2026 103)⟩,⟨(R u113 Z2513 113),(R (R Z4808 u72 72) u112 112),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R (R Z3049 u91 91) u124 124),(R Z5297 u79 79),(R (R Z298 u78 78) u102 102)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z3826,Z5576,(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u109 Z2122 109),(R (R Z4493 u91 91) u112 112),(R (R Z7095 u24 24) u88 88),(R u109 Z2122 109)⟩,⟨(R u113 Z2612 113),(R (R (R Z4835 u72 72) u90 90) u124 124),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z3261 u95 95) u125 125) u128 128),(R (R Z5322 u84 84) u112 112),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z3883,(R Z5616 u90 90),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u44 Z2245 44),(R Z4683 u124 124),(R (R (R (R Z7677 u24 24) u64 64) u88 88) u128 128),(R u44 Z2245 44)⟩,⟨(R u38 Z2750 38),(R Z4890 u72 72),(R u38 Z2750 38),(R u38 Z2750 38)⟩⟩,⟨⟨(R (R Z1011 u24 24) u28 28),Z3456,(R Z5426 u112 112),(R (R Z1011 u24 24) u28 28)⟩,⟨(R (R Z1868 u68 68) u108 108),(R (R Z4040 u72 72) u124 124),(R (R Z5700 u91 91) u112 112),(R (R Z1868 u68 68) u108 108)⟩,⟨(R (R (R Z2381 u78 78) u102 102) u112 112),(R (R Z4774 u72 72) u79 79),(R (R (R Z2381 u78 78) u102 102) u112 112),(R (R (R Z2381 u78 78) u102 102) u112 112)⟩,⟨(R u103 Z2823 103),(R (R Z5204 u79 79) u84 84),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z2835,(R Z5215 u79 79),(R u65 Z20 65)⟩,⟨(R u93 Z1077 93),Z3465,(R Z5441 u90 90),(R u93 Z1077 93)⟩,⟨(R u38 Z1943 38),(R Z4216 u79 79),(R Z5853 u112 112),(R u38 Z1943 38)⟩,⟨(R u45 Z2394 45),(R (R (R Z4781 u72 72) u79 79) u124 124),(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨(R u4 Z160 4),Z2989,(R (R Z5246 u79 79) u90 90),(R u4 Z160 4)⟩,⟨(R (R Z1196 u88 88) u95 95),Z3675,(R Z5520 u90 90),(R (R Z1196 u88 88) u95 95)⟩,⟨(R u38 Z2041 38),Z4368,(R Z5872 u124 124),(R u38 Z2041 38)⟩,⟨(R u113 Z2550 113),(R (R Z4813 u72 72) u90 90),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R (R (R Z3206 u94 94) u125 125) u128 128),(R Z5302 u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z3861,Z5582,(R u29 (R u14 Z1508 14) 29)⟩,⟨(R (R Z2186 u74 74) u108 108),Z4568,(R (R Z7504 u24 24) u88 88),(R (R Z2186 u74 74) u108 108)⟩,⟨Z2646,(R (R (R Z4846 u72 72) u91 91) u124 124),Z2646,Z2646⟩⟩,⟨⟨(R (R Z930 u84 84) u90 90),Z3333,(R Z5339 u84 84),(R (R Z930 u84 84) u90 90)⟩,⟨Z1754,(R Z3992 u72 72),(R Z5642 u90 90),Z1754⟩,⟨(R u44 Z2259 44),(R Z4703 u112 112),(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z2773,(R (R (R Z4895 u72 72) u112 112) u124 124),Z2773,Z2773⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z2866 u24 24) u64 64),(R Z5220 u79 79),(R u65 Z25 65)⟩,⟨Z1127,Z3536,(R Z5494 u112 112),Z1127⟩,⟨(R (R u38 Z1949 38) u46 46),(R Z4239 u79 79),(R Z5857 u124 124),(R (R u38 Z1949 38) u46 46)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R (R Z4792 u72 72) u84 84),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨Z247,Z3005,(R Z5273 u79 79),Z247⟩,⟨(R (R Z1304 u90 90) u91 91),Z3739,Z5566,(R (R Z1304 u90 90) u91 91)⟩,⟨Z2047,Z4416,(R (R Z6959 u24 24) u88 88),Z2047⟩,⟨(R u113 Z2554 113),(R Z4822 u72 72),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3211,(R (R Z5306 u79 79) u112 112),(R (R Z377 u16 16) u24 24)⟩,⟨(R u29 Z1565 29),Z3876,Z5586,(R u29 Z1565 29)⟩,⟨(R Z2236 u108 108),Z4651,(R (R Z7556 u64 64) u128 128),(R Z2236 u108 108)⟩,⟨(R (R Z2678 u84 84) u124 124),(R Z4867 u72 72),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z941,Z3393,(R Z5399 u84 84),Z941⟩,⟨(R u103 Z1809 103),(R Z4024 u72 72),(R (R Z5646 u90 90) u112 112),(R u103 Z1809 103)⟩,⟨(R u109 Z2314 109),(R Z4728 u124 124),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2787,(R Z4899 u72 72),Z2787,Z2787⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z2890 u88 88) u128 128),(R (R Z5232 u79 79) u124 124),(R u65 Z29 65)⟩,⟨(R (R Z1145 u88 88) u94 94),Z3572,(R (R Z5500 u112 112) u124 124),(R (R Z1145 u88 88) u94 94)⟩,⟨(R u103 Z2022 103),(R Z4251 u79 79),(R (R Z5863 u112 112) u124 124),(R u103 Z2022 103)⟩,⟨(R u113 Z2508 113),(R Z4803 u72 72),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u38 (R u14 Z267 14) 38),Z3037,(R Z5292 u79 79),(R u38 (R u14 Z267 14) 38)⟩,⟨(R Z1382 u28 28),Z3761,Z5573,(R Z1382 u28 28)⟩,⟨(R (R (R Z2082 u72 72) u102 102) u112 112),(R Z4463 u90 90),(R (R Z7008 u64 64) u128 128),(R (R (R Z2082 u72 72) u102 102) u112 112)⟩,⟨(R u113 Z2602 113),(R (R Z4828 u72 72) u90 90),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),(R Z3237 u61 61),(R (R Z5310 u79 79) u124 124),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46)⟩,⟨(R u29 Z1569 29),Z3880,(R (R Z5597 u90 90) u91 91),(R u29 Z1569 29)⟩,⟨(R (R Z2240 u75 75) u108 108),(R Z4663 u124 124),(R (R Z7644 u24 24) u88 88),(R (R Z2240 u75 75) u108 108)⟩,⟨Z2734,(R (R Z4886 u72 72) u124 124),Z2734,Z2734⟩⟩,⟨⟨(R u4 Z992 4),Z3452,(R (R Z5410 u84 84) u112 112),(R u4 Z992 4)⟩,⟨(R u44 (R u4 Z1833 4) 44),(R (R Z4032 u72 72) u112 112),(R (R Z5693 u91 91) u112 112),(R u44 (R u4 Z1833 4) 44)⟩,⟨(R u109 Z2322 109),(R (R Z4770 u72 72) u79 79),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u103 Z2819 103),(R (R Z5198 u79 79) u84 84),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u113 Z2939 113),(R (R (R Z5242 u79 79) u90 90) u112 112),(R u65 Z68 65)⟩,⟨Z1167,Z3591,(R Z5515 u90 90),Z1167⟩,⟨(R u103 Z2027 103),(R Z4324 u91 91),(R (R Z5867 u112 112) u124 124),(R u103 Z2027 103)⟩,⟨(R u113 Z2516 113),(R Z4809 u72 72),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u102 102),(R (R Z3074 u28 28) u64 64),(R (R Z5298 u79 79) u112 112),(R (R (R Z299 u72 72) u78 78) u102 102)⟩,⟨(R (R (R (R u93 (R Z1499 u77 77) 93) u94 94) u95 95) u125 125),Z3827,(R Z5577 u112 112),(R (R (R (R u93 (R Z1499 u77 77) 93) u94 94) u95 95) u125 125)⟩,⟨Z2136,(R (R Z4503 u91 91) u124 124),(R (R Z7110 u24 24) u88 88),Z2136⟩,⟨(R u113 Z2613 113),(R (R Z4836 u72 72) u90 90),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z3263 u95 95) u125 125),(R Z5330 u84 84),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z3885,(R (R Z5635 u90 90) u124 124),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u44 Z2247 44),(R Z4684 u124 124),(R (R (R (R Z7684 u24 24) u64 64) u88 88) u128 128),(R u44 Z2247 44)⟩,⟨(R u38 Z2754 38),(R (R Z4891 u72 72) u124 124),(R u38 Z2754 38),(R u38 Z2754 38)⟩⟩,⟨⟨Z1042,Z3458,(R Z5436 u90 90),Z1042⟩,⟨(R (R Z1869 u68 68) u108 108),(R Z4043 u72 72),(R (R Z5701 u91 91) u112 112),(R (R Z1869 u68 68) u108 108)⟩,⟨Z2382,(R (R Z4777 u72 72) u79 79),Z2382,Z2382⟩,⟨(R u103 Z2827 103),(R (R (R Z5205 u79 79) u84 84) u124 124),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2840,(R Z5216 u79 79),(R u65 Z21 65)⟩,⟨(R Z1116 u24 24),Z3512,(R Z5442 u90 90),(R Z1116 u24 24)⟩,⟨(R (R u38 Z1945 38) u46 46),(R Z4227 u79 79),(R (R Z5854 u112 112) u124 124),(R (R u38 Z1945 38) u46 46)⟩,⟨(R u45 Z2398 45),(R (R Z4782 u72 72) u79 79),(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z2994 u90 90) u124 124),(R (R (R Z5253 u79 79) u91 91) u112 112),(R u1 Z195 1)⟩,⟨(R (R Z1198 u88 88) u95 95),Z3677,(R (R Z5527 u91 91) u112 112),(R (R Z1198 u88 88) u95 95)⟩,⟨(R u38 Z2044 38),Z4384,(R (R Z6889 u24 24) u88 88),(R u38 Z2044 38)⟩,⟨(R u113 Z2551 113),(R Z4819 u72 72),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u4 Z354 4),(R (R (R Z3207 u94 94) u125 125) u128 128),(R (R Z5303 u79 79) u112 112),(R u4 Z354 4)⟩,⟨(R u29 Z1509 29),Z3873,Z5583,(R u29 Z1509 29)⟩,⟨(R (R Z2188 u74 74) u108 108),(R Z4572 u112 112),(R (R Z7506 u24 24) u88 88),(R (R Z2188 u74 74) u108 108)⟩,⟨Z2647,(R Z4861 u72 72),Z2647,Z2647⟩⟩,⟨⟨(R (R Z931 u84 84) u90 90),Z3335,(R (R (R Z5347 u84 84) u90 90) u112 112),(R (R Z931 u84 84) u90 90)⟩,⟨(R Z1763 u102 102),(R Z3996 u72 72),(R (R Z5643 u90 90) u112 112),(R Z1763 u102 102)⟩,⟨(R u45 Z2303 45),(R Z4704 u112 112),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2775,(R (R Z4896 u72 72) u112 112),Z2775,Z2775⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z2867,(R Z5221 u79 79),(R u65 Z26 65)⟩,⟨Z1128,Z3538,(R Z5496 u124 124),Z1128⟩,⟨(R u103 Z2009 103),(R (R Z4243 u79 79) u124 124),Z5858,(R u103 Z2009 103)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z4794 u72 72) u84 84) u112 112),(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩⟩,⟨⟨(R u14 Z261 14),Z3006,(R (R Z5274 u79 79) u124 124),(R u14 Z261 14)⟩,⟨(R Z1329 u28 28),Z3741,(R Z5567 u112 112),(R Z1329 u28 28)⟩,⟨Z2048,Z4420,(R (R Z6974 u24 24) u88 88),Z2048⟩,⟨(R u113 Z2555 113),(R (R Z4823 u72 72) u124 124),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u14 (R u10 Z478 10) 14),(R (R Z3233 u61 61) u64 64),(R (R Z5307 u79 79) u124 124),(R u14 (R u10 Z478 10) 14)⟩,⟨(R u29 Z1566 29),Z3877,(R (R Z5592 u90 90) u91 91),(R u29 Z1566 29)⟩,⟨(R (R Z2237 u75 75) u108 108),Z4652,(R (R Z7570 u24 24) u88 88),(R (R Z2237 u75 75) u108 108)⟩,⟨(R (R Z2679 u84 84) u124 124),(R Z4883 u72 72),(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨(R (R Z984 u84 84) u91 91),Z3395,(R (R Z5403 u84 84) u112 112),(R (R Z984 u84 84) u91 91)⟩,⟨(R u44 Z1820 44),(R Z4028 u72 72),(R (R Z5647 u90 90) u124 124),(R u44 Z1820 44)⟩,⟨(R u109 Z2315 109),Z4732,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2796,(R (R Z4901 u72 72) u124 124),Z2796,Z2796⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z2891 u88 88) u128 128),(R (R (R Z5235 u79 79) u90 90) u91 91),(R u65 Z30 65)⟩,⟨(R (R Z1147 u88 88) u94 94),Z3574,(R Z5501 u112 112),(R (R Z1147 u88 88) u94 94)⟩,⟨(R u103 Z2024 103),(R Z4252 u79 79),(R Z5864 u112 112),(R u103 Z2024 103)⟩,⟨(R u113 Z2509 113),(R Z4806 u72 72),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),Z3042,(R Z5294 u79 79),(R (R (R Z295 u72 72) u78 78) u102 102)⟩,⟨(R u29 Z1468 29),Z3762,(R Z5574 u124 124),(R u29 Z1468 29)⟩,⟨(R u109 Z2110 109),(R Z4491 u91 91),(R (R Z7015 u64 64) u128 128),(R u109 Z2110 109)⟩,⟨(R u113 Z2603 113),(R (R Z4832 u72 72) u90 90),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R (R (R Z3259 u95 95) u125 125) u128 128),(R (R Z5311 u79 79) u124 124),(R (R Z748 u13 13) u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z3881,(R (R Z5612 u90 90) u112 112),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2241 u75 75),(R Z4675 u112 112),(R (R Z7661 u24 24) u88 88),(R Z2241 u75 75)⟩,⟨(R u38 Z2748 38),(R Z4888 u72 72),(R u38 Z2748 38),(R u38 Z2748 38)⟩⟩,⟨⟨(R u4 Z999 4),Z3454,(R (R Z5411 u84 84) u112 112),(R u4 Z999 4)⟩,⟨(R u44 (R u4 Z1836 4) 44),(R Z4036 u72 72),(R Z5696 u91 91),(R u44 (R u4 Z1836 4) 44)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R (R Z4771 u72 72) u79 79) u90 90),(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R u109 (R Z2328 u77 77) 109) u125 125)⟩,⟨(R u103 Z2821 103),(R (R Z5201 u79 79) u84 84),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z2946,(R (R Z5243 u79 79) u90 90),(R u65 Z71 65)⟩,⟨(R Z1169 u24 24),Z3595,(R (R Z5516 u90 90) u112 112),(R Z1169 u24 24)⟩,⟨(R u103 Z2028 103),Z4332,(R Z5868 u112 112),(R u103 Z2028 103)⟩,⟨(R u113 Z2518 113),(R (R Z4810 u72 72) u124 124),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z300,Z3158,(R Z5299 u79 79),Z300⟩,⟨(R u29 Z1505 29),Z3829,(R (R Z5578 u112 112) u124 124),(R u29 Z1505 29)⟩,⟨(R u44 (R u10 Z2152 10) 44),(R (R Z4504 u91 91) u124 124),(R (R Z7112 u24 24) u88 88),(R u44 (R u10 Z2152 10) 44)⟩,⟨(R u113 Z2614 113),(R (R Z4839 u72 72) u91 91),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z3319,(R Z5333 u84 84),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z3886,(R (R Z5638 u90 90) u112 112),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u44 Z2248 44),Z4691,(R (R (R (R Z7686 u24 24) u64 64) u88 88) u128 128),(R u44 Z2248 44)⟩,⟨Z2762,(R Z4892 u72 72),Z2762,Z2762⟩⟩,⟨⟨(R u29 Z1044 29),Z3460,(R Z5437 u90 90),(R u29 Z1044 29)⟩,⟨Z1871,(R Z4044 u72 72),Z5773,Z1871⟩,⟨(R u45 Z2383 45),(R (R Z4778 u72 72) u79 79),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u103 Z2830 103),(R (R Z5206 u79 79) u84 84),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11119 ok11119)
