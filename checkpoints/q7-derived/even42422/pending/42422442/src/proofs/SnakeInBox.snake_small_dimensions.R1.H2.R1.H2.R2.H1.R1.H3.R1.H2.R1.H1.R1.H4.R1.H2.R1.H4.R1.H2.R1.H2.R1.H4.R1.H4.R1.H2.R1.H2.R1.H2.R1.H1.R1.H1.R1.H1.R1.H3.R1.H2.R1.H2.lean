import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s37293 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391797) (lf 1130522266879852612) (lf 57349)) (node (lf 121506572181645) (lf 139646433132579) (lf 140751984590928) (lf 121506572181645)) (node (lf 833265998702641304) (lf 7379517370382741323804) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1990887) (lf 105565330604086) (lf 1990887) (lf 1990887))) (node (node (lf 9740205143286557491204) (lf 3195245) (lf 1153012773199069192) (lf 9740205143286557491204)) (node (lf 8486322024707295297670) (lf 92368641425448) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1581121) (lf 9371756724247253647390) (lf 1581121) (lf 1581121)) (node (lf 1080992018976014504) (lf 1008923972597448790) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 9731956875) (lf 819744752580083736) (lf 101165136543766) (lf 9731956875)) (node (lf 846771849111306380) (lf 5829873772398985314328) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1826959) (lf 11274977320) (lf 1826959) (lf 1826959)) (node (lf 1990771) (lf 16845488142) (lf 1990771) (lf 1990771))) (node (node (lf 47832447049751) (lf 94568939421740) (lf 134154915053656) (lf 47832447049751)) (node (lf 134702859493557) (lf 1080947480969510936) (lf 134702859493557) (lf 134702859493557)) (node (lf 1827037) (lf 8264961095818015064110) (lf 1827037) (lf 1827037)) (node (lf 1157564758318907584) (lf 16845930564) (lf 1157564758318907584) (lf 1157564758318907584)))) (node (node (node (lf 1204359) (lf 3506497) (lf 138004682096720) (lf 1204359)) (node (lf 8191210140077751713934) (lf 17046683715) (lf 1153056759033544792) (lf 8191210140077751713934)) (node (lf 1564843) (lf 963856087936303132) (lf 1564843) (lf 1564843)) (node (lf 6778560549) (lf 139650191573046) (lf 6778560549) (lf 6778560549))) (node (node (lf 110511187435657) (lf 3277175) (lf 9003074032256896827400) (lf 110511187435657)) (node (lf 57728185999397) (lf 1008901983707070510) (lf 57728185999397) (lf 57728185999397)) (node (lf 11953940565910847266882) (lf 900806795214782494) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 132507057873069) (lf 1130481580922486792) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 79724123619464) (lf 774708756574732316) (lf 1153040261929697302) (lf 79724123619464)) (node (lf 131403384938639) (lf 6641584554839210524696) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327135043605) (lf 8855220876281263800364) (lf 64327135043605) (lf 64327135043605)) (node (lf 134706416615604) (lf 1098963530759962638) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 118209782210711) (lf 864790088797028387) (lf 9002758795676143108132) (lf 118209782210711)) (node (lf 31339772698647) (lf 1143997876692549656) (lf 31339772698647) (lf 31339772698647)) (node (lf 8389369885) (lf 8265105211006091182126) (lf 8389369885) (lf 8389369885)) (node (lf 3178761) (lf 2097179) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4630814725) (lf 3375445) (lf 1130537662458789992) (lf 4630814725)) (node (lf 88255274378863047984037892) (lf 1143997877900525592) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4094074909) (lf 6346436652957855711262) (lf 4094074909) (lf 4094074909)) (node (lf 7986864231) (lf 963875881695756352) (lf 7986864231) (lf 7986864231))) (node (node (lf 765696608578928779) (lf 3539327) (lf 7969822179145682452492) (lf 765696608578928779)) (node (lf 828755251310133384) (lf 1008906381753581622) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1646665) (lf 139648580960286) (lf 1646665) (lf 1646665)) (node (lf 16175194343) (lf 1130531058946473992) (lf 16175194343) (lf 16175194343))) (node (node (lf 1220629) (lf 864777994370547742) (lf 101166210285606) (lf 1220629)) (node (lf 7583834153) (lf 7084333434206809341976) (lf 7583834153) (lf 7583834153)) (node (lf 16577667287) (lf 100067101294636) (lf 16577667287) (lf 16577667287)) (node (lf 1144050111280365750) (lf 1044920335634071572) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 48929945329673) (lf 100066497560630) (lf 7969822193439333613606) (lf 48929945329673)) (node (lf 7010591510958326464662) (lf 7895963154052764991516) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 17114587351) (lf 864790090139303988) (lf 17114587351) (lf 17114587351)) (node (lf 3277077) (lf 1130537657895387172) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2617319431) (lf 3408225) (lf 9127460872) (lf 2617319431)) (node (lf 56628003282983) (lf 864777999537930270) (lf 56628003282983) (lf 56628003282983)) (node (lf 4228309039) (lf 94568603549726) (lf 4228309039) (lf 4228309039)) (node (lf 13282160193960349040712) (lf 1080981565829988436) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 9731940485) (lf 1179683) (lf 6051207677487115059220) (lf 9731940485)) (node (lf 8633859947400709554314) (lf 109960827469896) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15638012041) (lf 8264952085320225423400) (lf 15638012041) (lf 15638012041)) (node (lf 7584211053) (lf 1130494775330652172) (lf 7584211053) (lf 7584211053))) (node (node (lf 99516339626117) (lf 810740295393411107) (lf 17181376568) (lf 99516339626117)) (node (lf 1482805) (lf 810731504132325400) (lf 1482805) (lf 1482805)) (node (lf 48933972287513) (lf 11543412780) (lf 48933972287513) (lf 48933972287513)) (node (lf 14093884496544365527102) (lf 1130531059885998102) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 972878684850667668) (lf 12885450816) (lf 1044936275599687736) (lf 972878684850667668)) (node (lf 35737953443865) (lf 783712102706954268) (lf 35737953443865) (lf 35737953443865)) (node (lf 140752589668568) (lf 1144013269855010868) (lf 140752589668568) (lf 140752589668568)) (node (lf 3178789) (lf 1107976778201088038) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 286727) (lf 3424567) (lf 1071964473856475204) (lf 286727)) (node (lf 990895282651873420) (lf 14362001475) (lf 140753058463824) (lf 990895282651873420)) (node (lf 1007677) (lf 100066027552796) (lf 1007677) (lf 1007677)) (node (lf 1990819) (lf 12214501430) (lf 1990819) (lf 1990819))) (node (node (lf 9740205152083657170948) (lf 3211631) (lf 8707745983091911983112) (lf 9740205152083657170948)) (node (lf 22542605918217) (lf 819749699845537836) (lf 22542605918217) (lf 22542605918217)) (node (lf 141300197728441) (lf 819742001921966110) (lf 141300197728441) (lf 141300197728441)) (node (lf 15906726059) (lf 1144031961553010774) (lf 15906726059) (lf 15906726059))) (node (node (lf 96217938927759) (lf 900809545872900120) (lf 6125057705276382412822) (lf 96217938927759)) (node (lf 8707709974640019669132) (lf 702645110390882328) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1513271053890756680) (lf 9371909852132142661672) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 16577880275) (lf 1130504671069667342) (lf 16577880275) (lf 16577880275))) (node (node (lf 118207768879251) (lf 11543273516) (lf 134155988795496) (lf 118207768879251)) (node (lf 103915996881045) (lf 8265105198911463276568) (lf 103915996881045) (lf 103915996881045)) (node (lf 1827027) (lf 864786791604420654) (lf 1827027) (lf 1827027)) (node (lf 3187075) (lf 14496784472) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1335443) (lf 3195205) (lf 138005219033168) (lf 1335443)) (node (lf 352291) (lf 711652313672171544) (lf 1153056760107286632) (lf 352291)) (node (lf 1466523) (lf 85770229153820) (lf 1466523) (lf 1466523)) (node (lf 15638241445) (lf 109964048269376) (lf 15638241445) (lf 15638241445))) (node (node (lf 7379382255801213173892) (lf 3219847) (lf 91268860657676) (lf 7379382255801213173892)) (node (lf 7046766601) (lf 1144009972528431150) (lf 7046766601) (lf 7046766601)) (node (lf 15369576645) (lf 86869740781598) (lf 15369576645) (lf 15369576645)) (node (lf 16175177901) (lf 16845438984) (lf 16175177901) (lf 16175177901))) (node (node (lf 9731948680) (lf 963856087936163868) (lf 1153056754604359702) (lf 9731948680)) (node (lf 1071961176664260750) (lf 92369177608216) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1761367) (lf 7084360466799689891884) (lf 1761367) (lf 1761367)) (node (lf 69826975260727) (lf 140747891392526) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 7896026205551489900690) (lf 963869287243235380) (lf 8560172045895129923620) (lf 7896026205551489900690)) (node (lf 65424633159703) (lf 6715326497336932417564) (lf 65424633159703) (lf 65424633159703)) (node (lf 1826911) (lf 1008901982364893230) (lf 1826911) (lf 1826911)) (node (lf 3293449) (lf 1130494776941264932) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11074084997) (lf 3359063) (lf 1099009161364930670) (lf 11074084997)) (node (lf 125905692598437) (lf 783712106733486108) (lf 125905692598437) (lf 125905692598437)) (node (lf 8389107741) (lf 7379454321087469649950) (lf 8389107741) (lf 8389107741)) (node (lf 16040927463) (lf 9371954901322555981888) (lf 16040927463) (lf 16040927463))) (node (node (lf 9887652997285959254020) (lf 89620802043934) (lf 129751902421006) (lf 9887652997285959254020)) (node (lf 1044936279962468488) (lf 1144014370574942262) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 57730333745221) (lf 7084324435803647606824) (lf 57730333745221) (lf 57730333745221)) (node (lf 16175194287) (lf 1098963530357309448) (lf 16175194287) (lf 16175194287))) (node (node (lf 46731190542357) (lf 963857187447791646) (lf 129753513033766) (lf 46731190542357)) (node (lf 1466419) (lf 8264925054926368129048) (lf 1466419) (lf 1466419)) (node (lf 16577716439) (lf 864785692092792876) (lf 16577716439) (lf 16577716439)) (node (lf 9372058511608756486326) (lf 1130537656821645332) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 84122774184073) (lf 12215148598) (lf 1044926379995037734) (lf 84122774184073)) (node (lf 9076653869361651826838) (lf 756690507627036700) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 17114587295) (lf 105565196386356) (lf 17114587295) (lf 17114587295)) (node (lf 3326231) (lf 1130511269750145062) (lf 3326231) (lf 3326231)))) (node (node (node (lf 9597689991) (lf 3162467) (lf 130851011411976) (lf 9597689991)) (node (lf 88859811120682653817520134) (lf 1080950781652107294) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8523341871) (lf 7895990176750040891422) (lf 8523341871) (lf 8523341871)) (node (lf 13282160193960348811304) (lf 1080987063388209236) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 95118293049477) (lf 9664692291) (lf 9932767252) (lf 95118293049477)) (node (lf 7315234859) (lf 1179732) (lf 7315234859) (lf 7315234859)) (node (lf 128107668906121) (lf 9371756729744811786280) (lf 128107668906121) (lf 128107668906121)) (node (lf 62129722695761) (lf 137998105182220) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 810731505810817156) (lf 1008898681950502947) (lf 134153572876356) (lf 810731505810817156)) (node (lf 31339638464533) (lf 100065759117336) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311441666201) (lf 117659287601196) (lf 119311441666201) (lf 119311441666201)) (node (lf 9445881521099734106334) (lf 1098963531296833558) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1269787) (lf 109956800512067) (lf 8781623057767711047736) (lf 1269787)) (node (lf 101717107974313) (lf 783712105391308828) (lf 101717107974313) (lf 101717107974313)) (node (lf 827459) (lf 9371909858729212428340) (lf 827459) (lf 827459)) (node (lf 3309861) (lf 101165472284728) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 286739) (lf 3359035) (lf 1107993270875504708) (lf 286739)) (node (lf 10551960982613777399830) (lf 123153624596547) (lf 1099009158747635792) (lf 10551960982613777399830)) (node (lf 417835) (lf 864776895999770652) (lf 417835) (lf 417835)) (node (lf 7852597349) (lf 963870384137617462) (lf 7852597349) (lf 7852597349))) (node (node (lf 92919001325703) (lf 3342703) (lf 1107960283043332104) (lf 92919001325703)) (node (lf 7046766631) (lf 1008900884195442732) (lf 7046766631) (lf 7046766631)) (node (lf 140750441922748) (lf 7896071241543333707806) (lf 140750441922748) (lf 140750441922748)) (node (lf 68727060930667) (lf 139653010145376) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 10671480971) (lf 10939990040) (lf 9002749780780306956310) (lf 10671480971)) (node (lf 3154436111) (lf 85772107743256) (lf 3154436111) (lf 3154436111)) (node (lf 5839167571) (lf 9371954888128416448552) (lf 5839167571) (lf 5839167571)) (node (lf 2007157) (lf 137998239399950) (lf 2007157) (lf 2007157))) (node (node (lf 100615582834823) (lf 900815593925050414) (lf 135255768875116) (lf 100615582834823)) (node (lf 9002857885867424759972) (lf 8855446045267516456984) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1728667) (lf 109962840309806) (lf 1728667) (lf 1728667)) (node (lf 3318163) (lf 16846225512) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1409359877) (lf 3244363) (lf 1071975468972752984) (lf 1409359877)) (node (lf 1400995) (lf 810731505474502680) (lf 1400995) (lf 1400995)) (node (lf 2056347) (lf 9371909845535072895004) (lf 2056347) (lf 2056347)) (node (lf 16443547845) (lf 1008911876090396736) (lf 16443547845) (lf 16443547845))) (node (node (lf 7379454317793767399556) (lf 3441021) (lf 127552744914956) (lf 7379454317793767399556)) (node (lf 128104447402149) (lf 1008905282241953844) (lf 128104447402149) (lf 128104447402149)) (node (lf 1761481) (lf 9371909846634584522782) (lf 1761481) (lf 1761481)) (node (lf 69826572574767) (lf 1130494775062216712) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 3422724115) (lf 10469531676) (lf 11006509092) (lf 3422724115)) (node (lf 4362461229) (lf 7084324427007554584600) (lf 4362461229) (lf 4362461229)) (node (lf 12618104422856315822162) (lf 8264952087519248678956) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 13798700558169410289718) (lf 1130493676355878932) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 1253401) (lf 12080930868) (lf 8707908128071660404772) (lf 1253401)) (node (lf 101717107957927) (lf 7895918118056491204636) (lf 101717107957927) (lf 101717107957927)) (node (lf 8523604055) (lf 139649654702126) (lf 8523604055) (lf 8523604055)) (node (lf 3244301) (lf 972867689868099620) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13221601413) (lf 3539287) (lf 81372987424776) (lf 13221601413)) (node (lf 125906229502117) (lf 1080949682140479516) (lf 125906229502117) (lf 125906229502117)) (node (lf 12685058221) (lf 9371702681051725103134) (lf 12685058221) (lf 12685058221)) (node (lf 16577847527) (lf 139650862661696) (lf 16577847527) (lf 16577847527))) (node (node (lf 86321394720907) (lf 95668451541038) (lf 6125057700878335901710) (lf 86321394720907)) (node (lf 3020251147) (lf 1080969473349779520) (lf 3020251147) (lf 3020251147)) (node (lf 48933703852041) (lf 9371720700947792756776) (lf 48933703852041) (lf 48933703852041)) (node (lf 17114718439) (lf 140747891343368) (lf 17114718439) (lf 17114718439))) (node (node (lf 46732801187861) (lf 10603487262) (lf 17181229094) (lf 46732801187861)) (node (lf 92487031301390908245950482) (lf 9371729699350954491928) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 53332287348821) (lf 7896107278036934131756) (lf 53332287348821) (lf 53332287348821)) (node (lf 2056435) (lf 738675561106538518) (lf 2056435) (lf 2056435))) (node (node (lf 119307280507017) (lf 1144014371850010678) (lf 1153040263003439142) (lf 119307280507017)) (node (lf 31339772813353) (lf 6715389547731715719196) (lf 31339772813353) (lf 31339772813353)) (node (lf 1585320401457348696) (lf 7896107282434980642868) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3440925) (lf 1130522264866586662) (lf 3440925) (lf 3440925)))) (node (node (node (lf 10134610055) (lf 3309923) (lf 7969732104954111623176) (lf 10134610055)) (node (lf 127005338443943) (lf 774711504548495400) (lf 127005338443943) (lf 127005338443943)) (node (lf 12953575583) (lf 6715425577628246376478) (lf 12953575583) (lf 12953575583)) (node (lf 132506789388457) (lf 16107044948) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 6346382602072256233604) (lf 734173610880778264) (lf 134150351650836) (lf 6346382602072256233604)) (node (lf 7315234829) (lf 15033565280) (lf 7315234829) (lf 7315234829)) (node (lf 14832672909) (lf 819747499480105000) (lf 14832672909) (lf 14832672909)) (node (lf 132507192107241) (lf 1071941932861472780) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 17044108140563) (lf 92369916493864) (lf 15838576720) (lf 17044108140563)) (node (lf 93089501971846011145191444) (lf 7896071238244798824472) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 123159866687640) (lf 131952938975276) (lf 123159866687640) (lf 123159866687640)) (node (lf 9408965512754617893054) (lf 16845668388) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1302683) (lf 123151745450051) (lf 8781713129760258621496) (lf 1302683)) (node (lf 101717107875993) (lf 7379508363183486566428) (lf 101717107875993) (lf 101717107875993)) (node (lf 942147) (lf 131953475846196) (lf 942147) (lf 942147)) (node (lf 3227943) (lf 1130531062167699512) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1138821) (lf 3350935) (lf 127553751547984) (lf 1138821)) (node (lf 855771350710796430) (lf 131952335093872) (lf 8707908156658962727000) (lf 855771350710796430)) (node (lf 1548459) (lf 9371810766343270563868) (lf 1548459) (lf 1548459)) (node (lf 7315693637) (lf 9371954895824997842998) (lf 7315693637) (lf 7315693637))) (node (node (lf 110510650499205) (lf 3309941) (lf 8781695088973470040072) (lf 110510650499205)) (node (lf 3825541157) (lf 819750799357165614) (lf 3825541157) (lf 3825541157)) (node (lf 614467) (lf 864777998195752990) (lf 614467) (lf 614467)) (node (lf 68726792429613) (lf 17046683772) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 11745222791) (lf 1143997876691820568) (lf 140747555340310) (lf 11745222791)) (node (lf 96218744414351) (lf 8264852997332330070040) (lf 96218744414351) (lf 96218744414351)) (node (lf 133055269986450) (lf 1144006672785571880) (lf 133055269986450) (lf 133055269986450)) (node (lf 13724904574675183108148) (lf 1130531059349127182) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 118208171532435) (lf 11677491246) (lf 17181868148) (lf 118208171532435)) (node (lf 9002857885867424645268) (lf 1080947481775046680) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8389402717) (lf 1080959575597416494) (lf 8389402717) (lf 8389402717)) (node (lf 3416479) (lf 16846274670) (lf 3416479) (lf 3416479)))) (node (node (node (lf 2483134469) (lf 3211601) (lf 140751985139800) (lf 2483134469)) (node (lf 29140078338053) (lf 83572548075544) (lf 29140078338053) (lf 29140078338053)) (node (lf 4362575917) (lf 1080949680798302236) (lf 4362575917) (lf 4362575917)) (node (lf 1892455) (lf 1144019866924777536) (lf 1892455) (lf 1892455))) (node (node (lf 5033287691) (lf 3383707) (lf 135249326424076) (lf 5033287691)) (node (lf 101716168319113) (lf 1144013271063314484) (lf 101716168319113) (lf 101716168319113)) (node (lf 14430052487) (lf 9371954882630858309662) (lf 14430052487) (lf 14430052487)) (node (lf 13503584177088541540398) (lf 85221278613512) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 12013723795) (lf 774708756708950046) (lf 130852890460196) (lf 12013723795)) (node (lf 7583834159) (lf 94568200896536) (lf 7583834159) (lf 7583834159)) (node (lf 135804250415315) (lf 9371756731943835041836) (lf 135804250415315) (lf 135804250415315)) (node (lf 140204310323415) (lf 1130504671472320532) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 31337759301641) (lf 864791188308672547) (lf 9003074047650059616292) (lf 31337759301641)) (node (lf 135802102669463) (lf 711654511353249820) (lf 135802102669463) (lf 135802102669463)) (node (lf 1843423) (lf 100067638165556) (lf 1843423) (lf 1843423)) (node (lf 3244303) (lf 1130531060825522212) (lf 3244303) (lf 3244303)))) (node (node (node (lf 7231862348606289805445) (lf 3490139) (lf 90169080578056) (lf 7231862348606289805445)) (node (lf 8412526037914533249156) (lf 756691608480841758) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4362592311) (lf 7379472335485979164702) (lf 4362592311) (lf 4362592311)) (node (lf 16577781927) (lf 123158724870216) (lf 16577781927) (lf 16577781927))) (node (node (lf 10537246859) (lf 105564056191040) (lf 8781388847497343172622) (lf 10537246859)) (node (lf 15772000427) (lf 109960827142216) (lf 15772000427) (lf 15772000427)) (node (lf 15638012101) (lf 9371729708147047514152) (lf 15638012101) (lf 15638012101)) (node (lf 9372026984762366017710) (lf 10403020812) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 99516339626131) (lf 86869740642334) (lf 129754720993336) (lf 99516339626131)) (node (lf 12282388627) (lf 7896017195049270280216) (lf 12282388627) (lf 12282388627)) (node (lf 53332287348761) (lf 9371846803936382615596) (lf 53332287348761) (lf 53332287348761)) (node (lf 14020088513050675216444) (lf 1130511268676403222) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 119309428007061) (lf 963875879145463872) (lf 8781713119864653971494) (lf 119309428007061)) (node (lf 31339772715033) (lf 8855211860285916020764) (lf 31339772715033) (lf 31339772715033)) (node (lf 141302345490649) (lf 1008905279020630068) (lf 141302345490649) (lf 141302345490649)) (node (lf 3408159) (lf 1071947981182058534) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1237127) (lf 3211625) (lf 747672310303211528) (lf 1237127)) (node (lf 6715398561535624495238) (lf 900812294115098664) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 17114325175) (lf 7896017198347805163550) (lf 17114325175) (lf 17114325175)) (node (lf 1080992019110461608) (lf 17046683732) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 9961448981879698046982) (lf 783715955561054232) (lf 9002983966861419020308) (lf 9961448981879698046982)) (node (lf 130303739125901) (lf 1144046256412147824) (lf 130303739125901) (lf 130303739125901)) (node (lf 14765555852) (lf 7896107275837910876200) (lf 14765555852) (lf 14765555852)) (node (lf 132507124990184) (lf 1107970729880502284) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 30238650327059) (lf 819749701120606252) (lf 2097232) (lf 30238650327059)) (node (lf 101716973740197) (lf 864774699660869656) (lf 101716973740197) (lf 101716973740197)) (node (lf 778333) (lf 98967723868206) (lf 778333) (lf 778333)) (node (lf 141303419248833) (lf 16845832248) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 10478164998020038606868) (lf 1335380) (lf 1044942872669454404) (lf 10478164998020038606868)) (node (lf 106115288604825) (lf 8855247889082935050268) (lf 106115288604825) (lf 106115288604825)) (node (lf 1925349) (lf 139650057355316) (lf 1925349) (lf 1925349)) (node (lf 3211569) (lf 1130538758749208632) (lf 3211569) (lf 3211569)))))) (node (node (node (node (node (lf 90117) (lf 3424565) (lf 1044942876092203076) (lf 90117)) (node (lf 846763051944411276) (lf 139648916504660) (lf 1062977062656868432) (lf 846763051944411276)) (node (lf 864792845495894168) (lf 819740899725983772) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1892515) (lf 109963377180726) (lf 1892515) (lf 1892515))) (node (node (lf 9740205152082650513412) (lf 3244397) (lf 7231952413996934955016) (lf 9740205152082650513412)) (node (lf 1384489) (lf 1144006673993547816) (lf 1384489) (lf 1384489)) (node (lf 4362575929) (lf 819741999237611550) (lf 4362575929) (lf 4362575929)) (node (lf 7449976939) (lf 131955757547606) (lf 7449976939) (lf 7449976939))) (node (node (lf 87420906365063) (lf 819738699561877528) (lf 118757322850326) (lf 87420906365063)) (node (lf 1062952877763674276) (lf 6198808653873847435288) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1958031) (lf 92367298920488) (lf 1958031) (lf 1958031)) (node (lf 7986913395) (lf 738675560569667598) (lf 7986913395) (lf 7986913395))) (node (node (lf 84023517546404981246148614) (lf 1080958479508570156) (lf 135254426697816) (lf 84023517546404981246148614)) (node (lf 101716973625493) (lf 10201235480) (lf 101716973625493) (lf 101716973625493)) (node (lf 1810643) (lf 8855256906177794457646) (lf 1810643) (lf 1810643)) (node (lf 1157564758318907584) (lf 1269840) (lf 1157564758318907584) (lf 1157564758318907584)))) (node (node (node (lf 1335431) (lf 3522881) (lf 134150821412944) (lf 1335431)) (node (lf 1335331) (lf 139648916504700) (lf 8781713156148537688168) (lf 1335331)) (node (lf 1564827) (lf 1008892084881096732) (lf 1564827) (lf 1564827)) (node (lf 15906709733) (lf 1144014369366966326) (lf 15906709733) (lf 15906709733))) (node (node (lf 110512261177481) (lf 3342711) (lf 1153055654153191432) (lf 110512261177481)) (node (lf 57727112224777) (lf 1080959577745129518) (lf 57727112224777) (lf 57727112224777)) (node (lf 11953868501719538221060) (lf 963857187447930910) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 15906726061) (lf 698139315229851656) (lf 15906726061) (lf 15906726061))) (node (node (lf 79724123619464) (lf 783715955829489692) (lf 1153049058022850582) (lf 79724123619464)) (node (lf 855780147877691534) (lf 7084306412609045069848) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 102762974726248130400632900) (lf 95669054717996) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16443539636) (lf 1130537656418992142) (lf 16443539636) (lf 16443539636))) (node (node (lf 118209782145159) (lf 864790095440904244) (lf 1153012775078117412) (lf 118209782145159)) (node (lf 65424767508519) (lf 6198817663272125448220) (lf 65424767508519) (lf 65424767508519)) (node (lf 1843421) (lf 117659421818926) (lf 1843421) (lf 1843421)) (node (lf 3211529) (lf 2097307) (lf 3211529) (lf 3211529)))) (node (node (node (lf 78582687194285503361908741) (lf 3391829) (lf 1130538761970434152) (lf 78582687194285503361908741)) (node (lf 88255274414891845003001860) (lf 711654512695427100) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8389107765) (lf 6420223629252828135454) (lf 8389107765) (lf 8389107765)) (node (lf 7449927719) (lf 8855446067257749012544) (lf 7449927719) (lf 7449927719))) (node (node (lf 1155085) (lf 1335363) (lf 6051207674188580175886) (lf 1155085)) (node (lf 1044936279962468516) (lf 1080963975791640630) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 48933703852101) (lf 1144001175227432990) (lf 48933703852101) (lf 48933703852101)) (node (lf 132507192058031) (lf 1130533257969762312) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 29139004465171) (lf 900809546275553310) (lf 11140726822) (lf 29139004465171)) (node (lf 1369155862459154472) (lf 7379481339386699038744) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 14564384919) (lf 819749698503360556) (lf 14564384919) (lf 14564384919)) (node (lf 1144050111280234678) (lf 1130531059751780372) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 48932092846101) (lf 1008906383028650038) (lf 8560118003799113007142) (lf 48932092846101)) (node (lf 9076653869361651925158) (lf 8264898035527627112476) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14967038111) (lf 7896071253637961613364) (lf 14967038111) (lf 14967038111)) (node (lf 3162391) (lf 140748495478820) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1543626759) (lf 3490145) (lf 118756383326216) (lf 1543626759)) (node (lf 88858040197222780681601030) (lf 900806796556959774) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 4228309023) (lf 7084333437505344225310) (lf 4228309023) (lf 4228309023)) (node (lf 13282160193960349040680) (lf 14362001492) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 95118293082253) (lf 1335440) (lf 90169885884436) (lf 95118293082253)) (node (lf 1417261) (lf 1144024266179592264) (lf 1417261) (lf 1417261)) (node (lf 128107668906181) (lf 8855247895680004816936) (lf 128107668906181) (lf 128107668906181)) (node (lf 62129856913489) (lf 828747552983023628) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 6641530511650192507012) (lf 810740302842593320) (lf 13153992772) (lf 6641530511650192507012)) (node (lf 31339638579221) (lf 9371756720948718764056) (lf 31339638579221) (lf 31339638579221)) (node (lf 53332287234073) (lf 94566322176044) (lf 53332287234073) (lf 53332287234073)) (node (lf 115457101795695841518534718) (lf 1130533258909286422) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 7969822186296669536392) (lf 105561438289955) (lf 1062950674377605176) (lf 7969822186296669536392)) (node (lf 11511025036863824265240) (lf 8264925057125391384604) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 140752589652184) (lf 8855401024664405458996) (lf 140752589652184) (lf 140752589652184)) (node (lf 3195173) (lf 140748629696550) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 548871) (lf 3178809) (lf 1130534361507938372) (lf 548871)) (node (lf 8117414155484147122316) (lf 15033172003) (lf 1071986461069115472) (lf 8117414155484147122316)) (node (lf 516147) (lf 819740902410338332) (lf 516147) (lf 516147)) (node (lf 1089999768121016482) (lf 100063880314934) (lf 1089999768121016482) (lf 1089999768121016482))) (node (node (lf 84122371432583) (lf 3244399) (lf 9076680864566774104072) (lf 84122371432583)) (node (lf 57727112241189) (lf 864785696119324716) (lf 57727112241189) (lf 57727112241189)) (node (lf 106115624304824) (lf 9371765731446508404766) (lf 106115624304824) (lf 106115624304824)) (node (lf 16040943787) (lf 131956428636256) (lf 16040943787) (lf 16040943787))) (node (node (lf 10671497359) (lf 89620398899224) (lf 6789140491931134230550) (lf 10671497359)) (node (lf 1062952877763625100) (lf 7895909108658213191704) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 184725470322760) (lf 8855446054063609479208) (lf 184725470322760) (lf 184725470322760)) (node (lf 16577880243) (lf 882790748645785614) (lf 16577880243) (lf 16577880243))) (node (node (lf 87421443301511) (lf 810743601377476654) (lf 135255500439656) (lf 87421443301511)) (node (lf 134702859460773) (lf 117657945423896) (lf 134702859460773) (lf 134702859460773)) (node (lf 2056415) (lf 8265006131814288850990) (lf 2056415) (lf 2056415)) (node (lf 3227907) (lf 14496522328) (lf 3227907) (lf 3227907)))) (node (node (node (lf 729663413244969092) (lf 3227973) (lf 1044953871208480856) (lf 729663413244969092)) (node (lf 417827) (lf 756688309945958424) (lf 9003083094431732973676) (lf 417827)) (node (lf 2056371) (lf 1144000075715477532) (lf 2056371) (lf 2056371)) (node (lf 16443613413) (lf 900825486912454720) (lf 16443613413) (lf 16443613413))) (node (node (lf 7379454313395251101828) (lf 3375485) (lf 107761535320076) (lf 7379454313395251101828)) (node (lf 57728185999369) (lf 819754097892048948) (lf 57728185999369) (lf 57728185999369)) (node (lf 13490495621) (lf 1144001175227105310) (lf 13490495621) (lf 13490495621)) (node (lf 15906676909) (lf 738675560167014408) (lf 15906676909) (lf 15906676909))) (node (node (lf 9731932296) (lf 1080953531236483100) (lf 91270471270436) (lf 9731932296)) (node (lf 1071961176664227982) (lf 756688308603781144) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 48934106587159) (lf 7379508371979579588652) (lf 48934106587159) (lf 48934106587159)) (node (lf 69826975162455) (lf 698140415546802196) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 7896026202252887867526) (lf 1008905279020490804) (lf 8560262117887677497380) (lf 7896026202252887867526)) (node (lf 93694038668630720082395158) (lf 7084261378811794538524) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6510338135) (lf 9371954891426951331886) (lf 6510338135) (lf 6510338135)) (node (lf 3326217) (lf 828752501791981604) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13221568645) (lf 3408215) (lf 1130537662861443182) (lf 13221568645)) (node (lf 99517145063557) (lf 810733704497758236) (lf 99517145063557) (lf 99517145063557)) (node (lf 12953559221) (lf 8264898036627138740254) (lf 12953559221) (lf 12953559221)) (node (lf 16577798375) (lf 131954281152576) (lf 16577798375) (lf 16577798375))) (node (node (lf 1206988890263601156) (lf 92369916657704) (lf 134149948997646) (lf 1206988890263601156)) (node (lf 1044936279962452104) (lf 105562780631104) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 48933166948361) (lf 7379472340983537303592) (lf 48933166948361) (lf 48933166948361)) (node (lf 17114718443) (lf 1130537656016338952) (lf 17114718443) (lf 17114718443))) (node (node (lf 46732801155093) (lf 1008895937332641822) (lf 130853024677926) (lf 46732801155093)) (node (lf 3691421747) (lf 8855220865286147522584) (lf 3691421747) (lf 3691421747)) (node (lf 16577650839) (lf 7896071249239915102252) (lf 16577650839) (lf 16577650839)) (node (lf 1024123) (lf 10066550806) (lf 1024123) (lf 1024123))) (node (node (lf 101715094462613) (lf 12214362166) (lf 1062940778772955174) (lf 101715094462613)) (node (lf 9076653868811560468630) (lf 9371702679952213475356) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1843297) (lf 864790092823658548) (lf 1843297) (lf 1843297)) (node (lf 3424537) (lf 91269867634726) (lf 3424537) (lf 3424537)))) (node (node (node (lf 10134560903) (lf 3195235) (lf 134149546344456) (lf 10134560903)) (node (lf 88859811120685952352403462) (lf 10604380190) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8523341855) (lf 8264925058224903012382) (lf 8523341855) (lf 8523341855)) (node (lf 13282160193960214593576) (lf 15033172052) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 10537246853) (lf 139647641436195) (lf 118757188632596) (lf 10537246853)) (node (lf 59926403964941) (lf 9664692308) (lf 59926403964941) (lf 59926403964941)) (node (lf 1044953874296242312) (lf 7084369471799921393704) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 7584194665) (lf 972862741059141644) (lf 7584194665) (lf 7584194665))) (node (node (lf 810733704834072708) (lf 1008898686447255592) (lf 135253084520516) (lf 810733704834072708)) (node (lf 64325255864357) (lf 819738703387082776) (lf 64325255864357) (lf 64325255864357)) (node (lf 123709622395033) (lf 123156845821996) (lf 123709622395033) (lf 123709622395033)) (node (lf 9445881521099734106302) (lf 1130537656955863062) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 237595) (lf 13422362659) (lf 1153040264211398712) (lf 237595)) (node (lf 101717107974297) (lf 9371729701549977747484) (lf 101717107974297) (lf 101717107974297)) (node (lf 876647) (lf 123157382692916) (lf 876647) (lf 876647)) (node (lf 3326245) (lf 138001057972280) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 548883) (lf 3391803) (lf 140750642962500) (lf 548883)) (node (lf 10551960982613777399822) (lf 1144037459110920259) (lf 1108016358136594512) (lf 10551960982613777399822)) (node (lf 94905178124558540946620442) (lf 7896071240443822080028) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 7047258181) (lf 9371909859828724056118) (lf 7047258181) (lf 7047258181))) (node (node (lf 110511187370119) (lf 3178869) (lf 8560262102494514708488) (lf 110511187370119)) (node (lf 31338833174537) (lf 1080958478233501740) (lf 31338833174537) (lf 31338833174537)) (node (lf 140750441922744) (lf 8265006123018195828766) (lf 140750441922744) (lf 140750441922744)) (node (lf 68726792478765) (lf 1144037459111149664) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 11745222795) (lf 10201096216) (lf 9076536757075279380502) (lf 11745222795)) (node (lf 7449468967) (lf 702645113075236888) (lf 7449468967) (lf 7449468967)) (node (lf 16309215443) (lf 131952670539816) (lf 16309215443) (lf 16309215443)) (node (lf 68727329415253) (lf 972862741193359374) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 118207768879239) (lf 1008901984982138926) (lf 17181802604) (lf 118207768879239)) (node (lf 9002857885867424759956) (lf 123155503644696) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1126021967398977690) (lf 900815591307804718) (lf 1126021967398977690) (lf 1126021967398977690)) (node (lf 3326211) (lf 15838961772) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2483101701) (lf 3293515) (lf 1130534362850115672) (lf 2483101701)) (node (lf 1466531) (lf 819738704729260056) (lf 1466531) (lf 1466531)) (node (lf 9224227824150015983770) (lf 8855446047466539712540) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16443547813) (lf 1080969471202066496) (lf 16443547813) (lf 16443547813))) (node (node (lf 1138699) (lf 3506557) (lf 129751768203276) (lf 1138699)) (node (lf 101716168335497) (lf 1080962876280012852) (lf 101716168335497) (lf 101716168335497)) (node (lf 1892553) (lf 8855446048566051340318) (lf 1892553) (lf 1892553)) (node (lf 69826438324271) (lf 828747552714588168) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 3422740499) (lf 89620667662364) (lf 118758262374436) (lf 3422740499)) (node (lf 7583686701) (lf 7379472332187444281368) (lf 7583686701) (lf 7583686701)) (node (lf 12617996333166656897046) (lf 8855247897879028072492) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 140204310421719) (lf 747682760227078164) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 13745439023113) (lf 12080144436) (lf 9003056033251550101540) (lf 13745439023113)) (node (lf 101717107957911) (lf 8264852999531353325596) (lf 101717107957911) (lf 101717107957911)) (node (lf 6376054815) (lf 1144009971320455214) (lf 6376054815) (lf 6376054815)) (node (lf 3326221) (lf 972867687720615972) (lf 3326221) (lf 3326221)))) (node (node (node (lf 11074183301) (lf 3359067) (lf 7231799291609604079624) (lf 11074183301)) (node (lf 6641602578041397330052) (lf 10470162460) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12685058205) (lf 6420241643651337650206) (lf 12685058205) (lf 12685058205)) (node (lf 1958119) (lf 1144019866925105216) (lf 1958119) (lf 1958119))) (node (node (lf 95117487743115) (lf 98965710725172) (lf 6789140487533087719438) (lf 95117487743115)) (node (lf 7181017131) (lf 12886081600) (lf 7181017131) (lf 7181017131)) (node (lf 57729796874249) (lf 7379481348182792060968) (lf 57729796874249) (lf 57729796874249)) (node (lf 140203773452463) (lf 698136016963354636) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 83418980840614172431630340) (lf 10940039198) (lf 107764488110136) (lf 83418980840614172431630340)) (node (lf 12282405043) (lf 7084360455804573614104) (lf 12282405043) (lf 12282405043)) (node (lf 48934106603593) (lf 8855337969871575646252) (lf 48934106603593) (lf 48934106603593)) (node (lf 2056427) (lf 747682760361295894) (lf 2056427) (lf 2056427))) (node (node (lf 119309428007063) (lf 900825483422728227) (lf 8707908129171172032550) (lf 119309428007063)) (node (lf 31339772813337) (lf 7379472334386467536924) (lf 31339772813337) (lf 31339772813337)) (node (lf 1585320401457348688) (lf 8855337974269622157364) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3490077) (lf 1044926383417786406) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11208351879) (lf 3342691) (lf 9002749773083725561864) (lf 11208351879)) (node (lf 100616656707719) (lf 783718703803252776) (lf 100616656707719) (lf 100616656707719)) (node (lf 17114341567) (lf 7084360459103108497438) (lf 17114341567) (lf 17114341567)) (node (lf 128108474212521) (lf 131949717749844) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1171471) (lf 711652308504789016) (lf 135249863294996) (lf 1171471)) (node (lf 59926403915789) (lf 123154967003232) (lf 59926403915789) (lf 59926403915789)) (node (lf 15906414733) (lf 7896071247040891846696) (lf 15906414733) (lf 15906414733)) (node (lf 141303419363565) (lf 1130534357749841932) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 30238650343447) (lf 1144006675268616232) (lf 15972810832) (lf 30238650343447)) (node (lf 93091568025198314593337380) (lf 8265006119719660945432) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 119311374549144) (lf 11543740460) (lf 119311374549144) (lf 119311374549144)) (node (lf 141304358904033) (lf 11141341222) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 1269907) (lf 131948912214051) (lf 1153052358839484472) (lf 1269907)) (node (lf 106115288703145) (lf 810733700471226396) (lf 106115288703145) (lf 106115288703145)) (node (lf 548899) (lf 1080962874937835572) (lf 548899) (lf 548899)) (node (lf 3309863) (lf 1071957876786708536) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1204357) (lf 3375425) (lf 138004279394384) (lf 1204357)) (node (lf 999886538786652302) (lf 1335420) (lf 1153049062452035672) (lf 999886538786652302)) (node (lf 1548443) (lf 109961632350236) (lf 1548443) (lf 1548443)) (node (lf 7315693605) (lf 131953610063926) (lf 7315693605) (lf 7315693605))) (node (node (lf 92919001325701) (lf 3162487) (lf 9003056017858387312648) (lf 92919001325701)) (node (lf 2751766537) (lf 864786795630952494) (lf 2751766537) (lf 2751766537)) (node (lf 680003) (lf 9371810767442782191646) (lf 680003) (lf 680003)) (node (lf 13429788193594314408036) (lf 698134917183275016) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 11745353871) (lf 1144003925751349272) (lf 8707836062781040951318) (lf 11745353871)) (node (lf 131403384971431) (lf 8855148807692109463576) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327403610181) (lf 7379481350381815316524) (lf 64327403610181) (lf 64327403610181)) (node (lf 16443654372) (lf 1130533258372415502) (lf 16443654372) (lf 16443654372))) (node (node (lf 118209782145171) (lf 95668451377198) (lf 6789149506826970382372) (lf 118209782145171)) (node (lf 1499191) (lf 9372026936926361485336) (lf 1499191) (lf 1499191)) (node (lf 6510321693) (lf 11677630510) (lf 6510321693) (lf 6510321693)) (node (lf 3449251) (lf 16846323828) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4630618117) (lf 3244369) (lf 1130533264412213352) (lf 4630618117)) (node (lf 55528894341157) (lf 1080947483117223960) (lf 55528894341157) (lf 55528894341157)) (node (lf 4362575901) (lf 10469998620) (lf 4362575901) (lf 4362575901)) (node (lf 7449944167) (lf 8265105220901695832128) (lf 7449944167) (lf 7449944167))) (node (node (lf 9597722763) (lf 3408255) (lf 17181016076) (lf 9597722763)) (node (lf 128105521160357) (lf 864791193677463606) (lf 128105521160357) (lf 128105521160357)) (node (lf 1892567) (lf 131951999451166) (lf 1892567) (lf 1892567)) (node (lf 140203907735787) (lf 137997836746760) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 14161207443) (lf 810734798842003486) (lf 134151425392676) (lf 14161207443)) (node (lf 4362444841) (lf 774702707113295896) (lf 4362444841) (lf 4362444841)) (node (lf 119311441748119) (lf 7084369473998944649260) (lf 119311441748119) (lf 119311441748119)) (node (lf 140204310323383) (lf 882790749048438804) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 48929945346057) (lf 864791194952532022) (lf 9076897052742051069988) (lf 48929945346057)) (node (lf 135801968418983) (lf 6346436651858344083484) (lf 135801968418983) (lf 135801968418983)) (node (lf 17114603743) (lf 819754096549871668) (lf 17114603743) (lf 17114603743)) (node (lf 3260687) (lf 1130533259848810532) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1105927) (lf 3539291) (lf 91268592222216) (lf 1105927)) (node (lf 8412526040113556504708) (lf 774706006990356510) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4362592303) (lf 774706002963824670) (lf 4362592303) (lf 4362592303)) (node (lf 1892519) (lf 131954818023496) (lf 1892519) (lf 1892519))) (node (node (lf 11610988683) (lf 9664364579) (lf 9076536752677232869390) (lf 11610988683)) (node (lf 11745452171) (lf 1008916277358231624) (lf 11745452171) (lf 11745452171)) (node (lf 13490495625) (lf 7084360464600666636328) (lf 13490495625) (lf 13490495625)) (node (lf 1974385) (lf 738675560435449868) (lf 1974385) (lf 1974385))) (node (node (lf 86321931657349) (lf 1144003926154002462) (lf 130854232637496) (lf 86321931657349)) (node (lf 16308953267) (lf 8264952076524132401176) (lf 16308953267) (lf 16308953267)) (node (lf 48934106505241) (lf 963864884029325356) (lf 48934106505241) (lf 48934106505241)) (node (lf 14020088513050138345532) (lf 85222218137622) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 119309428007049) (lf 1080969474624847936) (lf 9003074048749571244070) (lf 119309428007049)) (node (lf 35737953542185) (lf 94568469331996) (lf 35737953542185) (lf 35737953542185)) (node (lf 141302345474265) (lf 1080962874132299828) (lf 141302345474265) (lf 141302345474265)) (node (lf 3440927) (lf 1130534359494672422) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1368199) (lf 3228009) (lf 7969741112153366380552) (lf 1368199)) (node (lf 8486322024707362447522) (lf 92368641097768) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12819226783) (lf 8264952079822667284510) (lf 12819226783) (lf 12819226783)) (node (lf 8855486620552901755048) (lf 139646433460308) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1215997189164187654) (lf 810731499300347928) (lf 9003056024455457079316) (lf 1215997189164187654)) (node (lf 103915460010125) (lf 1179772) (lf 103915460010125) (lf 103915460010125)) (node (lf 15839297676) (lf 109962437656616) (lf 15839297676) (lf 15839297676)) (node (lf 140753663541484) (lf 698140415144149006) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 47830836371475) (lf 864785697394393132) (lf 127557845188696) (lf 47830836371475)) (node (lf 101716973740181) (lf 9371810764144247308312) (lf 101716973740181) (lf 101716973740181)) (node (lf 761939) (lf 7084369475098456277038) (lf 761939) (lf 761939)) (node (lf 141304291786976) (lf 13153894427) (lf 141304291786976) (lf 141304291786976))) (node (node (lf 10478164998020038606860) (lf 688195) (lf 1107993268392165444) (lf 10478164998020038606860)) (node (lf 7084382990303170461848) (lf 98966515908636) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 1990885) (lf 1144013269855338548) (lf 1990885) (lf 1990885)) (node (lf 3244337) (lf 107762542051396) (lf 3244337) (lf 3244337)))))) (node (node (node (node (node (lf 548869) (lf 3359031) (lf 1130531062973005892) (lf 548869)) (node (lf 990878240020267148) (lf 139646433132611) (lf 1071984262045827152) (lf 990878240020267148)) (node (lf 864792845361676440) (lf 7896026204447548293148) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1990891) (lf 963870381587464246) (lf 1990891) (lf 1990891))) (node (node (lf 79791760605869319544422404) (lf 3309933) (lf 882780299124572168) (lf 79791760605869319544422404)) (node (lf 2751782949) (lf 783720902826508332) (lf 2751782949) (lf 2751782949)) (node (lf 1441187619047702584) (lf 8264961087021922041886) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7449960523) (lf 14362312790) (lf 7449960523) (lf 7449960523))) (node (node (lf 96216999387271) (lf 864780748853870616) (lf 135249997512726) (lf 96216999387271)) (node (lf 1062944631225090188) (lf 6420169582758764707864) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 15973728398) (lf 8265105207707556298792) (lf 15973728398) (lf 15973728398)) (node (lf 16577896691) (lf 747682759824424974) (lf 16577896691) (lf 16577896691))) (node (node (lf 87421443301523) (lf 11543085091) (lf 17181638744) (lf 87421443301523)) (node (lf 134702591025317) (lf 83571205898264) (lf 134702591025317) (lf 134702591025317)) (node (lf 2056413) (lf 100067235512366) (lf 2056413) (lf 2056413)) (node (lf 141303352131776) (lf 2056272) (lf 141303352131776) (lf 141303352131776)))) (node (node (node (lf 1204363) (lf 3547567) (lf 138005084799056) (lf 1204363)) (node (lf 303139) (lf 139646433460291) (lf 1153051262549065832) (lf 303139)) (node (lf 2056383) (lf 1080949679992766492) (lf 2056383) (lf 2056383)) (node (lf 16443580645) (lf 900825484228100160) (lf 16443580645) (lf 16443580645))) (node (node (lf 110512261243017) (lf 3449251) (lf 1153056753664835592) (lf 110512261243017)) (node (lf 3825541129) (lf 11678122030) (lf 3825541129) (lf 3825541129)) (node (lf 11953940559313576148996) (lf 1080950779504394270) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16175177957) (lf 1130485978969063432) (lf 16175177957) (lf 16175177957))) (node (node (lf 79724123619464) (lf 810737553593761820) (lf 1153052356557783062) (lf 79724123619464)) (node (lf 1071961176664260774) (lf 8264898033328603856920) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 102762089264516544363790356) (lf 9371729710346070769708) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2023543) (lf 1107970730014720014) (lf 2023543) (lf 2023543))) (node (node (lf 6715326495144419672198) (lf 900818886352986164) (lf 8560118002699601379364) (lf 6715326495144419672198)) (node (lf 65424767508503) (lf 6420178592157042720796) (lf 65424767508503) (lf 65424767508503)) (node (lf 15101304989) (lf 8855446057362144362542) (lf 15101304989) (lf 15101304989)) (node (lf 3227913) (lf 2097403) (lf 3227913) (lf 3227913)))) (node (node (node (lf 9463472261) (lf 3424597) (lf 1130534364192292972) (lf 9463472261)) (node (lf 99517413531813) (lf 756690508969213980) (lf 99517413531813) (lf 99517413531813)) (node (lf 4094009373) (lf 6641584558137745408030) (lf 4094009373) (lf 4094009373)) (node (lf 7986798631) (lf 123158187999296) (lf 7986798631) (lf 7986798631))) (node (node (lf 24740957888523) (lf 89620399390744) (lf 90169483231246) (lf 24740957888523)) (node (lf 1044928033423917192) (lf 12214992950) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 57729796874309) (lf 6420241649148895789096) (lf 57729796874309) (lf 57729796874309)) (node (lf 17114734831) (lf 1071941932593037320) (lf 17114734831) (lf 17114734831))) (node (node (lf 46731190509587) (lf 89620801552414) (lf 118758396592166) (lf 46731190509587)) (node (lf 1369155863667130408) (lf 783709903683698712) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 16577650899) (lf 9371765739143089799212) (lf 16577650899) (lf 16577650899)) (node (lf 1112522164304265398) (lf 1071941933398343700) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 48932092846089) (lf 1080963977066709046) (lf 1153022670817132582) (lf 48932092846089)) (node (lf 9076653869361651925142) (lf 8855193845887406506012) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2089183) (lf 8265006135112823734324) (lf 2089183) (lf 2089183)) (node (lf 3211543) (lf 1130504672680280102) (lf 3211543) (lf 3211543)))) (node (node (node (lf 2617368583) (lf 3514795) (lf 127552476479496) (lf 2617368583)) (node (lf 88859811120685952419553314) (lf 86871082958878) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 8523341879) (lf 7379481342685233922078) (lf 8523341879) (lf 8523341879)) (node (lf 108807456308923179341512744) (lf 117656066375764) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 10537279629) (lf 1179715) (lf 91269397528596) (lf 10537279629)) (node (lf 3020251173) (lf 123154966773844) (lf 3020251173) (lf 3020251173)) (node (lf 119310502109321) (lf 98967321215016) (lf 119310502109321) (lf 119310502109321)) (node (lf 7584211049) (lf 882790748511567884) (lf 7584211049) (lf 7584211049))) (node (node (lf 702645114753925252) (lf 810740296400142376) (lf 118760409858116) (lf 702645114753925252)) (node (lf 64324987412517) (lf 819738700702728216) (lf 64324987412517) (lf 64324987412517)) (node (lf 123709622509769) (lf 1144008871808499756) (lf 123709622509769) (lf 123709622509769)) (node (lf 141304358953199) (lf 1071941933532561430) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 972878684850667656) (lf 105561438314560) (lf 1071957873766563896) (lf 972878684850667656)) (node (lf 11511056563710617518104) (lf 8855220867485170778140) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 843877) (lf 117659824472116) (lf 843877) (lf 843877)) (node (lf 3227941) (lf 882806692436803640) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 155659) (lf 3211577) (lf 1098986071620747332) (lf 155659)) (node (lf 10551816850382935736334) (lf 15033172035) (lf 1099008059235991632) (lf 10551816850382935736334)) (node (lf 516123) (lf 9371765730346996776988) (lf 516123) (lf 516123)) (node (lf 1876069) (lf 1144014369366638646) (lf 1876069) (lf 1876069))) (node (node (lf 92918464454791) (lf 3285391) (lf 1044909887320621064) (lf 92918464454791)) (node (lf 3825541159) (lf 900814493138354220) (lf 3825541159) (lf 3825541159)) (node (lf 1153027620231151800) (lf 7379562407478526738462) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1126030764565946538) (lf 1080987064193646688) (lf 1126030764565946538) (lf 1126030764565946538))) (node (node (lf 11745239183) (lf 83568521404440) (lf 8560027923010472411158) (lf 11745239183)) (node (lf 1433647) (lf 8264843990133075312664) (lf 1433647) (lf 1433647)) (node (lf 184725470445649) (lf 123156577386536) (lf 184725470445649) (lf 184725470445649)) (node (lf 16309182643) (lf 1130511268139532302) (lf 16309182643) (lf 16309182643))) (node (node (lf 100615985504407) (lf 819750800632234030) (lf 17181769832) (lf 100615985504407)) (node (lf 134702322458773) (lf 963853891463200792) (lf 134702322458773) (lf 134702322458773)) (node (lf 1826971) (lf 105564793733166) (lf 1826971) (lf 1826971)) (node (lf 3260675) (lf 16846094424) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1089541) (lf 3293509) (lf 1130531064315183192) (lf 1089541)) (node (lf 1351843) (lf 774702708455473176) (lf 1153056760509939822) (lf 1351843)) (node (lf 1400987) (lf 117658213859356) (lf 1400987) (lf 1400987)) (node (lf 15906676933) (lf 9371846814931498893376) (lf 15906676933) (lf 15906676933))) (node (node (lf 7379454317793297612932) (lf 3391869) (lf 9395896332) (lf 7379454317793297612932)) (node (lf 101716168335525) (lf 900818891184865332) (lf 101716168335525) (lf 101716168335525)) (node (lf 15369543813) (lf 8265105202209998159902) (lf 15369543813) (lf 15369543813)) (node (lf 1080994218402152620) (lf 1130493675550572552) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1204243) (lf 10469269532) (lf 101166076067876) (lf 1204243)) (node (lf 8781505959233624260750) (lf 9371702677753190219800) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 65426915254295) (lf 810742496564248620) (lf 65426915254295) (lf 65426915254295)) (node (lf 69826975162423) (lf 10403086356) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 7896026205551489900678) (lf 1080962877555081268) (lf 9002983975657512042532) (lf 7896026205551489900678)) (node (lf 93696104730989123407855654) (lf 7379409283991684235292) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8523620447) (lf 131953073193006) (lf 8523620447) (lf 8523620447)) (node (lf 3178765) (lf 1130504672546062372) (lf 3178765) (lf 3178765)))) (node (node (node (lf 10000375941) (lf 3424599) (lf 1108016360619688046) (lf 10000375941)) (node (lf 125906229469349) (lf 900805697045331996) (lf 125906229469349) (lf 125906229469349)) (node (lf 12953559213) (lf 92369580261406) (lf 12953559213) (lf 12953559213)) (node (lf 1908967) (lf 1080969472007602240) (lf 1908967) (lf 1908967))) (node (node (lf 1206988891270258698) (lf 94568939913260) (lf 135249460641806) (lf 1206988891270258698)) (node (lf 1400875) (lf 963875883037933632) (lf 1400875) (lf 1400875)) (node (lf 57729259970569) (lf 774711500521963560) (lf 57729259970569) (lf 57729259970569)) (node (lf 140203773485231) (lf 1107970729612066824) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 29139004465157) (lf 1008893184392585246) (lf 134151559610406) (lf 29139004465157)) (node (lf 3557187603) (lf 95667712540696) (lf 3557187603) (lf 3557187603)) (node (lf 9076798002144061571222) (lf 8265006130714777223212) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1040507) (lf 10403102742) (lf 1040507) (lf 1040507))) (node (node (lf 119307280507029) (lf 100066497888310) (lf 1071947978161913894) (lf 119307280507029)) (node (lf 1515577) (lf 6420241642551826022428) (lf 1515577) (lf 1515577)) (node (lf 12986944728738600517712) (lf 9371810779537410097204) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3375389) (lf 137999850012710) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11208302727) (lf 3228003) (lf 135249057988616) (lf 11208302727)) (node (lf 100617059377319) (lf 86871083286558) (lf 100617059377319) (lf 100617059377319)) (node (lf 12953575607) (lf 95668115193886) (lf 12953575607) (lf 12953575607)) (node (lf 132506789404841) (lf 123153624596564) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 11610988677) (lf 139648916652158) (lf 129752305074196) (lf 11610988677)) (node (lf 3020201997) (lf 139647641436244) (lf 3020201997) (lf 3020201997)) (node (lf 1486246156182241290) (lf 7379517376979811090472) (lf 1486246156182241290) (lf 1486246156182241290)) (node (lf 7584194641) (lf 1044920335097200652) (lf 7584194641) (lf 7584194641))) (node (node (lf 810733705035423876) (lf 1080956280485314600) (lf 14496235600) (lf 810733705035423876)) (node (lf 64325255864341) (lf 9371765728147973521432) (lf 64325255864341) (lf 64325255864341)) (node (lf 123159866687688) (lf 1008900882853265452) (lf 123159866687688) (lf 123159866687688)) (node (lf 9445881521099733975230) (lf 1130538756467507222) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 253979) (lf 13423108168) (lf 8707908139066776682552) (lf 253979)) (node (lf 106115288719529) (lf 6715425576528734748700) (lf 106115288719529) (lf 106115288719529)) (node (lf 843843) (lf 1008905280899776564) (lf 843843) (lf 843843)) (node (lf 3162407) (lf 972878684984377400) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506491) (lf 118757658394704) (lf 77978150488493595035746308)) (node (lf 10551960982613777367054) (lf 16107462768) (lf 140753863868496) (lf 10551960982613777367054)) (node (lf 1564861) (lf 105563585773596) (lf 1564861) (lf 1564861)) (node (lf 7047258149) (lf 8855446061760190873654) (lf 7047258149) (lf 7047258149))) (node (node (lf 84122371432581) (lf 3228021) (lf 8707836055084459556872) (lf 84122371432581)) (node (lf 57728185999399) (lf 11543904300) (lf 57728185999399) (lf 57728185999399)) (node (lf 140750441906360) (lf 8855301933377975222302) (lf 140750441906360) (lf 140750441906360)) (node (lf 68727060930661) (lf 16107143280) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 96217938911367) (lf 89620399226904) (lf 7969822184643240591382) (lf 96217938911367)) (node (lf 7449468943) (lf 9371648634557661675544) (lf 7449468943) (lf 7449468943)) (node (lf 14430134419) (lf 11275305000) (lf 14430134419) (lf 14430134419)) (node (lf 68727329415221) (lf 1130522263255973902) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 118209782161559) (lf 1080959579020197934) (lf 135255903092846) (lf 118209782161559)) (node (lf 9002839869819446395028) (lf 1008889887736987672) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1810525) (lf 963865983540953134) (lf 1810525) (lf 1810525)) (node (lf 3350935) (lf 16846258284) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630585349) (lf 3342667) (lf 1130537661385048152) (lf 4630585349)) (node (lf 1351717) (lf 864774701003046936) (lf 1351717) (lf 1351717)) (node (lf 1548349) (lf 123155772080156) (lf 1548349) (lf 1548349)) (node (lf 15369543845) (lf 12885590080) (lf 15369543845) (lf 15369543845))) (node (node (lf 1006739467) (lf 3539325) (lf 130851279847436) (lf 1006739467)) (node (lf 128105521160359) (lf 12080775220) (lf 128105521160359) (lf 128105521160359)) (node (lf 1646727) (lf 123155906297886) (lf 1646727) (lf 1646727)) (node (lf 13503521126143666995246) (lf 882790748243132424) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 10134659219) (lf 1144003926019784732) (lf 127554355527716) (lf 10134659219)) (node (lf 4362461225) (lf 8264916047727113371672) (lf 4362461225) (lf 4362461225)) (node (lf 103367511432038939215151126) (lf 98967589650476) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140204310421687) (lf 1130494775867523092) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 31337759301653) (lf 98966986260532) (lf 1153049058962374692) (lf 31337759301653)) (node (lf 101717107859607) (lf 8855148809891132719132) (lf 101717107859607) (lf 101717107859607)) (node (lf 8523603999) (lf 8264961099116549947444) (lf 8523603999) (lf 8523603999)) (node (lf 3162383) (lf 1130522264732368932) (lf 3162383) (lf 3162383)))) (node (node (node (lf 13221666949) (lf 3391835) (lf 675614716265152520) (lf 13221666949)) (node (lf 8412526040113757855906) (lf 85771571658780) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12684992669) (lf 6641602572536254922782) (lf 12684992669) (lf 12684992669)) (node (lf 16040911015) (lf 13422461000) (lf 16040911015) (lf 16040911015))) (node (node (lf 9731940491) (lf 100066498052150) (lf 7969732108252646506510) (lf 9731940491)) (node (lf 11745468587) (lf 105562780958784) (lf 11745468587) (lf 11745468587)) (node (lf 57730333745161) (lf 8264925063722461151272) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040911023) (lf 698139315498287116) (lf 16040911023) (lf 16040911023))) (node (node (lf 86321931657363) (lf 10603749406) (lf 118759604551736) (lf 86321931657363)) (node (lf 12148170899) (lf 7379508360984463310872) (lf 12148170899) (lf 12148170899)) (node (lf 48934106603545) (lf 109962706092076) (lf 48934106603545) (lf 48934106603545)) (node (lf 14020088513050675347548) (lf 1130504671606538262) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 101715094446217) (lf 900825483422752832) (lf 9003056034351061729318) (lf 101715094446217)) (node (lf 35737953558569) (lf 774704903452196892) (lf 35737953558569) (lf 35737953558569)) (node (lf 1585320401457315920) (lf 109963242962996) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3522845) (lf 1130531060959739942) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1171591) (lf 3424615) (lf 1153011673687425032) (lf 1171591)) (node (lf 100617059360903) (lf 810740301567524904) (lf 100617059360903) (lf 100617059360903)) (node (lf 12819292335) (lf 7379508364282998194206) (lf 12819292335) (lf 12819292335)) (node (lf 132506789159081) (lf 1144046255204073556) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 25840603750411) (lf 756694357796782104) (lf 17181081620) (lf 25840603750411)) (node (lf 95119232770189) (lf 16107307120) (lf 95119232770189) (lf 95119232770189)) (node (lf 15906611341) (lf 8265006128515753967656) (lf 15906611341) (lf 15906611341)) (node (lf 141303419363561) (lf 1098963530625744908) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 47830836387863) (lf 783720904101576748) (lf 16375513168) (lf 47830836387863)) (node (lf 93091568025198314593337364) (lf 8855301930079440338968) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1008925627905540248) (lf 139649520484396) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 141304358904001) (lf 16845684774) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 1269899) (lf 131952334995540) (lf 1153055657374416952) (lf 1269899)) (node (lf 106115288703129) (lf 7896017197248293535772) (lf 106115288703129) (lf 106115288703129)) (node (lf 106994141370981130044981282) (lf 9372026952319524274228) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326247) (lf 1130534360702631992) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1335429) (lf 3408193) (lf 138004547862608) (lf 1335429)) (node (lf 999903581552459926) (lf 1015875) (lf 1153051261475323992) (lf 999903581552459926)) (node (lf 2056381) (lf 900805695703154716) (lf 2056381) (lf 2056381)) (node (lf 7852564549) (lf 9372026953419035902006) (lf 7852564549) (lf 7852564549))) (node (node (lf 110511187370117) (lf 3211639) (lf 9076842994153359736840) (lf 110511187370117)) (node (lf 7046766629) (lf 900815592649981998) (lf 7046766629) (lf 7046766629)) (node (lf 1613893) (lf 900806792530427934) (lf 1613893) (lf 1613893)) (node (lf 13429734148749317144620) (lf 1130480481410842632) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 6420178585566483398790) (lf 734173611149213724) (lf 8781623039076013375510) (lf 6420178585566483398790)) (node (lf 131403384971407) (lf 86871619387416) (lf 131403384971407) (lf 131403384971407)) (node (lf 48933972254741) (lf 783720898799976492) (lf 48933972254741) (lf 48933972254741)) (node (lf 134706416615604) (lf 1071941932995690510) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 100615985488007) (lf 1144009973803499566) (lf 7969741127546529169444) (lf 100615985488007)) (node (lf 31339772796951) (lf 10201563160) (lf 31339772796951) (lf 31339772796951)) (node (lf 8389369941) (lf 95665833803822) (lf 8389369941) (lf 8389369941)) (node (lf 3514795) (lf 16510050422) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2483200005) (lf 3293521) (lf 1071984265065775208) (lf 2483200005)) (node (lf 88253503491431971867082756) (lf 10201727000) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8389140541) (lf 139648446742556) (lf 8389140541) (lf 8389140541)) (node (lf 7986815079) (lf 8855401031261475225664) (lf 7986815079) (lf 7986815079))) (node (node (lf 11476770955) (lf 3441023) (lf 738667310071709708) (lf 11476770955)) (node (lf 128104447385737) (lf 900819990696493110) (lf 128104447385737) (lf 128104447385737)) (node (lf 1761415) (lf 1080950780309930014) (lf 1761415) (lf 1761415)) (node (lf 16175194347) (lf 1130522262853320712) (lf 16175194347) (lf 16175194347))) (node (node (lf 14161436819) (lf 819744752982736926) (lf 135250937036836) (lf 14161436819)) (node (lf 7583670313) (lf 9371720692151699734552) (lf 7583670313) (lf 7583670313)) (node (lf 14967054551) (lf 819749695819005996) (lf 14967054551) (lf 14967054551)) (node (lf 140204310192311) (lf 85222083919892) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 48932092846103) (lf 900819991971561526) (lf 1153055656032239652) (lf 48932092846103)) (node (lf 135802505322663) (lf 6641584557038233780252) (lf 135802505322663) (lf 135802505322663)) (node (lf 15101321375) (lf 9371765743541136310324) (lf 15101321375) (lf 15101321375)) (node (lf 3293455) (lf 1071946881670430756) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1006706695) (lf 3318163) (lf 101164197019656) (lf 1006706695)) (node (lf 1368103) (lf 783713206245113886) (lf 1368103) (lf 1368103)) (node (lf 4362592287) (lf 8264916051025648255006) (lf 4362592287) (lf 4362592287)) (node (lf 1908841) (lf 13422788680) (lf 1908841) (lf 1908841))) (node (node (lf 86321394720901) (lf 9664364611) (lf 1071934784022380558) (lf 86321394720901)) (node (lf 15772016811) (lf 1080973871396290632) (lf 15772016811) (lf 15772016811)) (node (lf 15638143177) (lf 7379508369780556333096) (lf 15638143177) (lf 15638143177)) (node (lf 62129856946281) (lf 1130493675819008012) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 99516339658901) (lf 774711505823563816) (lf 134152767569976) (lf 99516339658901)) (node (lf 16308920467) (lf 8855247886883911794712) (lf 16308920467) (lf 16308920467)) (node (lf 53332287332425) (lf 1008900880974118956) (lf 53332287332425) (lf 53332287332425)) (node (lf 2089087) (lf 1130522263792844822) (lf 2089087) (lf 2089087))) (node (node (lf 828746454143238280) (lf 12885426211) (lf 7969876246530466807864) (lf 828746454143238280)) (node (lf 35737953542169) (lf 774704906136551452) (lf 35737953542169) (lf 35737953542169)) (node (lf 123709958095064) (lf 12080283700) (lf 123709958095064) (lf 123709958095064)) (node (lf 3490079) (lf 1098969578946330662) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1122313) (lf 3309929) (lf 8560036922513145774088) (lf 1122313)) (node (lf 8486285992611741450374) (lf 1080956279210246184) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 17114325167) (lf 98966650126366) (lf 17114325167) (lf 17114325167)) (node (lf 1049465172316979368) (lf 8855446079352376918102) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 87420906365067) (lf 810737553325326360) (lf 1153055654958497812) (lf 87420906365067)) (node (lf 130304812884133) (lf 17046831230) (lf 130304812884133) (lf 130304812884133)) (node (lf 15839494284) (lf 963862685006069800) (lf 15839494284) (lf 15839494284)) (node (lf 140753663541480) (lf 1130485979371716622) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 30238650327047) (lf 900814494413422636) (lf 129756868477016) (lf 30238650327047)) (node (lf 103916265447589) (lf 109961363914776) (lf 103916265447589) (lf 103916265447589)) (node (lf 778323) (lf 7379517380278345973806) (lf 778323) (lf 778323)) (node (lf 141304291786944) (lf 13154607172) (lf 141304291786944) (lf 141304291786944))) (node (node (lf 85837127663780156267462668) (lf 10939760724) (lf 9076843027138708570180) (lf 85837127663780156267462668)) (node (lf 864792845495992488) (lf 810733703155580956) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1876131) (lf 864791189650931766) (lf 1876131) (lf 1876131)) (node (lf 3195187) (lf 138001863278660) (lf 3195187) (lf 3195187)))))) (node (node (node (node (node (lf 90119) (lf 3408183) (lf 1130533261996294212) (lf 90119)) (node (lf 990895282651873428) (lf 14362632278) (lf 1108013059601662032) (lf 990895282651873428)) (node (lf 499739) (lf 8264961085922410414108) (lf 499739) (lf 499739)) (node (lf 1925283) (lf 1080963973643927606) (lf 1925283) (lf 1925283))) (node (node (lf 9740205152083657170950) (lf 3162479) (lf 8560172030501967134728) (lf 9740205152083657170950)) (node (lf 31338833174565) (lf 810742500590780460) (lf 31338833174565) (lf 31338833174565)) (node (lf 141300197744825) (lf 100066161770526) (lf 141300197744825) (lf 141300197744825)) (node (lf 16040960235) (lf 139652339056726) (lf 16040960235) (lf 16040960235))) (node (node (lf 9731956871) (lf 864774695835664408) (lf 17181098006) (lf 9731956871)) (node (lf 1062952877763674252) (lf 6641530511643681980440) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 62128917192777) (lf 117659019165736) (lf 62128917192777) (lf 62128917192777)) (node (lf 16443662547) (lf 1130494775464869902) (lf 16443662547) (lf 16443662547))) (node (node (lf 100615582834835) (lf 11544059948) (lf 130857453863016) (lf 100615582834835)) (node (lf 134702591025301) (lf 1143997876692221976) (lf 134702591025301) (lf 134702591025301)) (node (lf 1810587) (lf 9371765740242601426990) (lf 1810587) (lf 1810587)) (node (lf 3162371) (lf 14496235547) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1335435) (lf 3178821) (lf 135250333057104) (lf 1335435)) (node (lf 319523) (lf 702645114417414168) (lf 1153055660595642472) (lf 319523)) (node (lf 1466539) (lf 10469670940) (lf 1466539) (lf 1466539)) (node (lf 15638241477) (lf 8855337980866691924032) (lf 15638241477) (lf 15638241477))) (node (node (lf 6198790635083801870468) (lf 3187075) (lf 90169349013516) (lf 6198790635083801870468)) (node (lf 7046897705) (lf 95667176308782) (lf 7046897705) (lf 7046897705)) (node (lf 97926681115941660810297348) (lf 10603888670) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 132507057823917) (lf 10402988040) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 9731948684) (lf 89620667334684) (lf 1153055655092715542) (lf 9731948684)) (node (lf 1071952929991475342) (lf 8855193843688383250456) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 102762974726248130400632852) (lf 6715425585324827770924) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 69826975260759) (lf 1130538755930636302) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 7895918115861830975622) (lf 98966985932852) (lf 8707691955289546227748) (lf 7895918115861830975622)) (node (lf 65424633258007) (lf 6641539521041959993372) (lf 65424633258007) (lf 65424633258007)) (node (lf 1810589) (lf 123156980039726) (lf 1810589) (lf 1810589)) (node (lf 3260681) (lf 747687708499165220) (lf 3260681) (lf 3260681)))) (node (node (node (lf 10000343173) (lf 3539285) (lf 1130537662727225452) (lf 10000343173)) (node (lf 95119098552453) (lf 774704907478728732) (lf 95119098552453) (lf 95119098552453)) (node (lf 8389107757) (lf 7084306415907579953182) (lf 8389107757) (lf 8389107757)) (node (lf 13208400242012188368934) (lf 1008911877969543232) (lf 13208400242012188368934) (lf 13208400242012188368934))) (node (node (lf 24740957888517) (lf 83572547936280) (lf 118756785979406) (lf 24740957888517)) (node (lf 8560118005452542083208) (lf 100065222819894) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 44535120437257) (lf 6641602578033813061672) (lf 44535120437257) (lf 44535120437257)) (node (lf 140203907735727) (lf 1130534357481406472) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 29139004497941) (lf 86867056287774) (lf 127554489745446) (lf 29139004497941)) (node (lf 1369155863667114024) (lf 7895990173451506008088) (lf 1369155863667114024) (lf 1369155863667114024)) (node (lf 14430134423) (lf 7379562415175108132908) (lf 14430134423) (lf 14430134423)) (node (lf 1144050110474928310) (lf 1130534358286712852) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 10330573028832560988180) (lf 12214255651) (lf 8560172046994641551398) (lf 10330573028832560988180)) (node (lf 9076626847213796245654) (lf 92369446043676) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1826975) (lf 8855301945472603127860) (lf 1826975) (lf 1826975)) (node (lf 3277079) (lf 882796796832153638) (lf 3277079) (lf 3277079)))) (node (node (node (lf 2617434119) (lf 3539297) (lf 129751499767816) (lf 2617434119)) (node (lf 88859811084653856798556166) (lf 1008893187614048286) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4228243487) (lf 783713202218582046) (lf 4228243487) (lf 4228243487)) (node (lf 13282128667113555558440) (lf 1144031961552699476) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 11611021453) (lf 10939924604) (lf 101165002326036) (lf 11611021453)) (node (lf 3020251149) (lf 131951059927124) (lf 3020251149) (lf 3020251149)) (node (lf 128106595131529) (lf 810740300225347624) (lf 128106595131529) (lf 128106595131529)) (node (lf 7584211025) (lf 85221547048972) (lf 7584211025) (lf 7584211025))) (node (node (lf 810733705035423890) (lf 900812295390167080) (lf 127556503011396) (lf 810733705035423890)) (node (lf 64324987412501) (lf 8264961083723387158552) (lf 64324987412501) (lf 64324987412501)) (node (lf 123709622509721) (lf 8265105209906579554348) (lf 123709622509721) (lf 123709622509721)) (node (lf 141304358953151) (lf 1130534358420930582) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 972878684850651272) (lf 1144019869408149568) (lf 8560262128882793775160) (lf 972878684850651272)) (node (lf 106115288719541) (lf 95667980976156) (lf 106115288719541) (lf 106115288719541)) (node (lf 876645) (lf 963869284625989684) (lf 876645) (lf 876645)) (node (lf 3260709) (lf 1130511270958104632) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 548875) (lf 3277113) (lf 1130537660042870852) (lf 548875)) (node (lf 10551960965571011592206) (lf 123156242071648) (lf 140753326932048) (lf 10551960965571011592206)) (node (lf 1007679) (lf 7379562406379015110684) (lf 1007679) (lf 1007679)) (node (lf 7315726437) (lf 8265105215404137693238) (lf 7315726437) (lf 7315726437))) (node (node (lf 110510650499207) (lf 3309935) (lf 1062924286098538504) (lf 110510650499207)) (node (lf 2751782921) (lf 94567664353324) (lf 2751782921) (lf 2751782921)) (node (lf 1153027620231151800) (lf 864777995511398430) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1941613) (lf 15033401440) (lf 1941613) (lf 1941613))) (node (node (lf 96217938911371) (lf 1080953530968047640) (lf 8781388851895389683734) (lf 96217938911371)) (node (lf 3154468903) (lf 8855139800492854706200) (lf 3154468903) (lf 3154468903)) (node (lf 1513271053890756680) (lf 1008898683830009896) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 9224480056519836713138) (lf 85221681266702) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 118208171548823) (lf 864786796906020910) (lf 134156257230956) (lf 118208171548823)) (node (lf 6936804533563976614036) (lf 9371909843336049639448) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 2056403) (lf 864786794288775214) (lf 2056403) (lf 2056403)) (node (lf 3293443) (lf 15570526312) (lf 3293443) (lf 3293443)))) (node (node (node (lf 872488965) (lf 3342661) (lf 1130533263338471512) (lf 872488965)) (node (lf 1368227) (lf 783709907710230552) (lf 1368227) (lf 1368227)) (node (lf 2056363) (lf 963856090486456348) (lf 2056363) (lf 2056363)) (node (lf 15906676901) (lf 963875879145603136) (lf 15906676901) (lf 15906676901))) (node (node (lf 7379454317793767399558) (lf 3416479) (lf 118756651761676) (lf 7379454317793767399558)) (node (lf 92919941079177) (lf 98965710864436) (lf 92919941079177) (lf 92919941079177)) (node (lf 125357748953220) (lf 117658348077086) (lf 125357748953220) (lf 125357748953220)) (node (lf 1957999) (lf 747682759421771784) (lf 1957999) (lf 1957999))) (node (node (lf 1543675923) (lf 10940022812) (lf 107763145932836) (lf 1543675923)) (node (lf 3154485289) (lf 6641602569237720039448) (lf 3154485289) (lf 3154485289)) (node (lf 65426781003799) (lf 7896017206044386557996) (lf 65426781003799) (lf 65426781003799)) (node (lf 69826975031351) (lf 738675560972320788) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 7896026205551422750854) (lf 12080021539) (lf 1153040262869221412) (lf 7896026205551422750854)) (node (lf 93696104730989123407855638) (lf 711654508668895260) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510338079) (lf 11677958190) (lf 6510338079) (lf 6510338079)) (node (lf 3195149) (lf 882795697320525860) (lf 3195149) (lf 3195149)))) (node (node (node (lf 11074117765) (lf 3490135) (lf 1130538762373087342) (lf 11074117765)) (node (lf 99517413499013) (lf 85771571331100) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953559197) (lf 756691607138664478) (lf 12953559197) (lf 12953559197)) (node (lf 15638257831) (lf 12885917760) (lf 15638257831) (lf 15638257831))) (node (node (lf 1206988891270258692) (lf 94567664214060) (lf 17181032462) (lf 1206988891270258692)) (node (lf 3154485291) (lf 1008911879311720512) (lf 3154485291) (lf 3154485291)) (node (lf 57730333810761) (lf 8264916056523206393896) (lf 57730333810761) (lf 57730333810761)) (node (lf 16040943791) (lf 1130538755527983112) (lf 16040943791) (lf 16040943791))) (node (node (lf 46731190509573) (lf 1080953531370700830) (lf 135251071254566) (lf 46731190509573)) (node (lf 7717953587) (lf 783709906368053272) (lf 7717953587) (lf 7717953587)) (node (lf 1777753) (lf 105564659515436) (lf 1777753) (lf 1777753)) (node (lf 2089211) (lf 16845553686) (lf 2089211) (lf 2089211))) (node (node (lf 101715094462601) (lf 100063880175670) (lf 8560262118987189125158) (lf 101715094462601)) (node (lf 35737953558581) (lf 6641602571436743295004) (lf 35737953558581) (lf 35737953558581)) (node (lf 12986944728738600517712) (lf 900818887158333492) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3391773) (lf 972868789379727398) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1122439) (lf 3260771) (lf 17180983304) (lf 1122439)) (node (lf 96218610196615) (lf 1144001176435408926) (lf 96218610196615) (lf 96218610196615)) (node (lf 12953575599) (lf 9371729702649489375262) (lf 12953575599) (lf 12953575599)) (node (lf 132506789388489) (lf 1144037459110920276) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 11611119757) (lf 734172511369134104) (lf 130851816718356) (lf 11611119757)) (node (lf 7315234853) (lf 14362476630) (lf 7315234853) (lf 7315234853)) (node (lf 15906611397) (lf 100066832859176) (lf 15906611397) (lf 15906611397)) (node (lf 7584161873) (lf 1130531059214909452) (lf 7584161873) (lf 7584161873))) (node (node (lf 1237015) (lf 11275624488) (lf 15570108496) (lf 1237015)) (node (lf 64324987297813) (lf 864774696976515096) (lf 64324987297813) (lf 64324987297813)) (node (lf 1008925627905540248) (lf 9371954890327439704108) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 9445881521099197104318) (lf 11007123492) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1286299) (lf 13422362691) (lf 1153049060304551992) (lf 1286299)) (node (lf 106115288719513) (lf 7084360458003596869660) (lf 106115288719513) (lf 106115288719513)) (node (lf 876611) (lf 9371954894725486215220) (lf 876611) (lf 876611)) (node (lf 3211559) (lf 1130522266074546232) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1106053) (lf 3522875) (lf 138003205521488) (lf 1106053)) (node (lf 86441664369572064459407374) (lf 16107044931) (lf 140753998102608) (lf 86441664369572064459407374)) (node (lf 1548467) (lf 864776898684125212) (lf 1548467) (lf 1548467)) (node (lf 7852630117) (lf 123157516910646) (lf 7852630117) (lf 7852630117))) (node (node (lf 92918464454789) (lf 3277173) (lf 8707908112678497615880) (lf 92918464454789)) (node (lf 57727112241161) (lf 1144008873016803372) (lf 57727112241161) (lf 57727112241161)) (node (lf 565315) (lf 105563719991326) (lf 565315) (lf 565315)) (node (lf 68727060930605) (lf 139654083887216) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10671480967) (lf 83571205759000) (lf 972859988790345750) (lf 10671480967)) (node (lf 25841409253391) (lf 6715326495137909162008) (lf 25841409253391) (lf 25841409253391)) (node (lf 16309182611) (lf 139649252048936) (lf 16309182611) (lf 16309182611)) (node (lf 68727329169461) (lf 1044920335231418382) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 100615985488019) (lf 11678277678) (lf 135256305746036) (lf 100615985488019)) (node (lf 9002857884217955877012) (lf 131951596797976) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510321749) (lf 1008901980485746734) (lf 6510321749) (lf 6510321749)) (node (lf 3375365) (lf 15973179502) (lf 3375365) (lf 3375365)))) (node (node (node (lf 1409392645) (lf 3178833) (lf 1130538760896692312) (lf 1409392645)) (node (lf 29140078370853) (lf 900803498022076440) (lf 29140078370853) (lf 29140078370853)) (node (lf 4362575925) (lf 131951865233436) (lf 4362575925) (lf 4362575925)) (node (lf 9003074085041038983332) (lf 105561438453824) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 2885804043) (lf 3359103) (lf 134149814779916) (lf 2885804043)) (node (lf 128104447402121) (lf 98965711192116) (lf 128104447402121) (lf 128104447402121)) (node (lf 15503909065) (lf 1008893186271871006) (lf 15503909065) (lf 15503909065)) (node (lf 13503584177088541573166) (lf 1130511267736879112) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 14161191059) (lf 756694358199435294) (lf 129753378816036) (lf 14161191059)) (node (lf 7583686697) (lf 8855211858086892765208) (lf 7583686697) (lf 7583686697)) (node (lf 14564384979) (lf 810742499248603180) (lf 14564384979) (lf 14564384979)) (node (lf 135805995245751) (lf 828747553519894548) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 48929945346069) (lf 1144013272338382900) (lf 8781713118765142343716) (lf 48929945346069)) (node (lf 135802102669479) (lf 86871887822876) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101321431) (lf 8855256909476329340980) (lf 15101321431) (lf 15101321431)) (node (lf 3211535) (lf 1044925283906158628) (lf 3211535) (lf 3211535)))) (node (node (node (lf 13221798021) (lf 3440987) (lf 8559964864919107715080) (lf 13221798021)) (node (lf 8412490009117514285188) (lf 1144000076923781148) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1564735) (lf 7084324430306089467934) (lf 1564735) (lf 1564735)) (node (lf 2023655) (lf 117661166649416) (lf 2023655) (lf 2023655))) (node (node (lf 95118293049483) (lf 100065222352950) (lf 8560027918612425900046) (lf 95118293049483)) (node (lf 11611234443) (lf 1144019868133081152) (lf 11611234443) (lf 11611234443)) (node (lf 14564270277) (lf 95668786282536) (lf 14564270277) (lf 14564270277)) (node (lf 17114718383) (lf 698140415009931276) (lf 17114718383) (lf 17114718383))) (node (node (lf 99516071190675) (lf 89620801880094) (lf 127555697705016) (lf 99516071190675)) (node (lf 16308936883) (lf 810731501447970840) (lf 16308936883) (lf 16308936883)) (node (lf 53332287348809) (lf 900814491796176940) (lf 53332287348809) (lf 53332287348809)) (node (lf 14020088513050675347516) (lf 882790749182656534) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 119307280490633) (lf 105558753960000) (lf 1153049059096592422) (lf 119307280490633)) (node (lf 35737953558553) (lf 7895981168451274506268) (lf 35737953558553) (lf 35737953558553)) (node (lf 1585320401323098192) (lf 963869282075836468) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3359007) (lf 1130533259983028262) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11208417415) (lf 3178857) (lf 7231871349203642138632) (lf 11208417415)) (node (lf 127005875364007) (lf 864783497096069160) (lf 127005875364007) (lf 127005875364007)) (node (lf 12819292319) (lf 810734799982854174) (lf 12819292319) (lf 12819292319)) (node (lf 1080992019110461640) (lf 1015892) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 25840603750407) (lf 774708756306296856) (lf 1098959680724140052) (lf 25840603750407)) (node (lf 130303739125925) (lf 131951060025456) (lf 130303739125925) (lf 130303739125925)) (node (lf 15839494340) (lf 105564391079976) (lf 15839494340) (lf 15839494340)) (node (lf 141303419347177) (lf 1130537656284774412) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 47832447000599) (lf 810742501865848876) (lf 16509747280) (lf 47832447000599)) (node (lf 93091568025198314593222676) (lf 105563317338136) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 123159866572952) (lf 1144008871808827436) (lf 123159866572952) (lf 123159866572952)) (node (lf 141304358772929) (lf 12349300792) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 1286173) (lf 131948912214083) (lf 1153056756886061112) (lf 1286173)) (node (lf 101716973658265) (lf 8264952078723155656732) (lf 101716973658265) (lf 101716973658265)) (node (lf 1892581) (lf 12080611380) (lf 1892581) (lf 1892581)) (node (lf 3178801) (lf 1130537659237564472) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1138823) (lf 3440961) (lf 130852286480464) (lf 1138823)) (node (lf 999903581552459918) (lf 17046986878) (lf 1153055659521900632) (lf 999903581552459918)) (node (lf 1564851) (lf 9371846795140289593372) (lf 1564851) (lf 1564851)) (node (lf 7852564517) (lf 12214829110) (lf 7852564517) (lf 7852564517))) (node (node (lf 92919001391241) (lf 3252619) (lf 1153049057083326472) (lf 92919001391241)) (node (lf 31338833158153) (lf 95667175981102) (lf 31338833158153) (lf 31338833158153)) (node (lf 55531042054213) (lf 109961766567966) (lf 55531042054213) (lf 55531042054213)) (node (lf 16175177963) (lf 698136016694919176) (lf 16175177963) (lf 16175177963))) (node (node (lf 79724190736521) (lf 756694358065217564) (lf 9002983967960930648086) (lf 79724190736521)) (node (lf 131404458746023) (lf 9371657641756916432920) (lf 131404458746023) (lf 131404458746023)) (node (lf 64327403610133) (lf 8264925065921484406828) (lf 64327403610133) (lf 64327403610133)) (node (lf 16443654324) (lf 1130534357884059662) (lf 16443654324) (lf 16443654324))) (node (node (lf 118208171532423) (lf 819754099167117364) (lf 8560036937906308562980) (lf 118208171532423)) (node (lf 65424767508531) (lf 139648178307096) (lf 65424767508531) (lf 65424767508531)) (node (lf 6241820701) (lf 1144009971320127534) (lf 6241820701) (lf 6241820701)) (node (lf 3547567) (lf 16846340214) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630683653) (lf 3342673) (lf 1130534363923857512) (lf 4630683653)) (node (lf 88255274414894044227608610) (lf 83572548403224) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 4094074925) (lf 1144000075715805212) (lf 4094074925) (lf 4094074925)) (node (lf 7047274535) (lf 117660629778496) (lf 7047274535) (lf 7047274535))) (node (node (lf 11476787339) (lf 3506559) (lf 9002749775282748817420) (lf 11476787339)) (node (lf 128105521160329) (lf 100065222492214) (lf 128105521160329) (lf 128105521160329)) (node (lf 126458200129670) (lf 10604216350) (lf 126458200129670) (lf 126458200129670)) (node (lf 132507192090799) (lf 1044920334828765192) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 7748434236364146507923) (lf 864780749256523806) (lf 17181212708) (lf 7748434236364146507923)) (node (lf 7583834157) (lf 6715398552731947221016) (lf 7583834157) (lf 7583834157)) (node (lf 122610110881943) (lf 8264961094718503436332) (lf 122610110881943) (lf 122610110881943)) (node (lf 1144050111280365782) (lf 972862741596012564) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 31337759285257) (lf 900819985864613942) (lf 7231952430489609371686) (lf 31337759285257)) (node (lf 135801968320663) (lf 7084306414808068325404) (lf 135801968320663) (lf 135801968320663)) (node (lf 1827031) (lf 7379562419573154644020) (lf 1827031) (lf 1827031)) (node (lf 3326223) (lf 1130534359360454692) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1543577607) (lf 3375457) (lf 107761266884616) (lf 1543577607)) (node (lf 30239724216359) (lf 810734804009386014) (lf 30239724216359) (lf 30239724216359)) (node (lf 8523358271) (lf 8855211861385427648542) (lf 8523358271) (lf 8523358271)) (node (lf 62129453998121) (lf 139651399532616) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 95117487743109) (lf 131952335257712) (lf 82473304375316) (lf 95117487743109)) (node (lf 15771984011) (lf 13422952520) (lf 15771984011) (lf 15771984011)) (node (lf 14564270217) (lf 7896017203845363302440) (lf 14564270217) (lf 14564270217)) (node (lf 62129856946257) (lf 747682759690207244) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 99516071190661) (lf 783718705078321192) (lf 135252279214136) (lf 99516071190661)) (node (lf 8929043885775664726162) (lf 98966247473176) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 53332287332377) (lf 1080958476085788716) (lf 53332287332377) (lf 53332287332377)) (node (lf 14093884496544902398014) (lf 1044920335768289302) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 972861642219094152) (lf 12886237248) (lf 972878680488017976) (lf 972861642219094152)) (node (lf 31339638497305) (lf 7379481341585722294300) (lf 31339638497305) (lf 31339638497305)) (node (lf 140752589668572) (lf 98964368687156) (lf 140752589668572) (lf 140752589668572)) (node (lf 3522847) (lf 1130537658029604902) (lf 3522847) (lf 3522847)))) (node (node (node (lf 9740061028098481635332) (lf 3342697) (lf 9002758780282980319240) (lf 9740061028098481635332)) (node (lf 8486322021408760414342) (lf 11275468840) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 17114325151) (lf 810734802667208734) (lf 17114325151) (lf 17114325151)) (node (lf 1080992019110232232) (lf 123159664394326) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 96216999387275) (lf 810731500307120152) (lf 90170020102166) (lf 96216999387275)) (node (lf 130303739076749) (lf 139647641436284) (lf 130303739076749) (lf 130303739076749)) (node (lf 1958111) (lf 1080956277062533160) (lf 1958111) (lf 1958111)) (node (lf 140753663525096) (lf 10403037198) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 47830836371463) (lf 94563637493795) (lf 130856380121176) (lf 47830836371463)) (node (lf 103916265447573) (lf 1008889885857841176) (lf 103916265447573) (lf 103916265447573)) (node (lf 104576584825608356753915930) (lf 7896026214343152943150) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 141304291655872) (lf 13154345028) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 103914386137229) (lf 8322187331) (lf 1044953867785797712) (lf 103914386137229)) (node (lf 864792845495992472) (lf 9371756723147742019612) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1925351) (lf 8265006136212335362102) (lf 1925351) (lf 1925351)) (node (lf 3277107) (lf 972885282054144068) (lf 3277107) (lf 3277107)))))))
set_option maxRecDepth 524288 in
private def p37293 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x140c0944829a64620a20ffc1ff02d54e8602a93a0a5b7193c96d53a189c612ba996c22703720e849968086a73f0c44133539d88fe4e6e2e492e4a73321f4333480b87420db4405936ea67f19443b2933f0a7f181436c453b8a7e14ec2c953978626099a9cac6ad0c0a1c6a9c9c4970c3a146c253539189b64c4a9c7c51d094d4e362bb84b10ae14e2e0808126a71318c498a538787524dba85ec033005e42f23d4c85d0f514e160e8806b01594e0e32b83c980de12fa1e3c3c7083e0f229c0c6250cf94bd611292f4a6ff1c6c1ab871ea6df089c9b7537d88e649c29bdc1ab0352006c08580a8a6f3089c1d1829504d24c6c33447b9913e1ee29bbc60126eb150c25f53738036005c0d25371802e069a9b7c63f00ce09a29b6c88d0f8d0e6615f84e9015d0e561cc841707294a7603d929ca6d716e42ef53698b8a1b143b452ab88fa4aaa9b3c1ad1b96111c69441ad887a10dc21c8d36835306b401081a8a6cb4d949b39135053e455a9b3c2a3055644b29b2d06520ba0a8482c5363a33244fc1b790f4a0a34144835836f20b14d86116804f04a544065af83e11b91437e86f90eb22aa06d488150dfa202439c0de90dea203070c0db9100a6bf04d40b147238e2e309a38fc7230bf61c7a9aec02501b249329adc63504b54d6605d80f0843f106c20a85bd043d4d5e088802a850311dc23d8280a6ab11d41e053538c1200aa9a8c135034d4d3e2fb85f90db121fe40c887ea69b04d40b4534b817604729a4c5bf0b251d1e3a7877e8e871d0c3008746915b104c45688aaa4bf07c492f8592a68f08bc32c8280a68b168c97c45e388de4aca10ec5c7043917862f185810bc1205e2098825102d4d0e1d79341917a20264528808a67f19443b28740a55b11ec956420983de082299ec5bd0bb94cee11882d700554ce691b83f902c54cde1d18268a66b11bc2455333820e04a244bc88d112d4cc61a98432a65f08bc32a860aa65b09a4995c8230f414ca609d853b0a314c9e159865500da09f2992c0830fc71f8c991c8a90f454c8643d87fb913e1fea98fc665263b099c98dc82310ed20f642e883ca633229c3fb4ff785aa0c8a7a4cff706d23d2298bc523116221164528844a62b1394989c04b095d4c4630587510e12164a987c5cb0f094c363248678915b22e44084799915a1e64985c8610ba14c2621d84848eab16643aa5307892e1292982d305228e0a1489a5305853a0a4489553038b0e13e2980c0070195090611282408eaf1d2c3ab47558e961d5297fc6490ced4bde3a892f6a5fb125c30984c509494bee3d887e4a5f316e42ee52f78e0e164a97ac3690c2a00f412152f38c261324333480b87c61fb4453880aa5e30b5405f811ca5df04d40b252ed8b9211fc3b7524788ee491a975c74f0b821cf43b652e983da118c0b98210a5cf218c4328820a5cb07c410e52e388e61dba24ac79b0fb505b60f585d10a3e07e20b3c167003605b2249c22d009218cc1c282b904b102c624a8415092502be0588017015d4b862e9876125bf22dc42f47cb914a1f2a96ec47d0ee14b6e11783b5056a09fa96cc6e50c7619a296bc61504814b561368e02a5a7150425f52d1817e0c6408e52cf86a60f0a966c05502d14b2e962880ca59304d40d547718e9e1dc2407c88d101d226611680570055221e45388868f231e4444c4f1d9e3e3c742c952c790ba20b2962c8a90fc54b0e3828744a52f0d841ff47eb80a60e340b447958f2a1faa060c1f501811f5e94b87d6a56f4adc3eb52c18d5e0ca295fc74f0502195432c8770a57b08bc14052bb826a069295cc11b06514ade45c885ea56b046c959c2d506514ac694c85d2a55f0fe493a52ad8b8e07c408d821ea52b07bc94a52ab8e9e171436b876ea55308bc32d8280a54f113c24852a590561ec644f87b0a52707bc94947c1911a1f02441c89f11054a8e382871aa543168c27c529f915220a294ec65b04fd212645c8848a5371f3c4305299a482218294bc8b91155213e432884e909b1dd474a479b8f36213294ac5a72527113c1044009801600240008621094a090c948c82d10ba1fa2947c44d24a51f4e2d387d28ed71d3c3b5528d8016000430984a50cce4a2e41488a910f14a2619c8a9ca50f1a1c356528590062294458528385aa0c92940c64b0ced49fe16a86ab04920c0a340c5f70e8119fe33f85f70d0149f63ce88b2a4f7030c3479252a4f319443a0525b888a496a93bc8b7115549d6226848aa4e70fe4245527187ea48d2937c3cb084e0cb2936c0eb041149ae11882330865494e16a830695bb494c56e526986822b72924c74b2491499e9288484a4cb20743e7c8af0f9d498e122926188a20c0292fc13b043920064578800a4bb144429a430981da093c184525b8b421a5c3ad525986a6495e16a8451086549560f585a103f1494e19f8a8ca4a3490440e524f88a60574103524d841208142298168a4970fc40f252498b421d62923c1f1031a0872434c631095d208e45387ec8f3f1e7c41147898f1221a42fa5245826a00aa921c1f1043d490645788aca47f206c91ec8b90fad48ee45f87dd90ca1f7245bc8b9116d48e60618306a46f0fcc91ac44b091548ce2288302a46322dc45c881a8fa707bc077845504111e763ce87d2840f07bc103522f83d6166c21d81f88baf07b42d7845d042117562eb85790ba9) (ReplayFast.packedGroup 6 0x22bc9ff478b8f721e2aa1bc51d15b150d641d882aa223430c9c190db0a5a395a870d0e122160db4888480ba26a438c896913b101644aa335c8770cd319ac2f28668a86716f410d54318c5a13f2a17ce570302380a989c06f097e17dc989542d80de22baa15c04b2853189c25754278b920882937c47524dd509664383d118f9508e2e3821aa2270e841d19112a8434a2ca0d541fa636506a9f7c06b115e4fbaa0ec065062218fc133541b8c261992a0cc653097d4fbe03593ef03a212fc329931d0ae94ffe89a84c5225d4fbe0359131097e22e432993c1218a44d4895913927cf019443953c1a26a133c89953bb8c2219aa92dd135225644f492d9138a49b04d4926539f88ea0f0a9c7c0d100554dee3bc80b0a6f316f4921532d8b4a081298fc6f50cfd467e153828d233d4c762dc8504a5af195413e52bf8b8e11fc921526d8f82005292dc065114b1b8c452524d834e06ac23b85c7248522e632d84be915f193425f48a9836e4f020b6c59b02d9229e038937a914b18fc9bc48a185264cb244fc1ef2499223631f931e90eb183c9f344a5892e1292439c63f263921c631f93fe90df08bc95f486d80ba4fba432c6e12775218e030939e90bb089496b41f983d607e2106c1ed0419084e0f6821290b7169c936423f844a08fa11ec2250479090e112824283f707ac0fd41fd83d607f2250c4970941128e24b84a2842f07b410b421183da0842107c1ed041d09ae113826a84c7089c1314267844e099a132c22704c91d8e3a687628ebf1d343af48598e96496a3acc74b0eb11d6e3a5875a8ec31d343b0482589924e3a3efc8250fbd1f5641287d4902b219440a481990ca218a3c9c8190f251efe40c87be8f6720643d947ab90321eaa3fec85d0ff91e3e42e878e8f7b21743de4647914a191a401c8a51005204e45788128f2f22bc3cb4831917220c2402c8b910091e36446878c90af223445047ff913e1ffa41dc89f10750d4645483508f5f22a43d74787914e1e1a323c8750c8d17d643985f490ab21c42fa485390de17d241ac86d0be915fe42d857e9067215c2bf483190a615fa40ac8590afd204e42a857e89db20d427647ff906213b23fec83309d9104e40a84128f2f204c20943518ffa0d423c6c7ff06a1010e3cb8042802b1e3400a478b8f1600523c3c78700291e3e3c780148f271e4c00a53958c564e52a0bc6050d5950562d2933ca6ef01e49bb439983b60e62140c22f05014d6e116935aa64f08bc99353698e9e4da297ac2a125e9504e2379274a5c71d3c97152d180e64b4209fc1f3027d1c3e3a8870e85c308c417047698e9e1da23b6c74f0ed91dbe3a7876e84fb08bc13e427b845e09ea101c1ef040508160f78204841707bc105425b845a096a12cc22d04b10956116825484af08b412b4279845e09e2346c7530d190d7e119835e84a708b4129421b83e2086a110c1f1044108660f88218a493112492453e98b8a4fa29f1c65727c54b6e03b92daa5d711e497552ed8e9e4bb2954c07b2551504621384210785503e0c2802aa8031324a0045e78bce1ad2185c2b3253909a631f822727fa09a2182c30508320c2aa06c63127211f1e0a081e08f771f1c07d888d0f75502e35a85e70cc550263728662a71f00fc9c7531f85224c7aa03c10d024d496626f854127050c7e23a925884ff0acc036822f264e195418d831f04fd50161b08168a7ef01b415993a68feb20643fa53e7854e4f9a9dec295277909fe13f83b10865129601d84a4a63b0a4411392d906264c72328c65127ed4c7e11383130dca4c7aa01d31b0cc9500601f92f325164e3a405c29510154ece39887c9a7661f229ffc29501124ff698d8666a6bb169c9ae53a7845e4e9a421c8af10854e3e24b8613271d4b0e32c83b72585129e24b84a6a7f7184433353f9844e09a29dec2270c7e4ef29fbc7650e7d4fd631592a2a53b08bc94e53f38062070404253f1822600aa9cbc227272d4a761da929ca7df18fc9cf53ed8c2618ec3728664a74f19649d3487f8f5621fc33253eb90fe1eaa9f4c6d725b94f9e3758664a7b307549ec52d3a65601fa2a4c54925a54dd603c9374a7cb14042c953e380f2152c25f400d801a03ea9f0c055095d4b862d692e090d715745c140118c821a0c398889d114622a440c886b0f9217d40088182910322a444053df8c3a148438c47b5914e1ed2445c89f11154eee178861927754f763f68342a633089c98c53db83ae4f6602380aca743189c9d053d78ee64f562dd85dea7a7043405748119172204420953d18f8e22343d353a98c9a4ea29e7c4730eea12429e6c451072d4e7e113828f273d4f2e2399236a79308bc94e53c7839202b29e2c64b0cf14c6613383450fdb4c643f653c388da0f0420b848aa757193c15b84e789ce4eaa9e0c03f0a3a04bc2538183104e1f0e45387c2a77f0e9439853bd874209a21bfc37f06f610ca044c22701114eee341869ca7730e1c0b3421d843a4d2a9dbc12f03054dd632684dd26e94ed6301802aa753189c9d452d38a8a164a1dec64b09ba4b4a1ddc3bb077a10ca9d9c81911454ec6454886b0be920b6117827e8f231e4441653af8e62224c44dc8a711354eb632684d92757189c33e5337800603ea044c645266d021e043800101114ea626c8676a74f0edc13f52c983964b229d2c10d02514e8e3e787d8a647)) (q (ReplayFast.packedGroup 6 0x9141c85551889a54b2aa7c7110725097e12f83acaa9b159c97c554b80e600aaaa1c5a52a85552645988190b99551e35480e7060d55161c3871eaa871de49b555418b7a491aa92c47b2a4954fe235875f2a7b48ec109553b81861a3c18355398e5e3a0aa9bc14703f10dd69428374aa6b109c181553388e61ddc2485531902a22faa97c8450a4554b62378490aa5711bc19455298b4a430aa93c72f0ebd07f60a881fcaa4b04249bc552387f202c2a90c1090651213e42788beaa3f038c104523588da0f9c91a551d80a6094aa8dc46b042e1d7ca8cc16f0e4a0f12a8bc26d064554563148254a5271694949551384aa094c2fb801704f954462d28208aa1f11b41f7848eaa1b1884a51550b83924d42a7fc29929fd54260248256aa0f50b42708195015950b6270942caa0b52f41b592caaa07017403f5501837e52843f18086a9ff0104a5e9291272549160389244a9fb179413354fb84b603bc0b3545580e65152992c033264a5372a7cc63f0c2a53de3778664a1b7148486d545180e65142a7ac7a910fa53ce31f866683ff01340ff816b24d64e3aa40c03109965202a78c04f04ad53be2698668a9db0da411e54cb8c6a532aa75c7f309821ea404154e98536187c1b7807f0fc6090aa60c053298150163109404a9cf170c92141ff809a07faa72c63500ae51e2a71c0530c660e3412c54e18dde19a2a6fc4d7095d537630a94a2a9b711b493854878f52521aa6cc81d0909535e34582e0a9ab00d404254898c2a18ec37294892945534e01794d180ba020aa67c2ad253953362a184d71171532e02b84ae90ff21fc041453d8a7a14dc2c947c18f82090a9ccc7a9273153260e28086a98f1884a4054c580aa21a2a3dc2b128f54e5e3219396a98720ec3d254c1857618a4a5fc38304b152f61b594bc8d73189433b46b78d6e17ac35c54bd8c3e090aa5dc36919b952e63109306a96f0d4c1e252cba5960f8a3e0c7c102a552d631394b389c619f2a58d32b04cd52be32694ad89ba19f2a55c64f0cf952a632d827c85f70df417d54a780da02b2a52c7870f5a032aa51c03905da0902a50c03f06d2090aa4fc06707424fe2a4ec8451065526e3198258a8d751ac43c549986a611d41e2532186864c84334549788a2494aa4ac62929271384a48c64d0cf9523e0c4813ea91b01ac0e780aca9170af4024806d28f54c6e3148256a5e70a4486b931b25e5522696288790cc9521e43e8668a90b028404f8cfaa9070104310948106d220bc3ca8242a9031474253547d853a1324a3e547f80ca0c4431f931885f70bec12951138c92444aa3ec62104824a44253547b8c9e18a4a3cc82d04fa096418f8256a8ef18d412c547582e21e1aa39c44d0916108418354718c6a095aa37c04904a551b62df8504a8d74b14121546980de138405547e78b8e4b923e0c7c10fcd519e0ae946588a6169c103546380821854a30c66510f24a7c98354058082501412153838c7e4e0aa10c3b5255250849e4545f8c7e0a5c13344a3807e128aa2ec65b021a09f2a2dcaef15e251662a88ae8a8af1aa437c54558642514e32a92bca8a30c8496b542184da046c0d450c5a842443a335c3ef091504b609690c485f30be4344866a891b11b4246544f8ba2204c43052cd826a4b32a26c353071d512e32c827ca8931564577544585ba182a945c329084e0b6c015813f0b12141289cd28b0cd143fe09f802a90f71bbc898412d825a513a405c68b0cd702f4170412da89244c4377866b1016130426d9445025a143c41d887b0cd20a9c89786130cc218f489693f7227904b626d865b00da51449e4827d08ea0e6c377822f225e04b4364943e825b184c18684c1289644e419480450c760b6c330802b10f221dc096929f0f6a1f0c41290e3249a43fc03180fb0006129c2af944ca8a3130414186ef2887510c33454458cd601b432d880b2262029413e80a10dde51143648af4a89f202c26f9132a89b15440c1544b8982136c89c912f214e1b8ca1a910ea893202c2709134a88f4a2c33054458982136c89c912f0c76184c3309443a1a221eaa20c473092119ae33590c4a54b186405a803b05e2032c9529306a87f2e5c2ac8e828cd744ac40584e11016130489893050cd644d2a1ec6490c461bc433c543b8b4e430aa1ad4350a15128e28e84a2a873188c33c541f88f210ca9ffc7cf245d4fbe20c8208a7cf183c374866087670ecc0d553bd80ce4ef29c1d41d0dde507a335d41d0dde208c335525b8e121d128d2c5c92485467e3098666a223168c27b5109815a0114093480ba212202a887c03b25f9442603688b8a1b71874253480ba85a202a86cc82327f1202e86293ef101601bca0c9108a1af0c4413350d3901e00523c5c78b01f5202e405857321a54356325867ca1a744c403788af2781434641d850aa187113c10348a588ee0862405c80b27de44c40379383115e22e4a0c90d503b6443c86190d321b6435c86890d900ce2292887d25b225944361aa813ea1ab4fbc40590d500de506445c88af221344240319135225621cc89c5109a21a44249f3910ea1ab444486a519b8d9219fa405d13110164ffa889c6f50ced438615b806d0155202e9f7913100de4e0c45788b91016075c9e0480b83624f040ed938910164382885d19f234a0a448cd50e1872a0f1c885910921c2444c6dc53ff80de) (q (ReplayFast.packedGroup 6 0x1b94176829d29ba1f943fd962106863a7c1868f69825604727a8c1f303ea135415484cd09a63fec80a8ee7217a407c89886e505da53743f287e90ff61ea41a183131f9608bca66802b1eb60154b1a8f3c9d9b40c49f68ffe800f3a9c15480072c1e3da47758ee70dde3b3476d80331ea243443d24f698b0e07d40f993211ed14b0eb218f569ed33a9c0038f6f1ed24b0a9dcc3b505954c960f9858703ea4c8644c84f8a5870aa4992948900ba40c42818f129ed30aa4a6e932529121fa402e805f0f52021c0d896431eca140c77d4f51810e020c0d8805f1ea13b3615481f303ea08b4317889900563b9401680531daa3b34043963503623d46b218ed69d9b1e8c3d4929f10fa436c9f6941b1dea3bc431e863f0d0e3be476f8705265d3b26b11941a90f7140c0924661853a53721c3c5412585001e0f981f5070e001c74d8eb511323aac14e94dd258a21e40fa81f311323aac14e964c800f3df415481f303de07d444c80071db61854019866110f221f496287a90486021c1b081b10376070476b8ed500aa4d7a330c6690dde3b9a003c00703ea07cc44c82a9034a1ea443e887b0cd1069601781f303e2021c04181b1038a06ec0308fab1ea206947d34007805e0aa417694dd264a1f9400387b101950e1e33082a9070e1e8c3d4929f10fa591c33443878cc20aa4b248387253e21e433493ed0dde3b9c80f94d30a063c3a1c3c2a9006a127441293931eee021c04181b1070e01840f78fdd27723cca1c3c087037606c40f981f5045e3b24156838700b200aa1c3c1ef03e20e1a764c1ef03e2021c0d881bb1d920e1ead28167070e3da2764d29d1e551986b2486131d363acc01d932105060a741488eab1d5e198441293931d46538c7644661a74e3b3431e929f10f2592c3305321ac9e18e431e863f1d9a3abc1db93a7257a0ab41868eab05da537499087e9258e591ab27c03b0c2607cc0f78667280221e4751929f258a4e4ca868ec91d560e1c029816aac93184c0f981ef054e5924333940110f221f494f92c50f52532474d8ea3007654349c98eab1d92014c1c6816aac930a9cb2487a310f25324b26c6692c971bbc75c56498c7e0a9c0f981f5253e4b1441296470cd221f43d494c91d363abc751950d045e3aac029802aac8f184c3778eb9006a4c1ab22c687265d590e0f981f10a86069ab20c63d0ccd58fe1278300a6a707cc0fa9352ac7b0a4c0e28084a76b07cc0fa93b4ac77188cb1cc6f10ced58de0f98423085207c40d381af03a60f0aa55c62709c652aa36ec6dd0cc558d602f81b300fd58ce05a80caa86b50d49835631a60e20a40414885910a4b1c983562fa58a1fe2b16d62d00ae012c755562d9d6a01247d7562b876a4dcab14d009098e407a980d30100fd589e0f981f1036206fc0d98fab1ea206961da81a4ac4b16bcaf25623a7d6020a9dbc05f03664edab10c3150685587e327827c8fdb0c4c321806106861fb4133561d89a63fea78ecf1d062a0c447ec4f1d8b1a161c2c88f0506263c72b0dcfc706223c2ab0bc1f303ea585ab0cd32b0105585e116802aac2b11742425613ac260a1414d8eaeac273e9c1478eaaac23584414e82911f4d58467db82851fa5583e2c384fcac1b4b1443c8662ac1707cc0fa8975005558260ba820ea9cb196c03d94e4ac0f157456f56058d3e1a9430556038b32499c3ad56019012207aaffc231045e0c8aafec59b2a6d57ee25584eaabf306640cf802aabef16b43a681eb0b36204aafac2db065157ce23b85c303424b92390c6010bee1c82af8c477031a0862af7c5c3031e086aaf6c5c3031e4b92af5c477033a0862af4d29b0ba1579e075820aabcb084caf1d2b70ba1326e2d685af193557861368326abbf03cc09355dd811a04a2aedc5110aaa149aaecc5812b2d0dde9428376abaf027c09555d584de0b02195c6d7064f0cac2108326ab5b114cad655d3821a1b2419455d18dae1e02ae7c7732b8f1b1cae355b18e7a56c2ae6c26d2b975044192556daada561aae4c4790e89571e23e876eab8b1694927532d82824cb2ae1c0e50409570632c827aab7f0554adec515027d56ee2379272ab73112c1fa848eab6f01cc13c55b5a7c622e41e15593ab2622c2ad9c6b12b5d56c60ca83c4ab5f11ac2da8760ab5b057410155ab8c5e095aaa7c1412a9d56a623792708a7f180429f55a78b4a4f52ad2c3b500ee4aeaad1c44b2a594f563bb93d4a58303cc96042558c5e0952ad0c5a526d5567e2d193d6ab3b09b4192559b81ca4a52208c41105ca0dcaaccc71706e9565e364810d0a0956562db85deab272114293559184ea4d52ac7c7350e761a8635386a10c15563604a812aab17117c3af466b88da19aaac4c10d0645561e22187170eb114d64278534ab0b0fb4245555b88aa038c101815502b6022c04f933b2ab5560e2d185dcaaf7037cabd558185aa043436b847d065155fe122838eaafb1ac43b0557b81a600aaabcc101018155de12282c0aaeb0d4c1c955738bc217742dd877caae313e4ab7c62d095d55b640a88b2aad71c940b783c6aad3039c09555678ee617821bac44306ea1d62ab2c65504f5558e363847d064a01cc194555d88aa5572ab0c8b70ec1557e13a81050645211e3ea8846aabb1694a8f555b81c6080c183830102b655663178258aaaf11242d0868f0eb555560ae8392aaa7) (ReplayFast.packedGroup 6 0x534c05a902381f21e8280ac28f062206e41d095032656098a7cbc1f303ea08bc03d802a9ed313648894f6583de161c0fa80f100a213da79fc2890105089e32186e3098a0a2c86240f9844e1ed4411826704c603e42f681790f0d3cde2da82129e5f183c14b86649d933ad47648ffa9e53407c9cb8fca9e071684224875a9df348fc2424ef580f652a2778cf8f05223dca775c28f05523f4a772c58d0a093b8e1888a729dbf198476dd62f06853b5618993dd272d054e93681528f4f010431087a72a1921ee2fe802a8f4f4a4498340078b0e001c3d3822f10f53b16024961696671bdc33c47bd9ede0a647bb47a7800e583c216841b08464c941808ec50f7a0c943d382832c22188ca4947a796661e9c76c4b339666582a3dec5030f793b163de8503101f3dcc1898f968f7b106c216932506023e0cb07880f0f7a3c747728e9b00720bb475986610fca1fa43d892c71d8a443cb0d4ec5ac6618b494386f31e513ace78b83111fa53a6e7d383111e051ef64078423085a0c8c20d93250602583c0f7858d1d3625d449182ed018a3e9c78180652606141407d87bd0fe6233c7d39611283a3eda74dc0070b0e21ee43d84f896672a1404b8cc490f707cc0fa804b0055203e00381f30b0e07d4407802b009613e2407c423085a0c8c76f8ed30622049c46847a785da3dba2f3c42d084607d40f8811d0a060c921f2c10d0249069631186f125fd001e0038f8f2c1e3b940d24215856a50f20d2c587034a13e20f4c1e91ffe131c80a41e9899613447fd41a5ac1e188c0fa81f30bce08bc015842d08361634214889909b2015418088b90a0a21ec74d8eb31d8a42f41c781e927c6078c10a8b3305da44c47d881a51f7a1e9437390d083d342f4775841b08520e3c45c858d084616443b8854d02de07a4954839b032a085459982ed1f6206947978fab0f4e589c4078b4306620f92599c1ef17a634ac599814705cb3cfc0e28f36842b106c214838f1db63b5477181bf06d22d520f4c1f101e607a40f7810d04da298c5268a8d155a2b8c55e844106961d3423585b505ca0852775d4a91daf043453c4ec58b1a164415a929d1d7343542a64eb383ea07cc117802b00aa136444c865b0b1a108c1de87711d660ad4a594eb383e203cc32d81e9083607bc214838f1d3e4af40868a63149a2a345568ae3157a11041a5874d08d616d410982e58fb21e5c17282e71db53a6eb0785e7083610b40fa81f311320c0443d84d9117214a4117802b00aa00b432d8e9b1dce3b6c76a84d105363bac1de93751df23b5c02f812f036658d4a7487a11dea1f0c9c08183056a0e947714e9b8b1a136428288b903ea07cc117802b00aa2264016841b08523a6c8988f3d05da3ae480a81c11d664b6c1c78fe906d22a1c597810d032a4aa2759c29b1eb658d43d192c529da3acc9d64eb98536196c9ba8f5b00be06ccb1a94e90f46408c962938129da3ace15a8fe89d37136445c81f503e608bc01580551132106c21484d11d364aa4a5482b5071e3a7c7d88f3f1fda0bb40df8369165e3a8e0ca81e29d3f108c21483bd26ea0f1274dc10d09b207d40f988990c46196c54a82ed1f861bdc33b487b83ea07cc117802b00aa226424e8e9b1d723b14b1686e705da4eb4751841b08520ad4759838f06d234cc37b8ed08bcf07cc0fa887b1d363ae47578e9f1de23b1418986430dce4c0c44c8eab00720bb41a187f90fee4b1444385e704813bc6b1093029dcb161c46784f89d3f07cc2c381f51d3d21ee0f9858703ea21ec74fd3212c2521ee2c384f910f63d9476f806103e607d444c96211d3e3bc4041932b272d21ee7b28edf1dce21ec0f981f5098e13447728eeb113258849d093751d3e3bc476a8ed703664b4a7b2c87b03e607d4017903d260622647b28fcb1f4e13441768fcf27424dd47998f5300be06ccb1a94e90f463f74962823d06c21c7a7b2d03d10f64c0cb10802f00c23da480f84d1206258741de937500fe41347b287a10c8a0ea486c562190f6233cb07561da0624e849ba8f4503663d927b4c42d03ea163421181f10d5e0c947b48504a9bb3f2c2638fc6a5a701849699396a07b161c27c887b0c9a583c21681f3083607d444c84d90602233c81e806129b940f60fa81f31132188c81e94dd9f963f647d386e705da354c37b8fe2a07b00bc04187a510761e8441193970cee1b6c285901e919f1bc49d4487b800e10b40f9841b03ea3bb475f90191fa60a3ca6e903d119e400c44c83011f6e0b14176887b14e1233ea6e903d00c20a3c01784c701061e8c3d0929f10464c1c2f28863119d5376030828f005e07cc0fa86e706264e5c3f887f30ff61ea41a1808305da131c7db8899200551d60908a72a5f707cc0f78053070607640b14ad18836108c2454aa395464bec545833315a14bee198833915252a8e5428aa3067e2a6a85ec29b054a3eaa7a8d2fb01953a7e019802f1db5233e2818f16844b0ac433c40079ea2001c0f981f51d6a22641128e9b1d560bb401c829d29ba1f943d885032c663a7a112c41b085a07d40f980071d6a22641808f51098207c426a82a909a6405477390bd2262089417694dd0a0650643f087e9024a3c3c2a187a9119e296c05a805d1eb651d4a814f51800e07cc0fa8f5111323ad675a84cd2c393ad675c84c51d693d4600381f503e23d4474d8ec51d56)))) (q (q (ReplayFast.packedGroup 6 0x8569839291048107a600b800700a203e47c9842d0846193410a825d03d20ef49ba84dd2c760c941728f83098e3df2172c429084609741e5880f1f3a3d341d48d7c83d31934027804d00a200b400e80171f26188c0f482e4870f020c3d1929f297107a602881e900c200b43de80830f461e8494f8823272e4c1c0278f930c423ef431186870de203b435642e583d201843de8f931e763ebc7ff838727e64b4ca7487a12012403441186870c161c14808864510c6140c78542159f2603e400b80070186013402782e51ee6129c028802d0f7a1e5410a8a4b0382021c3d1929f258a128c7f294c71f55128e00b800700a2013c016882f09463eba417c7bd1f2620bca7694bd05c640348098a638dee4e52525cfff1f623fb4436c6212a0120be31094a0904b20945188149149520960a8814b144d085600b87bd1f2610b40f78423056a08549e48ef50652517453d8a450292054451583eb14e91e5600b8007009a3cb2253c64d002e188c20d858d084610a41de84dd2c76129c3b88505071e3a7c07992a9021a07c40f78ae3149a298c55685b508d6110410987d90f9e07ec2cf8ad885cb005c003805105ca537407c8017000e013c0268051005a3e4c31187bd098e07a479e913126ea129c3108f5b1fd258d43f194a0894f0ad4a5742e5802e001c02680511e763f1c172838783820e1c7ff42e5802e001c02780511f5e013479d80f9098200b43de81e9115e14a432683bd26ea40447ab805f2c6a04bca7487a1201a1f0c9c08183056a0e947f240f980fa3e4c07c82e509e63ad47c74387836206cc9614345845a013c01542e59f1e03e47c9834505ca00d477342e5868a03e41728387094e20ba1c3c0f9068a0b941c384a79f2e01447fd4387868a1e543de81f303ea0e1c44c9131203e3f2c30a84a68f2b1ef402d807b00ea20947e542e585ca0d143ca882f9f9601843de8503104b3c3cb0c886c8f2b0b9424e83450f7a0e1a253c06111190e1e03e901f0c761b947e580611d910b963de80f9068a3e4c17287a3253e3baa172cf97009a013c30982e501060e1c28193ed203d0e1e02e8f0e868b03e43de8eed1db2005c028804d009e3acc3778efb0a063c5c30982e527da506c7de8f450c7a54048268ff3076e4d1c1868387105620bc3fd87ab0f2a0d140438243090206c494b4387a7da436c4129049070e3b32172c01703e221e443e929f258a1ea42538083010e017c0d88f211e5658acb2182e49e433c84b134f1783e23ebc79d8615201218ec332887910fa4b143d492f5010e58d47f281b12c563d5a77dc6ef00a2013c02687bd1f263bec7d78f3b1e16185402e80830f461ea4962887d048619941b7863d0c7640348088f1720113bee37787bd25fa07c4417929f0f5621e404180872836017402f81b10c7a3bec79283bf26e53c860a582429e2f1a1c382862b265d3ace07c8ed9009a005c77687bd1d66020c043806100be06c47998f532c8607047e74eb381f23b64027804d00a2007477687bd0f5221f478b8f210f5221f43d1929f0f7a3e4c7e38eb31e661bbc343865321b6506c7ee863d0c563f84382860a9e431ef43d4887d29f13c5e7d78fa70c261bbc31f86649db33bb407c87bd1f2607cc0fa8f9709e63c5c79080830f461e8494f882325fa3ebc7e3822d10da00ac03a8ed89e4307cc0fa805b00c200ac1168fa69e2f03e47768f970f7a3c5c7c984f30f7a1e8c3d4929f10fa4bf4a7c8fc69e2f020c778c0611ee53bb607c807d1f2600b401a803300623e5c2798faf1e7618bc75782ff04b60e0c1644eeb9d723b9e2798ffa9db313cc7854ed38dde142a75cc613260d03e6003807d0f7a01ec03a80f9058a049453f4eb39fa63f649f68fc681f301f4003807b1d720b2403a807900b6005c76980f91e2e134c78740f9898201f43de8f9301f255bc75a40f99dda3d7c7e98eb3203200bc05a84d101f240ac3d092fb2c6a3d02769c07500f201ec02d87bd1da63bb47af8f171fa63acc8184ed38f7a016c03d807900ea3b642c68ed30a093b667878f5b1dce3f2c76c802f016a0c448114ed380463e4c343862f0ca6182c03a807900f6016c3de86ef1dd63c1477d8ed30c7e00bc04187a10f52208c43e93870cca3c9430887051e413bae03d87bd1db21e84411941d1ee53b66a698ed89da34ac43ad4eb9800e01d403d807d0f7a3ae47598ed100ea12d40928a789da3134c75fcfcb06223c3a75cc423000e01d4216807b064601f4a3a47bd9f260a0c3de8f771dd63bc4757807b000d1ef632687bd05063abc00380172636188c35486789d5f013c75c47bd8f7a0a0cb09864f1d5e2ccc7684eaf8f7a584c141829b0c9e3f0c599c6231665003600681829d573abc7558ebea1b31cf41e54fb7809a048a3c8c79127bd3dde3de8ea69de33dbc1518f8e9d5f3abc7e982891f6d3abe14b82a31f4d3aae757828b1d553ae631782ff04ad1ef67788f7300da3ae476287bc9de33ae41468f769d730a0c2c6859121b2076c0e7806f1d724e9c2a688b9045e07cc0fa809d00553ae686c81cf03b60a0c2c685911de2188c2708eb928594b1e08f8006a1b3436494ec017008a001a43dc1f303ea21ea86cc06f21b20a0c056929d09c2584294ec1f303ea49b6117802aa1b30a0c317825705fe42f60378006a07b20a49f947c18c3e0dbc3e05031805e) (ReplayFast.packedGroup 6 0xca2a3ec6570e8951d63a792dd0b26195c38485450e893d962c38f6509f951169359445086551c622e84591909517e027931aa8bb01cc9d3543180e620b2a13c6c50b8a11e4ac78770a83b4bc49a59262a80b11f4959540386ae10ca41ec83d111d4f7e2fd85f70e894d1e2289346a7bb094418253959df24ba29c1c06d04f14d7605f82e0a6b7093c18253539f460c7a9a3c303264b0de421953218b9211fc3b853038e32225c42952ff8da6182a97dc7350c154bce16c868ca5c7116493352e18f3e1212969c3b925c94b1e36386750df14b0e2d98212a56311540778306a53b06042d98210a52f0b5491952919f12095c02484eaa4db1c4c9d846bd8d7a1b0430550db88a6081a86bc0a514951b0e228825105aa0c0a35fc6bf0d86182a868c04d29f54316792955aa17b1d34970504d851e4b4a80ac06120293cbe31f8f2ea09310f4b01503180c258f2208c43f082140ae020947ca0470a44a3f501f898a431280cc4c52705404e00c935ca02311a4abe4eeb8b563baa806c6112c813da63138f68a01311e4ad850038b6658227ffc0312c693fee2da953e9fe7114caaa4fed888254da7f4c4512aa53f9601e94ec9fc70a74a444fe180f651721d9c039297104e609c83b29fbb019486b478d84561e321a8c22b06a11ffe24c87fe89db126427647fd89321ff27a9c5b51ea53cf62328f3c9d6b112475a4fd98b4613f27e9c04129713f3e2ce95869f9700fc86d41cb839656927e3c06b2a153f0e22a951e9f7b0154a6f42fb809e0bea7d8c07929993ebe148941c9f5711c49bc485b83de216a799c5c71e65259e31789669f13015ca3848b980f622e27bec05726b53dce235923d116e3dca7bbc4712bd93dce2da8f5304221c940b7854c9ebf11f4369827125053d6e2da88ab247a22dc1098f57862a56ba7a9c46b0ebd3d3622485a10f9e49040fc954f24913d162ce8149089207e27a0c26d26a93cf62d895269e7716d491e88b704220e943af4f3388f6046c1104f2d8cae151425f4f2b8b5a1742794d43109f13c9607195ac9e43217c2e84f1d8eea4b8a78bc78525553c4e2d5859b0ba122960d088a49e1f10541814153816a00dc0a94f0b8b6605d41084f058b7a1de42ef4eff8b8e3bee08592429de31744776d2df0ebd3bae2a8925c9dcf11d4a8b4ee58b9211fc3b64ed9831a11dc1e04ecd8d8a4bb2764c427082e09141814ec5864a0ca405d954a9d7f1144a9a83909d6b16840fd4eb380e64d1a531ca630a093a7e02a956e9d37169c1044a6380ea4d2a3b5c47d0d8e1daa525c245059526f623f942692cf013c17f825a928713bc2c949098c565912467c06128bd2286962940490f7189c9c8482f8c4e1364257480f80d604d40e481aa8f2b05d40bb8c86868b07cc0fa83448bcf15043a144a380f24f8c25144a780f2128e2a19636870f500c1334269874209a207cc6130992223202dc05b01f23a9a0d2c3f9058103e607c81a500d24b1a0d2cf93034a0e1c037929d03e616342c381f5000e13cc2ee8f97005614147c18f7d084610b419184c5098640ac7898fcf0de20c444c9850713290e1e07c929d0f7a07cc0fa806f070e00ac77f8423045e57fc4c883111ee50e1e94e81f303ea028c0158423045e57fc4af8f7306223bfa07cd29d03e607d4037926d00de179c0378007253a3e4c25181f5085a07cc211832301f23a6c468802a81f31ef41c384c11f264a74037800709e607d40f780f105c603e40f9821509c2400c7fd802b0dde237a1c3d0bd253a0e1c03793b4870f3e4c94e84f3094606941c3806f015602a47cb85e70586073c7c78f731dfe3d347c48f7d0c7e019c97942158c4208521c3d29d1f2607d40f780f10d56129a0d2cf93070e4a7403784df1f2e21ec9da80071d8a069407c86770ca106963de838700de137c94e8f9703ea07cc0158ec5000e3e4c27993b5097e150c92c842908460f2c3ca858d023e14140d28f8e8f2b001c94e865d0ca2047c7be8f8303e21e5404f84c5128626f448481731e991e56211842d0646259c4af84c51d7d194605480ab03b60b0a253c0f90ced128e0f781f505fe03c210ac04104290e1e02d8ea685cb0104310824081f307bc0fa86a901e1016e07c8f930b1a016c00380750f2a14120f4c0750bcd016e02d8f9309e607a47cb842d03e6108c0fa82e500ea140ca6e962900560c94189899685cb016c2608f9301f2193431196391dc9016e17281e90f7a3e4c7cb84f300b6129c7788f7d1f2e07d40f9802b045a128c01a80830f42208c9cb8503070d129e0f48f97094e018402e8f04894f108c0f48f97085a0c8c0fa81f300b600ac116935305ca3e4c27987bd094e203c7858fc71f5e0c440198991010612c43d090131046194486b86452021203e1168f9309e607a47cb87bd006a020c3d187a1253e208c25194b9260e3a6ca7e405b85ca03e47c984f303d23e5c3de805b00f201d43ca8f1d094e3abc17f82bb105e00d404187a30f424a7c4119307101e179453182671fc520be7ab8fc720123f9432188a0901f00d498385e50c3a099c7ee47958c9a188c37884b50ced129e1c384a71ff63ca401a9618870f3ef41c39008894f1b9c251939721a21fc2251cfa71f8e0e1e019838685cb4c0c00381e91f2603e403e842d08460b947cb80750646049454e88cf1e390b9698184d901f1)) (q (ReplayFast.packedGroup 6 0x5d1e13a8322ae8b48f445b9519084e4b0236fc6df0eb55d0e34784faae831f3c920925506da4922b9fc64f28615cf6220859f02a207e2b9dc5a102a25662b9cc81d2e6f1164242527b889216843e7924124f54b0623592c0a53b118c94e527b9d6a49ec3ad57358f9e07e2b99c05728ed5cc6312871cae5f22cc3ce8fecae5b006c01080a6ae57013ca4d5729809e01341c757279c2e3a44b69c72f1cfd4bfeb69881a8d9b1b3497f57258cea0b2a8fbc74323ed58be125962eae4716d423582109e7711ac79d4f3788d63cda08ac47b2d2204540358218ae435bf4024838eae3f0574a7895acacbb59745c9550baa163912a3ac6d728e95c76242923f25d15c6e3bf9160ae33112c99a57178d921412b8ac8ab24915c4e2e4811b2e231b5c282570f85b603640604cad82ee05cc656570d8d5e03cc193570ba7920c9ab84c6050bfe1d12b83c62b0d595c16b148760ae070b6c0605701846208bc19256efa7e25bbab7fc5c10ee154f6ad7846b0b6a54f2b7ec38f2db6095ab7dc62f0d591d8e16e860a8dab1cbc3b146cf8d9e1b5430556f9adda4d62b7bc6230cf25bd62ff86acade322dcb7896f38d5e56bab78c74d08c607b491e88b71e6e0e9c0798811059a0ca20cec19d032e00aab57d6af00ee0c8ab77c3272bea09d401543a788ca16d47a983a70421500e3a89402addb01340278394ad5f5abc19456eba0ca416c1459058a9af02fca6b55538b4e114caa956e98a2a164ab24c5c72c915b9e3ed96e58f96071aa44c45303de169ca33885b20265222b71d2f70e355b662d396d8a913522486d56e18e220504aed54f1adb653c41c756df91561d6ab6ec0f30d5e51b2a8cc5b508d648f445b9518adb70e3c3198392adb358b41045003a47a400ab6bc3910c5e52cab6ac2c3059601b495e56d3916e3d4ab68c62f250d58de0af9636ad5711ccb5556cf8c9e4af2b66c05126b15b2e2e18220ab7311cc3ba95b8ad934d2c00b9358ad8f1714b62c6c50a095b0e9289248ad8311c492156bf8b8e1412b5ec6570e81491e2e39246ad771e7445f56b988e249c2247c473091d590e35d9642891f1dd424756ab8eea5692b3cd6792d564172b43c6492d0d5ade9328484ad63167cb5856b58316508ab59c59f08765ac60a481f8ad5f1b544168322ad5b0644ac8564dac9a3912b4cc45106f25a62b35c451049e59aab3ac6550db1589e392816f2c4d192e32596750e815aae154828f238541de1469076ad53112492a56a78d521beab52c6a12d471a3430556238ef602c284fc46b0b6a588cad75075a13e0a7483a56a18d921deab4fc6d727d21964a3f523b88d648ea840d0810522427ab4ec35307815a6e3828396ad330bdc21956978b8e5a56972807124855a4e228816101d2080ab48c0a72d1a011c101568f915622dc79e568d808a029ab45c71b07215a2698686792d0f192c3b85685a5e24d2c1835683884e0c02b40c71b072d59fe28f8152acfb16cc2358f3d0302588ab3dd67b053e0a4c895567ba0b60a1c82c5679acf20a541499064acf3451c155905aacef192c3a296758bf619e2b38c18d2ce23b62b39c14103c558f62e392e52c7a490ab38c3c50cb209f40398218acdf11441278161071d59b603581aaaa771124a9d566b808a0c0291dc2d506464a0c07986af24763cdab34c2511d7d599e036944aaccb0ca419186552cc701b4416545380da514a91dd23b2b5d59862d890108d871a9c36152b988f64ae292ec55524b90ebe0b983aeacbf1b1437e564181de5902b2ece590ac239aab2dc5bf08f21cf4b2752e98b6a4ba2b2cc0ef29bd595e22c83d70909524e0a09492acab172423f886eaca710f43ac56518e7a1dc2b27c6c50ee159365c983e11a19592e3a38fa4a5731b2495c5649a6ae490ab10c6af2c41591e2df88b8ac871a7c3465641848a0c12b1ec18526ad58e6354830485bb0b74346563784960e52369c47d0da60c9432c9320ac6b4eb427d55a58d8a5692b17c15f071d58b62e286c514c558ae0e992e4ac534b8446056279ea6588e91d8210aa333d4ca8c8210ac3b171c364961cac4303cc282561d82361412b0dc2332951582622f9608a58356bc9608f36ac333e8c7d2831eac2f49f475a56138f0a3e8ab08c58109f94ad636b92b4aa7749043e784510b423d3475a875b084e54eab07c595249d582e3a982d90865582645588b52c073cec970540f8316503aaf3c0ef04054d5e08b9356ab63091416155a58b8a1dbaac7c0ef0601561e2d0875aaafb119c109555ba4821d6a9f8c11927e1495e0f9835524ad553e2d084492a9e07e2aaac56903c9043e08a810eaaa70584af3554fa4fa4922a9fc5a72a7d552e68683d51c2d54fe531820aaa6f01dc13e55358aaa39aaa93c71b0725547e0ac81610055545e363947583de17142d39474aa1b1c6c1ca50d78cea435aa85ce1707ae2e4aa80c18d1e6553f633786f8a9f719bc97d54f9a47e084aa76c45b08ba31aa8d2d5f925c921be4378073234953a628c8592a9bf169c27e54dd884e1064216944497132e240c08b18a9a7109c20c8390821f043c01554cd82ae00aaa63d47f084e1064a594e0f96ce383c0ba8c84a9730d5c38747918f223f2aa59c3910726014c12b52b588fa4ad2a54c35500555286455923d0425524e3888396a5f71cec97d548982b200aaa3fc3252862) (q (ReplayFast.packedGroup 6 0x5f6e0ab815f27e15f660f493e4af970d54be557d78c161c6c1168394afab15149f257d38abe158c72a57cb82ae04fabdfc07100e65a72a7dc6c508f25c042e287710df20b74a7d4a77af7e29daa3ec771280651f2be0c45303de52a693594a908655bb60f381dd0a8615b2ad8c3f72b615b665458cc989622a6eb038ae89517172ca2d4a7795362a2c53b8cc8a6ff5ca4b76937f0c565f2ab45c6010bee1c6ab40c22d18c708cc63145f98b8a1b1428285f92cb31aa4b2c5517963a157c65350c187ae43026bdcd7b2c494ade6578551194d35eebe3846708c635ea2fcc4530bf23a6e0728e9a98c718242fe968a988f08b430485fd2d01310e6218c4718c60cbc62b489f87ee079c164937503b917e62fc847d2f825ebca3395530b4e58b444f4d57a56e355a6c9c439066212141e683930e221d646c98563169d4ade2b18b3aa3bf16bc10945f98bf2114c0f786c50b8a1d3c935877123be114c086810702021814a8f90db0406160c06e8abb00564f8c88651e98b5e11748f3c5d3256e084a8efc5f92f82114ca8b96d88c0b114c0f7860526ba500a8eece350aba38a28e0c3d5190d43068e091e92182477c8f391dd0c86407abe6cb770abe38d26a5c5af08ba33ae77c8212959b119cb12420f8b5e083a55dc4b128f929de1978a7694b7154471a4a5994b629646758cf32f9a311a52cd7c714b1296e55d8a5b1a76352cbe68c5694b75f1c52d4abb86762aec5668a612f9b16cc23195e48bf317e4b6357cb8c4a1be22fcc1ef08a61d3c23c8353086602fc36285c50ee25f34aa9873b0e6a49acb2d97c10bf20564a9f97cb063e582cbea8cad2f660944be957d581c604aabe9c2e30b9615c465686a70df219bc31397c52fa345148319165226645b414784c7042954fe034802a8bf307bc229874f08f20d4c21980bf0d8a17143b8873524d65b6c2fc83b9063e54fc07181072f9f082c0158583027d5f361a9845302ba0facb6d57cb8d8a171423c87710e6a07bc229874f06a610cc93595530bf2056405f807500555f16be197c48bf30d4c22996db07720fa4be485f926ba5bbc09f858321b55f2612b968098a75f1c5354c43af8e31066298c4306623102629c3350676314abe3c5af08ba5792be2cb8b0aae2df2b6dc3930e0a549eb6d9526af8715642af8e62af7f5efc542833b14e55f0622996018e9e11fcb0057bf86620cd45384a8b865e2a2a960c8b7247a0b5423a92c0af7b5cf49d1929caf6f042caf7420d88ce07b41065587813e04a2aacc4771dfd32e622f845d1971510608592bea4ab119c7854e15860e014caac4401880202c21d7ce8b075e3854aa883371b4d38561d78e151d1539f61f780b09c2b0cf46b542559f1209549b084fa875f3434bdb8473254e0ebc6f54cb388921f3c9208eb52b0e030cbc843af95e22014a9197b70b8a11cc3b692ab0e4a0ebca20844d1b4e0ccc6b543af986632cc5c88da508ce39f470a83af100e1f3c92a4e7d97224bac73e8f0b27464952bdbcdeb1d2202c45788e8b2b3620141fc97bd196a16d4bdf90111d1e30d46d384430b422e4c23796f12f6d5efe45f87dd25d22e4abdec3ed1c2d20162e384711df5083691e88051022083418b83aaaf7709b4ac457b9a4ee1d6abdbc7cd1fd95cbe2d0972f10b1383e1a5976697132e2470757b58c661c72bd9d2d1077532b6bca860a971332b45c457b181d2056c101572d839e4b92b36d72d2cd9029e02480a6af5f0094010811ca6830b0c16080a50ced1b561fb824b01360b0212fc4650e5e1b549a0825e83fb11042cf81fca70709e49c1807703b92ece0f581ed17655e8e2d3815b2f45535e0c394d6af5b06049a157ab832601a40f251a58b864692af3c4552bcd5ea61ed8e44af4f11c43f357a585164232bb9c1472ee55d1623a9744af4703ac10257a183423ccabcfc43d0eb55e762898592861f0c3c1d556b5a6ae5ad401553118cae4c4270cc46308d63862bb3c2cf087e1e5a958c6a925610ebe1a583d3075d589e23a826d08d616d47a096270785592694386872ecd58062e381ef24d6169c42d925f2c910eb61a584592e6e58041d6579b848e5e32bccd7410fb15e5e09d8592895b12b427d5795804e008c08e57938eca4bcc97d576188e65d82bc8c68f0609092612486ab06095e3ebb88e6aaf1b03b4180575f9c8a5d7c70b571d88d65c72bc5c26d2f1311d491d437386960dcabc3c5810a095e16136978388ea4a0ab82c45f2e095e0628b870eaeff5db43b0577d8b425dbab69d6d31c2d5dee3a8835d08655de691e88b725811d8e1168345005610cc1ae86cf0ec50dd638b859d02960dd292ac4411d1a49545c857778ef65542ac2c46d2b091b562d886d4aeeb1f3cb9e57738296308abb8d73d24fa3f3abb6c4492ed95dbe1ee96b71fd95db645d88c12ed75d049705769845a08bc16157678bee1b62939c47124e55d960bb9342aec70d641e25255828e4952bb0c44d09215d7e1e78deaaebb116422f8e18aeb71cf49f457598cea1bfab28c4792ca15d5e326860aaeab105c1e2575384da49baba8c47504da0fb4ba887dd117e3d4cad787250d5e572aba8c3ed08d616d479b821101e605bcba7cee7084e3d02ba6c77501615d2e36495e0adcb5b943e8574188925d02a6bc3591e810c7618e94d6a687119439793431e795d260a1814d0f25) (ReplayFast.packedGroup 6 0x1f6491e87332972490440d8711071a0e2c3aa8d931aad0b768bd82dd0c7645fa07cc5cb0aee0f3415c80f913db47746a595168e0300242e286c50a0a041c3848ebf2b2e1fac2fc91530202042c07987752152047c41e86f70d521a949c884f90b061c0462384bf215e02545ee854f13da42ac015818903c142be2e58577215e02b402493048e03100c9ec81db012a1c0487f89ed01f142a600485c50d8a141408387091d7e565c3f585f922a6040408580f30eea1d3c09580e101ce42a437c868f09ea016c85a93e50ee2107c20a90c10a2a2f744f6802aa153172c37b864d275a19f4457931b09ee17f42c1802b1f8e15dc857840320bb59ec82e829b22593f1e1aa90e9291d311e30086570e361dc420f84152dad310628987330a9920f6b1a86f88e1300242e286c50a0a040408395970b961c24051867502561be407084f309d64e341fb82c92ed24aa4874802b030e0772384c5c50d8a141400484b11fc213042fc9153020e042c07995970eea1d7436d883d014204ac07387091882310c2a78bdc9887079c0f28157035d310638486c5001253f436d875d0eea17e42e28505021613042588fe1107a028409580e701c2095c080810701e6565c3a783cd18821a3c37b84f509e6016c85884eb27ca1dc40ec841f082a311cbe485170055310637c84dd275a2aec96990a9188216bc22e8fc709091c26362800929fa1b6c3ae87750b8a141426084b11fc220f4050812b01ce038412b81b10202041cacb874f06a611e43b892a307d61c24b4e8187296600ac1ca841b039a4f9427a84f115764b4c621967b12be0cc44ae483d8b964e3408d916d22fe45142858313107a1ada8a9c5990b36165c6145141872e4bdcbe447018806073c04a8700a1ff01bc1168257215600ac2fb8355291e12fa4f6c9ed0aba27e2874c04d29991fae75f92a88d1b108420a841f0df21a343368671115e1454289860b003a311c3f59680a1bf08bc16050c1897e5f7c30085f7003604dcbe450b58e9e3afc858d3e50cae5f5492d50af8806089c8aa8d7b195942b620f8415072d352e53b8d4aa157011ca6680aca15310ec21e8c3a9f8f206c91e8213256d3b661e68484995b325c8e08c4c9887450482e915b22a600d48264bdd9af6310a55dd7d122fa0bbc89947098ece1c2455d851907d6061cb4e405982be016253bc43b087210f45ee4a5983aa073c87f4a2980de012405540098d8a1714004850490e716bcaf1821090df1174a7c483fa5f61dc23f5c3f702c90df61be93248f231d3c1a9941e8ec74f7c9514701a21a00aa053cf89014e13aa1c4c15f02ae4d5a16fc2df07120a2c151907a871341c414b919c85bf46ac8498289239d089e594856319f503e689990af22ca45ec07c916c82375f0c5c5855117050026362874f00ea046c004845128ae1aa4978864d2d0a0c1c181847d0d86044c076876280131dd408d86c50b8a01d407986db10de002475f82270df21a7c3528ed925ba58b408e8019095e13e42ca82df0a9e296216fc28325525b648c191450c8a0b768bd9165215e407c8b642278d8a171403a86f70ce2089c76c92dd2c5a047400c8704844f1b14b2182dd05be0472004c86f0eea046c36285c500ea03cc36d84c1096212cca7e86750df21a7c1c492dd0ee258b4bd78cad083e11e40d792a90012135c1134009a55213e400485830b2a0b0c164870f014a137c3f590df151635ec51443898d1e016c2e284b30962172c3a7875d0ece4fd4bee86090e020d5c38487352622250c2ca84f514ee0c3443992d128fa3f1c1c480a509be06a45458a3d14d62bbc0ba910287131304141836109d60b2c2b88389036220fc285917522c61e44874483f906e20fc44387ab0d6e021c8344fc787ee0acc2b884ea90e71304192841900120e4c1648fc709be089e545910322f645fc8a2806710e50026260828306c2172c1fb857109d60ae48568009151644cc8bd916501f345fc1139144801342bc85a90ab2162429c854800901f129de0798a8b14b335ec6298a6090df1dd42fc811b0d8a17144378a590df21a7c3528a771db301d43b386572fba1ccc25f4ebf8d8a1714b2d8479097e1cec3b84a598d8a01d437b88af0c9a19f49d6965b0c52189427d96c926b211f4a3f804d084e10641cb486f8eea17e408d86c50b8a53f443786f70d3e296453bd2dd14ed2966347805b0b8a12cc25880f30ece4fd4bee860906ae1cd4988859514ee51fca63841908065f6c1cb92910a9e2962437c6c5096612c4bf096c926b211f49f494fb28fe013c0268745084e1064b4d411b8d8a171423f93210236152c97247058dee19c425784fa82371b142e293210cae11fc0f880750eea1d3c25f94fd02361144a2b86a924d619d4bf0979301da1d14a3e935706ae1c1417a8ebf072e055c201411b8d8a171403a93210cae12fca7e811b08fe07c42fc87750e9e1b6c2e58ed910de5c243a286090e124c44b7c86f7128613d453b90c10ae24964b1582c8a1830a0c26084eb014a5f5c5458a3d15a6430456257d785722a2c8bd90af22fe3f8c89956f98df219d453b52d394b638fa76cd4fd2642195c23f873525a63b62a7ec6a529f93b661a9871b2df25f8434f96052fae00a400e822f1db20592bf0c6f909f619d49d657df897e180428c50ada2e645bc8568fe322615f7630597011959))))) (q (q (q (ReplayFast.packedGroup 6 0x310e0538451017e35ec2458421083e48d42408fe30db61bdc83883030c9a091433e84b1096a310c8114ee38b16141205fc0090b960b7c8ad86c9017e00646bd83e707e64f2408b8c65a18e451483d8ee2817f00242e582df0dea002436d85cb0efe12041f383f32045029e05380bf1fc6319496886c91af6112c33592f125520b24b6c91aaa5e312c425a8c42a5a3029c05f92c983ca3f8c00c80791af651b491a8c4298cb006437a864d014e02fc0f280792382130433a96d920c631948b6529180f212fa8e7c01f002e03c28cec65b0c15029e05390a9014e467437a916d20c645ec2698ade814f467436486f50de602fc36d83611af648d495482c9014d46768e7919ca4b72e7c2b18e5ea39f0064a36811aa38351b425f51aba2f6418c8b6967909a629e28cec0bf00121b6c6ab84810896122c623900286af109c1ab96a2a2b735ec1fa83f307ce450624086db20474f248018117a15212c407c40bf822e1b2437a80190db635ec24083e707e65594b6c917b218e408c8a240a7896212d4053811b017d42ae15182892391045e00c86db1af612041fa83e707e65c2c9e481170962046c80150938c160b64b52507ba156424c148907aa1bf11140fc4eed9dda174a860d56110bd42be20f841507213f8e2e380190012172c92184710efd336611690ae8033140c00c4a9d88be42f252ac5990b3629523f5c4d31fc50b7e1fa877e822f400c11387eb152a0cbc54e40bf85be336200cc01908a202fc6bd811721be04648a04117a8ae1aa42e38111022e11c49729237218203b441e51418d5201d4b4250df803235ec91a90df282611bc94183f3279143fea8f8206a1bf00649788d7b246a114405f85cb2d0a50749a586f72b6e001c18096d914fe59e41fa84872d3215dc8558ebca18322bc32695f90bfa19f2566c313159942d602884aea16310ec0fd50af84620c0a66cd16d20c645ec2698cd89b27532c27d4abb88a6547cb0d97ce8d3f1a3c02d42dd8a2a0b7200cc019017e00242e5877f0d3e454c079927108ae11c4b6c962514d51c1632d96048d3f0fd40ae96ec80332aec05f80090b96364c3bf844b246a48dc20f847108de0064bd7869f215e059438295270592180403992bc8d3f006494a85a726961a7c03982c89b272aec00485cb21621dfc225848b083e11c423780192f5e364a858cabb0b96002422985a704121dfc245847108de140453150afa6fe4d62838c6250c520e4255dc5cb00122aec83850ab851e0aa48e750a9ac0e1fac56c50719af60f9c24080bf0db64f242e585772db2400e831917f228a0184189828f159b190c98c469f8dee50a427b40bf8012172c05f86750d3e09145664fc78b32165c71b4ef18e5e38fa75fcebf16de15647174ebf8abe15445b84e139c262e142ac8e649c27157c2a88b8c99b345ec831917d228a44cc3078f2f006651aa554ca9715520cc456b469f817e19d437c868f00b612cc6bd844b07e6227c164869f2c0a311ca01831926b9311e236846f25512b361658abb87e61dfa1aaccd9159a31420d7d6fd03ba0d540d744ef9d0e154473c438980121dfa0f4c5ad1de102fe05f8d7b08960fd40f486f70cd64f2410ed67914fd07a622583f52d0212c403a86f909ba0fd422581e70cd60e2462140bf817e12c425985010b9635ec2259235271a4f240f48c4715761bdc275862d09de0874a2b82572282059409b80292fb21d44b024abba46a4f240f4844b00ea1be49d68abb0916107c238846f2f5e5a146c9c1652df92aee08d844b090e13dc27d858501764d6455d94a8843b0d5410e4c478b964e3462386f72bf5311e6bd923509624f2408d85cb271a1be49d68c4709f535ee0048d578b961dfa632d3ad18ca00d48b24c658db61bdc9d6917d22ca1864a1a421d88560d5ca7440bf80ea00242e58453017e0574101877f24e211c4237934a817f172c9c680be823b114cb0d8393072208b4a8f40bf88a602fc37c84eb09de13cc10440bfaaa6114c25880750012172c37b93ad02361dfc63280bf28e6504c24580bb08e2047205fd235279207bc03a8487017e4a0c10e92c921b616149a38abb85ea2aea6a5cd4b20f60a148384d4b85360a3c8ce4c65a75a48d49e4837b82364c6c55d40bf890e114c0f78075040608241bd8585086649ac05f951e988f013c55d4bdd8b5e58942e8846b08c6217c709900316d92f260b7887293db07ec75a84451aad227e11690de8fd7158c51e475591a20cc44664709a85a04a2380c0e1005517e61a9847907810e362cc859b17910e2e317950885bb0d54a4740198032005c08e40f9a89228f2004c5f90eea1b142e2874f0b960024282959701e6042c083810122a61c243f58ebf0e0203e407080e7023e0e342bb82dd0df20b1427984f5045a0d141c593e500561454be242dd8dee19c445784af09ee160c16e438d87ee227c160822d21d10b7606191530b960b74160822d00563f1c2bb838b23ba545c53b85af08ba084c3ec87cf03f6306c2b1855d16110e2e8319165228a45b48bf8d7b098e0c4c63242dd8b960f341fb82bb0aee27b455d40f980121c0414185c50d8a141408395970e121fac2fc91530202042c07987750db6172c09595d7012e15dc38286f928ae1a3c34f86a52ade13e42c180f92ed20b0ca9f835505ba4774be29517097616bc22e82130c16) (ReplayFast.packedGroup 6 0x3c2678485031fe93c8e141941b10464e5c0448f270a06413a6bec2af1ee9093615780490ea61d4411693bb0c163f24319824d1fbe3f2cab08f34901f0a0c15782b9283621d443c929f10461d4c3a884310b1616143a7822d0002203c32b92590a964c449dd87490c660e6c6be8fd11f924e4c7ef4d7d9f5e09941898d7d1e2a3c349c98f229afb140c7cc480f855e0ae44078f751ef20e8c7cf480f8856109415782b907860a0ca0d8823085e203c1918d7d28023ebc1898f1f0ca64eec9468f0ca8033c1c18a8fdb0ca64eec9468fc89afb35f40518a98901f0abc141941b1046203c1328f74901f0abc7ba8283055e0ae4189842b084a0f0c453959309b612c4281880f2066402ca008f46ab270abc15c842b084a0f0c70148a789be150c0e888a6aac307249a6541b90ee0ae415782bd050621d47c853bb8ea61d4411686350c154b6630b919f8a3612827a1c3110a063c6259fcfd5074610bc2128653064a40fc1898d7d096e029426f8d7f167e40b429681c31ec2203c7a14fc59faa3fc43a9842f0ea210c42c584250b0a10ac116863509b64c4430590430786194c1d18325207e0c4c6be48758ea61d4411688750c6a182c329956090eb21d47e28fe70c7e564ca0d48758ea61d4411688750c1618e4329919f25b2402a43ac62f0c6621d431f8fd71fbe1bac9dd487590ea4fec82355938dde3faaab0d2d929c24082aadc6130c22403aa9fc06d056602aaa8dc2ef04815426032829106220e1aa7ec06d00920abc05554fb889e080a1c3c63f070d53e6b7582a3052e44aa7dbc0471f6d1eee03181b1013e4f2477a839b061a1eec0c154f182925b94b58536b8b464daa85ec6b12179535e2238697178153362d7859923cd20fe23a883ea98f207441094b98f9e490440c94b382da4922a1ac1492d524a6ca1a54918b7a11c4972548f870a5caa9e3c06b008e4f1a214c42908460f02a3ec0e509f5221601788849e7f00cc79f544980c22216147808290cb00ec4428864a86b1544789541f91720f02a0ec5af0ba64b7c7a94eed8b5a3bb22e7d29b0b9d469623891a4a81705cc2318872a7eb030cba153e1ad524e8c108537f9fda4e8c785534786965d92992c3f524e24c6e05884730ef54c66226866aa6133f3c38b9592a5e311040fc52d180e6587a945c46b042d48e623481e8913b22743984019803235ea80cc2912031404e0f79012a3570fc4a6b50c787ee58da860c4412bf9044e0899702a0ef0d74bc05071885a016c347841b060d400e01991309fc357fc9454f738b6a546a762d7011d893b4631d940a9153125c4544bc18b323b420d7c0792b6900660d7959b0031292e229951f2c360e5a1c4c43b149506be2e581af071120f60f9977a835f006409580e7035d0d562d68cc0844f3aa41548f90835f2f0411386f506aa0fcc1f3801902520434adb8101020e04ac0618805090206bc00486db01c220f4258811a907b153cbe285bf292217f4313802b0a2a20f25e0c01906aa0fcc1f38129021a56dc09582270dea03cc0618805090206bc00486db20062f045eec4b10b9615da5e0d077247221845ee87cf18c246fc5db422786aa0fcc1f3801902520434adb80f3025620140d78009044e0e3628186f885bf161427b42279d5e4c141c682df09e6089a581cb030ab22f021aac3550032039c8d542278a9e13ac1134f5b8c4a59a24f6c45b1eb51c162d690c10ba11a362a1929086ab0d54991801886f7117c22d84591b0d0d566bd80190896431c1aa868f0dee016c280812b0916107c62382c92dae18ac27a96e286af08bc38243558032431c1aa81af0df20d5cbf0867509b212c40708fe106f50d5e00c959b0df2193486385010202041c402844b09020d540d780090db612fc1ab80c301c2122cb0d8c4720e219f434684af107b454c801951724b616bc7b987cd10be27b42e98c1b09a2130c82f43578df220f427d889f0ce24f841ab94cb071d4b261c894c5071d48e62cc859b181630fc617967d1771310e223875886ab06bc62142df85be0d54626846b2bc946fe22281faa35704ac00c4c51ad7648ba16fc5ad0b5e31420d7c1af0dea00242e590c705be0fdc164945529b61dfa8adc393228310541e242df8012172c16f81af00321bcc00485cb22821dfc0739472a283431c00c8101020e00242e5877f089649c4095841f2e5253c40ab96810055431e0948018a10710f4aad41af8012172c0d7877ea0f7380c3978e5694975adc0fd42dd82ae0b720d7c01908960fd409581290176041c0d781e72d0243a20d7c44b003204ac1fa848b083e5ca40948107084202ec91a88052b52172caa3968114964af40d7856921d25bb20d7c56d20f61bdc16490e9035d41ee26e86f8a0ef029c8a985d0996332c48df828f210532c6152907694975a0430090e92a4d029e2d685af0b5632c200cc0a70012172c3bf80190d921bd41fa92352552292a811c5ad0b5e29ba7f1c45d1e1531967a68eb5084e48e200cc019014f029c621c5cb2719292eb3c82c914fd006600485cb05be006210ec45d2611006600485cb0efe006410e82c90896311c245421d8012172c3bf80192e323bd410e4019814e00642e584dd28da15b205fc89f0cf9029e00c80a7017e35ec91a971918861bd43608a4b04f65b646324c43817e4b2405f80a71af6310c52592352281)) (q (ReplayFast.packedGroup 6 0x394105448d87ce12329ddc44b27754fae23f95eca7cf169cae153d987ea02c29dec0a103cd3b267648fe8a4cb49940fc53bb86a60f9c1c95393887a595a9c3c35307ce11b41e05385848a0e529b7c4690e094b7e1cb81d907214a3694f8fd2a0df41bc1449150a4db21848cfd2411f9d46762d6958a8b9b4b7c2e65157857a0962899c7d30d5943d695e82c49fef11c4a73489188de3fda3dfc8910f7e03ea827c61b2a35183e31d860ea08742bc91b5037889a4f3a816c44b091d402e23d9242a00b16e42c94f8d9f1a5aa2800c35308a255fa7fcc5b308ba08427f8c22904561e5a7eec1412d511f463e888450a493f2622584909f8b117c2424f8da4fa3c0a7b6c7111ed70504aa74f67ac2e3c0a7b1d10f098a511a7b0c06d27b13d7602e84d3010520a602f88289eb318543324829806606e414f8084894b0184442882909493d56899829b20c53d1e22386970b321d6a252c61909491eee036811f039e076c05093d927ee08bc022865b11723bd49e4964723821b5c1f7854d2b2e160c28a954d00561e0c05990cf220e43d405088b90a5204bc3dd4f1f8c363c7a7a1c29d0532455a793cd0d1d16197c72c4f1f85de0a641204f0980ae09347cb94e49e0f039c0934efd8892499c7814ef38b961dea767cf071dfa0ea47934ecb80c20a3c7a1424d9d96093425993ba9d97532c1264eb9852e18fc3778ef29d6f01bc26f9259015a4e140ed83c49d4b076c0564ea1a5b24a7c43c93e69aff0c4c4674899851e0184a589448912b0a447ba48939eea0a547bc46598ea21d3c32c83b70e811e2602994be849b09342c284f91d5e13da3a4c58509f1032e31a9390801f224c44a87890f62003c06545f5ae9217d2126c749049a08b434d862f05bd220602f81b90db921dea4380868e93093411686350d371d4c3a8919c8bcf2204936869a896f1d443a78898877321e4334424d849a3dd2132c96702550936141824d1eaa18fc3a48d7f1d7221dc4118faf1d42099443c8f1f1d9618441dc8ebd096e133c75d44b79d963af494f84b72776467c75b44b787363a94767842f084a194c1928ec70bce0c4c25b8d909d4b1d443a796bc87733d5412687491afe0a0c31f8eb910ee208c7d78ea104ca0ee476793871d4a150c28185e7885e10943a783251d8e0c4c6d8872f1b45099613283131e110ee62f3839b07724dbc75245e78e9e179a75cc749049a35fc7aa863f05063ae433186111e3e3b2a797cebb099e3af275cc6ef1d75226632b85410e7d1d2644c882310ee1fbc94f8f550c7e35fc14187511d723d649dd8f2f0e92134ca704eb99e3e3ae2797cf2f09a653da797c6532812408275cd55b1d72134c2668ffc9d7318fc3328eb90dde3ff244cc0611eaa0a0c44c84d31e1b3ebc9cb90210a063c4244ccd7f0ea23d64797806105063d5444c93971f5e402c2818f0c9e5f3d5444c8f2f10f24a7c75cc0351d713cbeaad828329e53c7e3a88f58913301847aa863f1afe0a0c9cb8f6120421bbc44c83850706412c7a3861100623bce33293eb2891226603093970c6a1d4c218858b0b0a08b444c9311209d226603093971f5e3c7c3a893871ece01d444c8ef3110a1ea443e900d1eb9226603089670176411444c8f2f026a21f47a387a90062020a7b0c65327753d76bda904a9eb30e14bda4f559afe0aec7c84f438dc23b5279ace0307ae38a2791c7530ea25d5a784c5031d8d1b7626694d48c1f183c36e4d7f849a0b24326822d049a0b2431487530ea2182a453c41d084a1d3c131c48b0ef909363a884250e9e10ac15782b9114e0f04b5e82af0572229c12684c10b16163c03782630a9a50642178425064a162c2c7854d08560f047c68f791f3e3d3c7ba8f99074614b41898d7e967f3e342678f8484c7229c131824d05720abc1418f851ef23e7c7a78f75098a1bbc31e93bd1f02208c9c488771f36184433148a7849a130415c82af084a10ac03593e307862cfc2a188a728323b8a59fc24d04c62cfc768ced10992133c7fe4ed1a002131480b4b3f855e0ae412684c127c6098c14193bb0c72194c59f8fd11fde40dc81983a30dca0c4c13287f11046222c43b8ed0967f0abc9dd8653049a130415c93e304c6133c59f4d7d9ae236b41988e4a967f10bc212832508560f0c8148fcd1fd640841d1887586263612407c4c129951d26308902484c70af47c8424d85720abc15e8283084a10aca0d8823049a3fc47ea880f1ec2098c92c84df20860f0c59f868c84c7093415e82832836208c15c8ff1055e3f544078f610ea21d3c43a8f19062201947ee8263011218e41cd8749208521d615e82af057209347e282832836208c7f88fd50ea610bc218858b084a16141168503064a40fc321831304ca21d41d19311208521d681f9005205a18bc319903b2082146c37086f91b31203e03383a1272e098c7a1903e849b506c41182b9055e0a0c43a8879253e09346be863f1f5e203c7918067293e4e5c7844f239eaa3bf47ae8f231eda1d4c218858b0b0a08b432b9311277618bc3198f591ec64b647b5480f9f5e18fc4078f551dfa49647b68f238746099418985031ecd203e31f949f270e49647fc424d85060abc15c887510f24a7c40786390c7e0932407c2832836208c3a8874f101e35f47d793f907363c8c32b87498a961d22791c2832836208c9cb82b91e46) (q (ReplayFast.packedGroup 6 0x196632782b72cc5186e37b86ac8b175314318838f0e3912de0308f3e86af3cbc26984d5202d0d1e1598ea4842b08541a3804b2ade08541a3804b0b0a196425b8357056654fc05687bb09f912de025858b084a5cb477d80a886af10bc2128357064a140c191435790ea08541a38f990b1e196425b804b06161d4c3a783571dc6186c35786530c2a1b6436d874705de3c6ca848fd68e8f18543a78d5918b256bc45f87dd1e6e54247ba465980de0d1a2c7c29d050a3f5225bc34700de3e9443a8215068e012c3a8841d0b1616143a7858f096e523405681db0bba1d2432c8ee32832153493c866b0e8d1d262c5858f27ee153445c44b79f320c2c217842505060acc25b901b20763f5417786ed0c36140c37c903f064a5f3a30dd01b20761bb430d82ef1faa3c64188806506861fe43fb92c50f6a4cdc12044b785663dd47cc82b300960c2c2178425085619641918ee328321d2469183111e22133c78a84b70a860f2c7678d408e930bbc7ca4659885e1094281832506af19642c58425023e26421a3c21510ea3e941268357068e1fac3a48fb905de40ea3f5c24d1d5a0bbc76147499f4a21d410a8357068e18f426982a90dde510c31ed63520390d1e1ab824d068e1d24898901d1d760a7430a80330dd618f442e4749868e0d5c1858ea90dde134c6a98a8d26461be21a3c357049a3ee480d903b1d821bb430d829b006609043f287fb10760d1c240850d0b961d1a32cc58509f918f63f092c5104621e43a486590c7a198a3a4c0611e190d5e185824d0ea61d4431684f30d5a1b6c3798357058a1d243f591311dd240847e683131dbd1fae2178425064a1fac14887ec8fd709347588fa91fb61fac77047ed849a18fc3f688271d5a3efc76e84d3062600bc44c48278c2a0bb475e8e9c8fdb332c66284d306263b1a3a4c24d1f723b04777903f1faa58ac17687ec86170934217841d060213ccab0421590ea3e4416f8fa5049a3b2c8988ffd053a0854810863b0dca57941269131053a085481086e50c763ff476884cd1d7601bc0ed830b0cc23ba402280a9023e3b8a185c24d22621884b0642159ffa093489887530e9e1bcc1858ebb099a085417196492e0e0c348128fd3104e4a7c4118879119e1d2210ac4cd049a08548984749a01a1962185c749084a348418585032bfd0c2e037842f0b161094215858f008a348452c83230cb622e415993f7061620b475b854c94b30114215858f023e02ec52c80a89d970b7c7c08ecb1f3309347b84ecb9f4a13143778e5b0dde13143798f990c76579275ec4d300663ae2690c7530e9e194c36c499181525cb49a5497d85660c8a32cd0290cb23f3243acfa50ea61d442c28875045e193c15a860b16665f6a43acfa50ea610bc212874f10ea193428186f506461b6243ac64d0b0a21d49d68b3309ed21d643a824d085e10742c584250b0a1d3c15f97d1064a0c0c4c88ec72066408482297d509a21bb44be97d91aa526461268d2113223ed47e88ebd1d9640ba690c24d22623f3480e82ef06261b846904991849a1b9c4c88eb11d5a3b0c18982ef1a4334844ba97d893230a0c12684d113223f5c7dd83130c860184a588f3e932316144c88f232fb7189c27b4991849a25f44c882ef06263ea243ac42f084a12dc192842b084a4dd41e58f752fb621d47cf57dba6ea3d3a43acf99075221d2becc6711e453b2e1778ecaafaf0a1414d8eb0afab09347df82ef20895f4637b85dd0ef55f3e1898d20af930e8c6dc57bf8bee1cfaa3ac13724be105410352dd8b721b5c96e9475263a1cec39e8119097d5ee62d280e51d3e4f9a2a5c54b13795ed61ee923e9d3f13f474f84f89e830b54773847508663d0402d80710d1e5d1e1a28302ae5311d416a8353063e495c0fa90712e5200acbdf9746adff11ccb7f57af884e10641c7547780ae3e24a4b94769dbf0a741768edeaf271d3c3be470181aa1c029c7c0dd271d5e065948ce507ba33da75fcebf2f0159163179644868b0d14003537180364dc2bc0ce311c7615545b9577baef641941479146aef70aa4148905aaecb0faca4c5757879a5d12baac35110215d2608495f0ae87206cb0a52e78b363cac9738fc4a7ff4ffc430572b821211ec95956f9886e0f74242552188f65482b76d7c72dcb0c5438245cd8a0e173480856e38b86402ab6cd29b2d613f1621d8fc4ad4711b4b5156d787ce4b3ab64c5ad202142f623490bcad7b11bc94156bb81c60c02b52c4452d615a8e1f394b6a38711ac785506fa0de44fa885d10b05320a7414291c2ad370434193569988da5d54335567b8f321d6ab34c44f0cd5219630c8864ac6f02840955635849a0bbc8985561885e5582b16c59d0a22052c984562b85360a1414e907cac2f1bd4248560782122292afec3ef28251236225848cabf70bbc10a55e58c26010414e9460abc703cca9e500b8212402aae1d7b92b5d56d60618126ab270fe4a72557faafe016aa99c44d2a6555fe3758f8eaac30934181555b88d61c12a8dc0a1025153de3bd952ca9e3111417881faa9cf0934217841d06055396227848aa9ab042495f523f9fc648fcb0a510782ea441aa5fc43b29e1173e2e7973ca93f08dc096541b88fa506aa43d2e7090951e600495a4a893119c9bf502d87ce40b2a23c24d28f1211eb9e88470a4d506e3638328a8130fcc05854018b4e) (ReplayFast.packedGroup 6 0x8b47cd8f6e9fdf12247f7822d045e41727f7c489113e25ba7f5c109064523f602d88fd24d52b36117822d23660a448d048fd889623f44d88603050617f4116822f260a19e41188987046e44dc378832f064a265a4bbc22f045a4534142913a91fb25dc4b7844f08962b34303822f003a08c4304822d004e5da405888fd2e62186c078811f22b244dc8a4918f064643241b5831113152b36227844b003a00a42449339136217f4304871d045a4d8a4bbc44f089617f4117801d00521824116896f05820b140d293390e3a24bc24089111362181c2fe822f045a41440a390e521da018435686f10db62b3487741a5845e08b40d248fd8c0e02c430d8609045a42cc8ac91371e9e5cc44bb836b231d23be47e815111dd249e0a389269fcf53e4b759147051244d27edc16f26853eb689f916106d23eb27ebc3cf1fa124ce1178233273d2486499869712413f5604f889e9fa332ccb9c4fbf88ba117c4ad4fbb86965cea7dacfcf24a25be27d6c36b2a9d24960a4814b124934862d981751a413eae0b7972293471104bb7490593460f4c1e78904934723f41eb89a29f370bbc4c34f998c0608bc304823307820f1c23c873e9f2b0da497a81c325953e464da869713593e1626991748eab1d54188898e9f03286c7bcc9b10e2e27e27bad2dd0ad64d127b8c90f0d2e24527a7c2f105da44da194c47505aa0ca40f7845508660d641ad8ecb01ae03a40154f498136091c1604f3f8d8e1dc279cc26d259d3cc61a997290ea20934ab0890907213be677c82109e5f0d4cac84f1b8e9616744094f198b7a21c26c1c45f08b63874a6a8d829e2b05d42ac88729e23042ca114f0f88f6042410c4f0d8dae178a780c46f246d3bee2ac85d09ddf03f49224edd889e1694a888edd040d3ba62d58a589dc71ce4399860a9dc315647894edda92231647d54ed18b5a165c3cc8fce9d970b547654ecf85aa4acc765c32324a659141804ec78b761ddc239876c8f7f1efc35a4ec18dae501275ec43b24ca3f12758c10d2b0d3aa691e85d69d3b17043b44d5988be354e21b977c9a431174b7382109137117c0f448478b3e054442346cb8da21b2c30542f785ee0bf4219409da97a1c0c3f0889b0e61024e04e8093005533b614793968dbb184c030829729ea1b72662c035098e0184b184c59817601349224b3f89965322546d2430f8b1054104435785aa3c3c941435183660d5a03fc6870ca6182a017c05d005e01fa099c133073a0d443e2818294b3165c2e84153ad52054c75a48778b6a21da4c8c7cd11562262449c5a10712224c77e48cf8e9e11fc92f48a1895603ac27c48999d6a3c0c449c0c30d1e3f6243bc46b247a22dc79b876101e61abc98e48758a2216ac29948718b46177a413c18703221c023f6c5c50d9614123f5c7450f221cfa3a4c4c71fa518de31f80610c2a0a7c019863727f21d2404283d328d653ca3a4c615273118de31f8615053e4ff2007c00f0e3110ae029947a86df1bbc43b42df8092455a131d03d290108560e692cc817f0dbc16f8263017e0854126841d084a10ac7ba8f711ef23e1426984c51d523e049c4925907221d241e197c91f3d0dbe16f8263017e197410a824d06de18dc163824d1eea3dc47bc8f010c2a019443892591f3d0dbe10a80bf05be224c32e824d06de0b1c67d46f38b3216b4b3d436f842a02fc16f889304c619741268751083a1614215806905864f6c1c78cdd06de4e2438e862b09ed18de10a80bf10ea0b7e7d28215017e0b7c13146318a22162e2ce930885bf0b7c32d865d045e162c3a89605114d162e37c88a685bf10ac45c8541084a196c34683c525521b24453426384c608541268751083a10ac2c5821505bd1836a2583c504f10b7e16f824d085610741c88dd50e923dc21abc03300be0212185c1350392011c45042639f320d5c16f80bf042a3e943a9874f04c63f9c306830b0db61b94b3a8ff486173f9c318830b0b0a1bcc27b430b853a0c2a318c29d0ea61d3cb3a830a8c1b0a7420e84250b0a1d3c7f586ef06161b243f6430b904e3fd2131c0bf05420d5c117869b0c1a0b7c10a8fa5083a10943a7830b0c62010431b8243258a21e413186688c6f02fc15082df042a0d5c117869b0cba0c2c3188fa5049a0d8438f86370fd6396c379904b104f18eca3147eb883a10943a782638db6098a318c24d085e1074807862b0c620bbc1818d548617093420e842b0e220dac1c88dd485bf02fc7688215017e0d5c4138711049a10ac20e8391045e0b7c7da87eb0d3618b4817830b11310b7e26788270e220934215841d072208bc34d862d0c7a44c416f830b1a6922661778d348c6318c43159006904f209c267822f0d3640943188ed0904f40d4768822f0c621a6a1abc0bf104e0d5c05f865d042a093441382c710eb224c67d485da4ee3d4a413c0bf167e109410a824d017e197416188930856209c9e383c119da3d3c7ba83a11ef1209e10a824d083a10ac1c78cdd0e3e0dba3fcc3cf2e6d1fb624592f90f010b7e3f584cf05bd1fae7f7836b20691d263a48f78817f3e443f580be85bf3fac1b59024817f085405f86270c460b7a05fcf230c0602fa3f5cf9128563e9410a8425083a122cbc986f705bd1eee1eb971c8e930dac7cd436f849a0dbc7d68fc106da3cc21b7cf4906d60dbc79c461b8c46186a3a3d7711939)))) (q (q (ReplayFast.packedGroup 6 0x6860d087409133230c7df83cd118624bc21d892311322512461c92f044624e41e6891111c657cca2096e306f6248c4fc42f3918624e44978acd125e230c485845f08ba0bcc48dc9390bfa00740148609046608b40b2871b12a60e5c1c08a1f0ee63b92485c3cd1125230e49c8223115b24bc45681a188ba117c22c8957144606844e648ad879a24543a0c92313f90bce3a08a1b1272088c4978acd079a10ec119822d05e61cf41c088ad12161214492881d0e221f3c7ee83968703114450a833f130d0bce1e684810efa287c22f88c308a20e0417989f5067e26023a0c6030bfa1824ab387410e360f344d483e9135224e4111892f003a00a448d49a9927224bc566880713fa288c2cf8ebc9237059450189a91036207445b87cf12363d4caf98952935324bc7e28d75067625ca28fc5b72b050bce2cf843b045a249424283891dfa20743e796a90282147c50191af05e6261a4aeca1b13f25dc44d849398446139e2d1954c83fb030c0fe422389ce286c111892f12721dcc4ae498399661f624aec6030c124da4ae495a4927324e44ae49638c0617f4117822d068224dc1f8934092bb224c22e845912a655044e44939879a281c50a833f130e17e44d89741079e1f644e495411f32254c0b78ff891ef258c4ae85f988a2260a273c92f0446286c27389ad142a0ce44719525132d139e27389a712221684118822d140e254c4cb8fe328921f644d887cf1d6a030c1989261130d139e0148023034e120427385f9079a3e641d545f98b4210ec4a9891108ba48fcbb789a889cf08c411684e72d523ad40a080c318c61c4492488b50f3e17e493089388bf300a401181a7045e0f342fc898308a223dc9c989c889cf00a401181a7090208bc3ea88b51e063bdc1e685f9130611442734ef78faa22d4781868f046208b4919893898c708b41ca8a03079a24e621d88f7140e48fc4a7833f12712b367bc88072a9d280e119822d279923de47b833f121d211e288884693770fa479c4983846608b41c8c3911eda0e3a461c45f087608cc11685a1124a524c75e45f58b7a4b92111c92f0876180c11186090e7e26ec50f845f1186286c50385b1140617d448889231ab23f1477e89251036185c45b87612b161a0c3958727260517d62d88a1b0b42230c22f843b044655044a996151df23bf44928ebd0712206c0b7817f0c2e48f445b898304263d4cad789b1016a1cac39386830be9280e50d822f04660f341e383c302de105423b968112a626c4bcc8210937724bc50f8a031f8a206c45b89ba940727241eb83cd1222272447183d513b73f544b749bb940e3cf44e449b58b464cf24d6c7731d99269e2dd95ce933f206c91e88b712410d5e36483569317222435a4983845e0facb4e84152d01139e2738ffd07ae3dc24bdc22d225a0bbc303976922c2186c8ac497988b2116c4858901131925de11680e505de429a1bacfb508160dd24bac34b06e924ae176902a924f1664b294925ad861212456c1f11159248e21d96b72d65246e48d96b31405248679b970d2b5d068623b822f0466068486c491f8b5e166c24283891036030c91e821301e60492485c45d08b224f2482c6c706492266b0a881d0f9e4904b59889913f92406117823108f63faa47ec5ad0ec123e647c90c1124523d62af8a5891df180c2fe822f003a008c11680a9119b19dc16248ad8e9e11fc9354807900e23bc4854807924a249c4d3463d91b2233419f88de875724141d544e792f623dc1eb89788757267c4dd83dd1201085e10b8975131e0cfc4ca4217842e25ec19c8982842f0cc419989da834b139c0d2846f07560fcc10b43ab845a139c20a8c63034b139c0d2846f042f265c4b7832f130d0696273846d1392139c23789970c7a22b42da8a1b0e96139c22b89b1130e0d2c0f688e32ece06943ec8807122205cc1e983ab0622085a456c4e708e6287a44ac599188518f6273847112a5069604f81a48b1f0b3c45644e789ce163c2fe86090e3a261c20e84910e9e18f43bd86db1f0202fc2608607045e08b47e08fdf05da0bbc77b90470c3613cc820900f0c7e579231ec4e7083a12444c3858f0bfa139c30387790d5a23d444a8a190dda18f247ac5fd0c121c747c09046912b1a5c50a458fa46e163c30185fd0cf2139c4b78987083a08bc118832f132e585c192458f912a163c273489587e65da22c7c96f045e08b444a858f1f71139e2fe860911fa247c27389871ede112c2278489135a1c744c58f8112420afc4bb88f492431a3c37f8f7121fa3e440a38921125526b648f84e71ede113c2258489130e23f41fc8f810bfa182438e868f0c06007411680271f3603c4050867d0dfe26d434b896d159a26b24dac9b512e22b3611b8acc9edf261c47e8231046610cc11682ef1edd262e00e802903aa058a273c987123e122c227844b11fa08bc118822d201a442c05890170dea0c94273832f1315139e116822f22160a0c30184e70bfa19f4347801d004e3fbc05080f109f53fbe7f7892ea02f08b4117910b0506180c2fe8678a01b23f4225844f12de24bc4d88fef1faa238a7f7c01d0052058c1168fef12213ff64e6869713893e6e17882ef217d247e47e8f9b1ff923d6014801d02c608b448f896311ea3fbe0a38fee9ffb08b44c382ef227d3fd6177913a9fdf0bbc8714f9b91fa08c41198fef0866) (q (ReplayFast.packedGroup 6 0x1ea462c808721e606c40e094210a86460a4b1c3ef0e851f1610d82190b021f124b0c3852935256e00d80170355255e02494a686b707ccabd9070865311d4aff82d5064609d44ad83292566255c1ad86af1dce039c8388433089a2584a9288a512c657c44b889811a2a25ac5918b2112ca2c924c0cbbf1786117c1ab8b030e0925ae2d0896b19b6338466f845f12f31564382496b8b4235647f68cf512d633ca4b9c8611dc125c66748bcb1a223424596896da18225ae94d8ee092cb117c2d6977e92c753544b0c4752bfe0b54191827506b6256c0739071086611347738cf705aa3b9c4b18d152b0211d4aff82d5064609d44ad83291dce2f1c23a95ff05aa0c8c959895704ea0d6c3578ee71a2e11741cd909f2b5e546445f976d0f9a206c3ee896112ca3ad4b548fc51e6e02d40978037036a0f8c03190d292c70b547738c4c92bf5ccc27d495ba9ce1d4c23a92b305aa0c8c3a886ab265d0d6e23a841706b20d6cabd8ece92af1144798494f82de427a0dbc43b1036207491e87cf0bae06dc0fc43ad886e0eb2134c06704d1237e23a88de90eb154443a42f7849a0bda467c5c9119d22862d388a0927b10dcbda442b849a10aa440c2ab110124e626192d8910b0184442493787a64d1a49ac24d28f524ce0308cec923b11f479f491b88da5b5a48ac2b31ec1243e2da928a885f108421748f9849a522a16fc62905bd1a6e117869a91ef1a8c97948f1849a3ea2473c24d1d590eb61e783ac84d30a5413448dfae025bba46ac47d2d3d234622990fe90db1af4849429f853e21b2465c6231eb50df6126837c918b0fdcb17442f885e537244fc5c11dc61db2448c35b0e1d201e2df97168bf34e6c77792be872f0b5495843578b323452196c3b50659083ea4385d082cb039cb1c4163930e058c2268231045a0c040778a1b046208b42268301018633643478f67125d058e4c3822d02c60c1407388e282c7058c4c389df0d1e1aa40b288d10672237a0b2c22d0462270c4ce892f086a11444d8816508b60ce419a8a190b42256cbb788cb121d059611682311386059449789951336264c1a08f0312b6257c459898d0f3a23e41f8891a83430f34970416382c6277c4c3822f2d7a140c4484163930e08c4116820f06ae058c1e681a1072e17e4473439793620f744884163872e06840b1841508ae33643478efd11cd058e1cb81a1045e08c411683250d92239c2d081630d1e3c0c459879d1d6a030c180845113623fb44624163846208bc19281f70902059400e8029045a0c1491980c302c626c475a87d5116a492438895d126c50e5e118822d06af247449742f3a10620720d0c231045a270c497822d0462270c21d81a105e60d5cb0a881b103a208491e87cf1966206448a88070b3616bc2eb922f036e17421abc901126e10ec11682311202255c7e889ad12790bce21d8901045a0d0449a894f0e82255c7df8cb329b1068648081a112de24d41f088f083430f3411682311386227c05180bf03420f3411984511e820e5a107c987045e08b41798357120224cc10787411f7e23541e68fd512e224dc47b897313065db449048d5887608b411889c3090a207465988d4926708b411889c3125d083e1ab890105e608bc118820f126611d4ac4493392660f344ed493392f210ec1168231138623564b8809f100e247c4ab420f887608b4118835713862404179822f1966267449c87d9103a10542288323136203cc4ad88cb041e25e44c0420f920208bc11988d51faa4d5449b896b02de083a46ac3cd2c2a258a465c96d138a0fc44db435785e608b44998357125e10ec47389c1079a3f4446583f111a9270630185fd045e08b49a088ca936f180c2fe822f045a4d044b6495b88763f5a1abc22f045a1aa41ab494b87ee5a02499c231045a247622a958e91931694aa642f384620d0417988df0e82239c476843d13824ae446442f3846208b44e182f3087624ba179c22d0462270c4808341126a24744a7874112ae24e47df895b1966252c45d881d0b5a562c17984850e4a24f41e68932926b08b411889c32b02270411689b7126a585440e8cb31445270e22a96ba936f08bc11683d5051a0a641ed89d11f523e9c18f89b693830d04117822d1382267c20a8475079a0f54146829919b2442c4e286f72345267e4cf9614938308bc118832506461abcaf149ad88ea5eea4d4cf571e6d2676118822d0483039c180403980723d441204981927a477c4e1495d86965eb2466c6030bfa08bc116809f0ad623324a2c285053a475a48dc6030bfa5da444f80a30ced1d0611782310e81242e2b292f8920b117c22d899c918705944ef48ad839e076c2a648998d62427a403c165141d1d0623e890485e711241ea84848447155c78941a192ba24ba0b2c01d005224e40b281a1100e3e042fe86090e3643c20d0c92f05e624e411181a107020f342fe801d0aca12bc44c8741122122662d088991dfa4fd41c4489988ba11644a995f313811d0649c822307020f34497892308ba117c22c8a1f12361cf44e442f39272088c4568380834324e40d0838105e50e5e48883d713910e062fe801d0052182411681652a190bce50d8939159a24ba0d0c3cd1272088c49782f3159a068448a42f3927224441798725113224e411185b70bfa00740148609046608b40b2871b072e10543b687730701) (ReplayFast.packedGroup 6 0x1b4b0f864f2cc611d402a807d09c2466c7f0407d808a193cb31806d2a0d015602a807d20da138448a407da2ee00bc8b58055298244f4310804125b6441402f84c7053658c202ac02f22d6457c02a906d00fa043c8bb84c7054a04a453c410f80fa0154836915f25a20a948bb80cb805e45ac2638ed680fb0154836915f1f3a137403d918308560a9489e802f22d641b48bb8b3f0f464a7c3a4405580aa13849e3405580da587c327966308ea52641e284e1008e08bc036864f2cc60d6401584272c3e11d47ce8f9f21c207fcabc4031857a0322017c02f20da21ec26d8031231500be017805500fa20bc8c5407d80fa032c8a7407d806201f43d2883b09823b4c8bb407d819201f414b8031098200bc31a8383110a42e486881b1010d01f601884c122be0aac32e807d005e06ec85c80cb229e0b2431f8637110a44f43d494e3021d06ee01884c1005e06ec065c07b019506ee32e807d22be453c1648637227a08b4a718eaf232e464430886eb04d254248828c592199043e43e93fb232d032e01891770196135c8c1865b09820aa41b7822f005e01540e281bb22be441409a81cb076a00ac14092bd021e57d2065c03122ee135c8c1865b098200bc154836f038a06ec8af910503960ed427f828128aa490a018c02f298a465c01880cb0c220154a65956f227a464437582ef06d608fc3f292c5110621e434e85eb0cc50326032913c806300c48af80cb005e53148cb861100aa099c0648065229e0acc83680332ade464482786eb05de1f94962888310f21a742f586648193099c0e082b30191099e150906d04ce032c67d42a1805e24540e0c065229d032e01782830196457c0e0913d05460a2c8368915229d070631a878881970a8401840c984ce41b201ec283054e138a018d4cb227900be017803d019644f2017c03d227a0324866802f21e641b401881c1101e41b48a7806123160aa404187a1104635fc17241c1807a44f406490cd005e462c87981c1232a5144156915f037e0726154917709a60dba0e0c02f23160aa437281c10f5221f4a779176838300bc8c5803d227a43cc8bb82a909a63ffc0439105037e533c8af403d81924334017918b21e600f40e483512322070443c92c50cc213cc85c41c1a0da462c14e82670a0607021a8d06d00ca453c8c5829d007a08d4375904f0fd24b143d4887904ce3d641a8863b220a4654a2893b928a9099e26991768393462c14e8267258a21e425b91912316140c0e444b78c5a4e42133c29d096d07068ca863b0dca3d62064c0c9227a01948a7802f23160a74879803d03820c3418a919504ce464430784d920d9183e879803d264e514c8af839b0c1e50348829197036a5412307d15f005e462c8798fb11f2a460a26cc02f2316032489e829d21e600f482787e90f5201948a794d11ffe13548828fb12305099e064913d005e462c14e861509e61fbc85c423d8dde45da0e0c29d038242e427991910dd6413c1778eda8393183c8ca41c1853a18543f740c9a1e6032401881c0819303240e0c0cb20d90326017918b21e60aa406481bf0366457c88294cf229e3ebc3f987a91eba45da064c2a9299613041b79176805f43cc0e090cd005e453c03284d8805f21ec836803100ba20bc1338051227a42e414d82ed016a00bc07d830d1dea0ad48af81c91fca1f8ca81402f816a00c43db87b90f5e4b143d280c9047a051c01741c180ea0702271cea522bd07060e084d9a27a099e26c94ca838345dc8798065229e00f431381c12306138c9d5906d053652ac15a915f03920da4257805121720bb411e87e50fd21ec43d49300838343cc032914f04ce13640e0906d056e012c05541c18a9e01f414d84d1038229e451b82b503cd099e9d5812b00a220ba0e4c1c5037e460c9d090f280cb099c836806522d621ec8c591770dde07248668503232a0c4c321811f1dbe42e2321c06522d6099c83681c9219a140c8ca917710f6462c02584db00de08d412e865112e2133c8c141c984ce41b4032916b10f6462c8bb86ef050a0c447d78edf0fe242e43fd84f306860bbc8c84065a2ee019486682e500ca4334133906d050a190c37387e10f4e42e4022811f28c6462c27081c88fc31b9c03290cd04ce41b41428f9d1f3e130426284c32316460c326942d0d1a14dc88293e500ce3b5417782ed232213d485c42e58a064652032c26720da260c85c804500ca0c44037828522ee40648c5864d09c2261c4c682e50fc21f943da87fb01f60d0c05986db0dda46440b186230d7201fc83b802a931b099c83684e10c9a0bbcb1d9190930f099c83684e100de193407991c09307188414287ef85da02d401c426784ce45ac3108285198a45da133c061050a099c8c587ef272e3ebc8ca89818a0643323f7c0330fde4b1425bc661209e42e4279919084cf00cc0308285130212dc866831129a21e8c3d092c51046413c13391910bca13cca5190b8896f140c25b9194930326048c184d122ed260626c86270c9a00cc1428fbd0d1a43cc8828fff03661e8c82692c5232a4ea482786f123210e86263917683930a1412e806f28d202a415f915f039244141e383a1157907269ba81c92306520c879497180de08d412e887b09b6462c05580a90c2a223416181cf00ce441225bc4b712d74cac499487f8dca18ec11784d310fe199402f887d220a))) (q (ReplayFast.packedGroup 6 0x3d4a01ec43d0f7500eeab295c10ed100d6127961a8063018c05a878a805f00c48c5802f22d600d42629176806b014c01d906d005e45ac01a803d10fa1ea4a6890cd10f24a7c027914f045e00c48c5861322ee443c2818083010e42e48ca805f10fe44148af8c59016500f6018918b047a00f48c180530062462c017916b27da465401d906d006a45dc01f80830f4a20ec28785cb271a06c40e4403f80ba260201ec031005e00ec01e854f09d500ee8bb803f232200ec8a78065227a01241168031231618fc029802f22d61bbc80f90192172433408f80bb12ce0bfc037935909ea234201fc031231600ec8a7863f00a600bc8b586130dd61994a848879219a4a7c8bb92fd00022234172403b80a600f4018918b005e45ac7ce806d007618e426f917723061bbc042803f232257ec89e82af288e18cc8cb9139127100fe018918b22ee1bbc029802f22d619a443c929f221e42e401f8fd3227900fe1578eae807700c48c5823d0076014c017916b0062462c30994608077014c017916b0062462c309803b2172010489e82af1d5e4644375866510f24a7c01f90f329c6465c01e84a10a36137c8c14053819641b4018918b00fa014c8c880c9229e01b41418f9d0c5e012432d9446819300c4148918a80a70a0c018918b005e45ac1548291053a0a9c836914f227a457c02990b9254a219486694512329014e2499197007a00c48c5802f22d63e747cf82fb04fe465431d84df00a645da01ec03d20da0324065c0310552462a064c0312316032c064802f22d600f483680350062462c309887d0f52043c85c91771eba433428191951d7221fc8a7410f8062462c017916b10f24a7c8879176819303248bb803123161ea443e94e0819345dc8af802f22d600f483680350062462c3098f5d110243348828503232a18ec37186671ec621e485c929f0192460ca40903121e6453c1178c58819300f48368031231600bc8b585430d1a22e4301914f18b21b74059c1bf21e501f614e913c807b013c8a7806d0062462c03e80b3053a00f4024913c8167013c8a788b900fa150c03680c927923bd4059913d009253f44ab8347021a0ca4bb28252816701f4027914f00da03249ed90f31dea4f2445c8543016642e4022834722be5264a5d40c980fa013c8a788b90062462c7ce8f9f055e0acc89e915f016642e48bb86ef0a7a0ee4017916b008200c48c58613258a4bd412190f306c2075c1008166816700bc3d3916a80fb013c8a7802f22d602cc14182af227a01f48c1802f22d602cc141804f229e0abc89e82b322be520c87980312316591c45c80c9061621e4065c23d0cd10326017916b23060abc89e82b322be53fc8cb828300820214036822f0a9a1454289802b0176032443c92c51e3e4644484946c819300c48c5802f22d64fb433491950dd624248c840b3a3060214027914f117214a4b23806d045e00bc8b580312316184c7ce8f9f27923bd41cd8475015a02ac0ca9765021a44142a690cd00c61454454802b21e607fc08940858062462c017916b008a011c02490b921e644f428e892a81030d64ade4073808e4f1c01581370a99013e018918b0522013a029cea12305013e029804f2199014e017916b0062462c80c9176809f00c48c5863f005e45ac3098503232a2234372800128c100c6027914f019200c4029949520d900c6029906d009e00c48a74053805e45ac1d0804f229e0a3c029915f005e45ac027914f00e602cc87980cb227a0aec040806104c6186404240cb80c2188414482628167014c8af804f229e53040644085a87a4642040c04f229e0a3c8ca807300a6457c027914f00c2020489e94c121e625ac9f94073809e453c0648073220a014c8af804f229e0184017916b006a530415d90f303660a3c04287a30f424a7c4118fcb1266465c8ca948f287a42e4252919080e74dd48c14053809e453c030802f22d600d4149807300a61fcc3d49031010a460c0dc93752209014e027914f005e45ac01a80cb219a014c80a910480a7013c8a78061052600bc8b580350196020c3d087b5219a020489e937500f2460c02990f304c617944314053845a013c8a78053026a00ac059831101f5032e027914f0a0624cc8ca4081809e0702039c02f074245aa027c02f22d6013c15b906d074200bc8b5804f056244f4039928d0f4501ce03990f3005e45ac02782b720da00d415a915f056244f4141822f29a220a4866910518b201f63d390b880e700bc8b5804f056e41b415a915f056244f48bb84c7053d015603d8934809f043c03e906d005e45ac02a90f31f3a45dc263808122be0a7c89e82a5038a01cc96889350196013c09581ba838b45dc03e808122be41b41528055005e45ac263810f025229e40ddca2b09ba079a040c07d20da4b6c882805f005e45ac263810f00aa43cc01f80810f464a7c7e59197037642e4a478749227906ee017916b076644f41c2871e821f01f4836805521e606fc0d9915f25b6441203ec02f22d60154879803f1f3a23e489e807d021e433485c9177005e45ac05a862105da58cc09380390f620a64415915f07660e642619182821f3e7447c913d00da587c327966300aa43cc8bb802f22d600fca1684e127a604340d88195220a04bc08791832702076c8cb915f0a420a643e0410f898650da03ec04500fa047ca34407d808a) (q (ReplayFast.packedGroup 6 0x239230cc877132117962cf93450ace153c24b849b0a4a052448b44e389c62552298c53113c1148624d85208a675a1c33b45318b4614c451085bb0bba14c451088e50936126450e874b0a6624c40f585a10bca159c504944112aa16cc30c45e58bca14ce4728a1d0a9e126c9f38e9b028214ca298c8e509364d142a7853127ce3a6c0a08a1d0a67114c4d9858b13f514c69a2854f0e9a125c24d8499126207ac321856713f628242cf85b1106621143cd85250a4614cc298814102a21c440b787250e5e26cc4e5835307d6456a321d3450bcb153c2f2463f83024a7424ac4950a6518f605f853c8c770144434463789d618ce2968f528c3716d430cc8311321184ea0c931c8c2328242ad89128c1f125c24d8fcf0e2e4c5a27fc75d073613fa305c743005d1826a4e85248c0f114caba45e58bca24c2301c15503fd17f63a6849b093216c4a988f3c8bf30f5c49145e593f6244c24b849b0a3b167c0a487d12d6510ae2158a1c89ff1d0c397802e885717942a785650ad6147421589fb09fe117c2b585650a9e1d2c24b849b093216745048913126216c47da85a51366436c0a08525108220c426b8f7a885710ac4fd89551412244c51089310b7a11fcb4a962d038226ca28ec56b0a9e27ec28e89128bd70d4c1f590088bcb10ac4da89548b1b16842cf89fe8a430e0c42585328a3b168424b849b02921f447a244ff89fe278428dc5a327a9143e2d08497093614940a4891289ff278450e850f0a3616f44fd95830aca15ac51085a103ee07ac50489130b6213fa28dc42b12a9143e2158955052624c227fc74b0936126441887cd1e8a24c2275c1ed093612642bf87df0421138e2da8a2089b310f4b0a44b78d1e4a3a252c45d0be217b445d87d9103a3d4c10893bf2c2910ae215934489270284091442b8ad610ac48943b98b660ee442887df238510ae2b2842b1412153c2d983b910a21f7c7f18175092627ec2ca81ed0936126478d89e527aa5c8c51244938b660ee442887df03da0e0c2078f0a8857159421585b3141110ae425854f07722822212d52f10650ee624d81750a650ece225933087571714b2743a188ea09b4192899f084e0f34b134399a47a22dc4d443838932126c409438188ea57321b7c44917810dae2af8fcf0b1622cc2be881911e90d6e21e92e32ca50d461a883d307ae37221a8cb5f079e2dda1a3c075115d0c8e13f93ef01810c2e6f58e6b0e2e3a3a044c28701110bee2de819d25c9099e2e385a703660bec212841d25ca099c10342fb83de51d42c942ef916e48f4364961d193e3cdcb918f5301e605bc392971728da591c937942e85db1aa494742e58b3a0f441a595988577042419340738e1e160c27e401d803a01ca158c01d06b50abe00e889e855b00742fc42ab803a3162049c01d01250a9600e882680ff007403f42a1803a1b2a14fc01d1dc50a4e00e8edc85030074b94427f803a4e3a134c01d0e01099e00e924484c7007441f4243803a469211fc01d1e4508f600e88d0846700745254231803a21b2117c01d157508b600e90e8842f0074a8f4201803a4c420cec01d033907fe00e96b483970074a0741c9803a1b3a0e2c01d0d99070600e9488837f007435e41bb803a58f20dcc01d27e106ce00e9356834b007497d4163803a509a089c01d0d41032e00e86be81670074afc4053803a581201ec01d2af500ce00e860a80570074015402985ee095a00ec0cb0039008e2d293d6803b00740b1833b13bd0076059801d11c6044c0b1890113be0cc44cb401d806625bc0598113007a08c411680531386181c2fe822f003a0b1401186ad042e11f40b183231e9e047c4bb90b280475da40298113004602141ff402380a608b411782c50146180c011823308f200a41e5873d097d00a601180292cb6069a00ec03312de02cc089803d046208b402989c3045e008c0148233034a0afc0b1897b003a0eac23c83c107861cf40d341a5806625bc059803d0366014e02985bb0b4a1d3c0f780290c1256843b988ef121653a2029c7d300a6044c30385fd0d5a1e140d240538e825e54b6340338bfa25bc059803d037206ec30480530e3a1d04089822f1f0200ccbca914d2196058c1718754806725bc05981b90376014c7c085fd0c121c740d8822f045a027c16286f50dee08bc1168163037e476c8dc90a1245600cc82641bf845a3fd20ddc1130fa61e142d2863d119a55ca0dcc0531f0217f4304871d233106ce072812a834b08b48c9913f05de058a087c85f11e900f64b780b30226043c0298a1b12a600741f489df1222272401e8a1e821f25bc05985fd0c121c7450d8f810226181c11691992276058c17682ef05c6111c85b918f0eae186c45a810f01ca5da43cf8ed911b1044e3e981a4816702cc065c0cb034902ce49789df118602cc089816306621dfc3a08996822708b40d940b393be230c1168785227e02cc0b18113143106ce50d913f02c6044e17682ef1ecd043e087845f1f7e241448088ec821f23644f3846b08d224fc480898e81970b8c0b140c980123b32059c33f02c502162298e9a8107108c2c6876e80fb03942d385c702162a32036c0e529bd01960b4820280bf04bc01b8030804f251489f401d8bfa00740118609004e1c6c08e8380807f22dc91e85b5007e084202ec56b25f1014e229894a809f1a3c27e403faad6) (ReplayFast.packedGroup 6 0x1f6c3cb8809061d0e46228824506a60e4224dc57123091266226879107ce069412894d28857168c78240d981b2072a1b7c36f08131b8454e440780c603d41d3c7cf000a11242d096a903f604bc01b94a486b711ac3a681ed247a22dc1d3881084ef0d4c1f4962682270b5423a831f2476500ca7382770225099e2d087cd115653c478140139e6e004c858405f8e4a5a8a009c00500be48ba002c013000a10ac1ad82672f6e23921adc42b080e004e2048a17002627841ad80052e260ce44cc4409800a0d6c23f842b28f2182450e438388f21cf4206401380260016002895480272014472400f8e7a5a8a005c09f02490016009842b0b360014007858c800b002c21585af0026166c0f5849b093228743a584490afe20541c187d5116621840fd92490eb6174c061816d000a275c29284090856141c46e963713d1003e3a58a1c800b004c0f58499093610ac2cd85af102a22cc924857f0faa07ec0fc879f0be617c400285ed0bd217bc22e800f0909002e21585af0016004c2cd81eb09361264512874b089215fc40a83830faa22cc430924902da2812204c26708550d6e510800b86b6002c21585ad0026166c24d84992bee1d340f5944f0fb222ec2038f7712aa0db6ad796dd1e6d0d6e21585ad0026166c24d84990e9a07ac133944e8017002c4f0842b0b5a004c2cd849b093257dc3a681eb289e13ac3ea881d0876117c242922f0386244a007c36d29e2003a005c1b10bca181c4aa842b0936126400995f7117646742cd874d03d616b4a27843b06b6002c3e484088c0f10ac2d680130b36126c24c95f70e9a07aca2787d911762504ad7835b1e6e1abc4ec85fd81e651b22f2c8e5085616b4009849b093257dc45d85c702163bfc22b87610d5e1412292d6ab13ed148633786fe89d7004c215859b03d6126c24c874d0b5a15fa252c5c70216141224bc43b030216cc77c442588ba0e221dcc73d1239004e1dc8013141910362e285e485e711c42e1861b1fed0ab60ce82188443170c0598220842b0bccb7c4013802624c2075c0d901d600aa009ca1d042a004c133418f88fe0ab2009c215031e288420689fa8017004c005849b093207b422e883109d6206c0c183a5090910362cc874b0936126420393eb28ce25544d981ed0b5e55b20c7c215031e101e504855113f50d6e24d849903da54c42358636831f101c10a854f13f615742068f772be6063c2588599134a27544df871703bf0f3c1ad418fabde063c0ae95ad05ba077c05d809313dd1036a3384250b5a16643a5849b093220c4206442583da2552206c8ab1f9e26ca204c49b093207b440984a4880f0854133c9130abe27ea121c11104cd085610a8931084a1d342158a1d0b3228241218407081216344794409880e16642e195f31206102448384712d2a24342fe81c111fd102623285ad0e9a126c24c944f03d210247c383a50a863d2a203c5990b5a1d743a683b90936126420389551eee18fa203c5990e9a1632121ca090b3216b43a6858d080e566c206824312a910360a0852511b9101e20389e10b32126c24b85ad0ba2218442185230e22219c3cf8525028206c42049393079a4f9c321860711ad101e4eb8599093612643a685ad289e101c2e8886124821d64433879f081a07a42f885ed0bd214849c993af0e31190e22f88d32df2231a31fd44f0efe3e82292c49709361492121c5c3092e3fdc23894fb01764b9412180510a864592212c4251439186e15592e4884b2884215842512aa5104472461188e61dd49534609936617f44fd45e58eda1dc436287848b1b126c24c81ed0b5e513a0acc5150332056488644e3821a51b2212c5af0c11085610a89308323061c0c8827e8647183c3e2421589c60ee42d3861101ca493c10493e72f46105c20a8155064608544a68a110bca27c44d581ed084908560a082150b1a2872191c209082a183c10c818b0646072a307c10301fa00aa2c6c49b128e162c49d42158b560504294849703da18244ff858d1efe3e2c30784d7042a0764a0f89ce8c231844271460983da1822308c8e911ba519c2fe88d28c1f126c31f46098932126c3a58599289d17f62ce860e8bcb169c1dc85b10b66284c4a692bf2f46233c0d944258e96125c24d84990b3a1c5c212458d892e126c24c85970c1114962cb852510864c2a207c1032bd5102624d84990ba2103c42f8409080e20c2271c42b0b5614a450e849b09321d2c2cc84e3289d14c623b87e68a4310dc1ee840f89361264107840d081e513a287c5990ba1138e1dc84971f0e3dec26b856e885728341dcd36b09c6282421589310a1e16c43a685310ef227ec0f5859f0bfa16341c189cb115622ec50e8a170772404442c89992bfa2622287c5210a6110ae298877703ee169414990c3028228842f285310a1e27ec50e859d0e9610ac24b849b093227bc4aa855303da18222f2c4e31411163624d84990e9a16c441845218eee2882287c4e30b6216d4494829312910ee60f5874d09c610ac4f78a09122618442d883b912aa52440b78a1d0b421482271c8e50b6e21c432181eb0a62126c24c87770b1a138c50289ff0e9a143c30d89468a1f201429844e38c864d14298858d0eee07ac2b3854f0936126427185e5144a21043a688310b6a20144ac44e383d6126c24c874b0a1e2104418880509c5190e49885312b36)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e92479c2a9051e475a471c2a9053646d235dc6bb11c523be375920e91db1aa4bac48e98dfa1bec31184b1097619f2472c5631b211bc633880328d0f1a1c32486f10db1238e23982ae91bb0fe4164483dad7a23dc16a85bf04e21decb2888d484e30b5493f979b04e220f40dc45e38bc63c34b5048d98b32502a46bc6a90ef5234eb6d96a291a32ca42af8d00827f109c09f933a919f1704b2846818bf61a02466c6e522e5230ea2a82c891535ebc93140a980de02a243fc51310fd22469548890912f180495e408183360202448c8530c9a0b2243fc7371121214e164887f05810a468bd8291228920f641e80328faf1f5c78148278fb248f43e7924110be52ca3f0c7df24061b9490547df8dc21bac90247db848a534c93147c1968a15745a147a18a7e1b6435188268da312c405f45cf8886110460b44d58b3615742e744c989aa1324842403980722b4a35cc449117652e445f405991ea4a6c7a2403f8956016201cc03f10a600e47d28fa3063e1f4c2588a550a524ab495590230fb62a6c0d885d10f82217c430886724821e7c5358afd0f42117403188728c2b1704ae3430988a20c2201fc5cb007e1dfa27ac6c92e1500fe42985cb00121e1201cc0391152153c3e98a5510a61aa46bd803f095a13d481187c10ba203cc42f946d116e1abc53595af15f913d616e84512bda57bc2108309036512b62a09368807f2f7445440399152153c3e98a5510a6114401c84ad06a657cc81187c10ba203cc42f84b10fbe0b741f58a6b15fa117401f84bd1dea231406d44ad807222a42a787d314aa214c29488970fb606c425690230f82174442f886110ce49043cf8a6b15fa1f8443944ad85ba1144af695ef084206cc127978c8073172c454854f0fa6295425688c31152150498790cf1152172c7d192eb10a62f742b485bf08a20b8c2068e9d083e108436888cd227e4b7c91986b90d46463497b861509ea42ec95480b5128a00e2466c2dd049e12f406d48c7896215da461c0f318a522a64548d571152230c004885291874c3c454ccc92309227e19c8aa4912f116422d8a98853f0a7c74e488d8b963c5a445c45f08b2322a39cc6d105421a8c9ee44ada57e044425680ed01664e72256d2bf273a0444059847f0f0a103497687390e660a8435184ac8f5b306c2ae8c268ccf199c3d643b98b820ee2442c59b0b2e3042441ce391b9a5cf460c48699bf221a473c48819c4a303cb9e8dbe90ff18a433b487d8ce2515a429c7d310a521e6bb88e5c90db2ba4b9e8a528f4b172c3d24869ae7a30f2432c5d310c72184433879f0ead21064208aec90af48f445b88559e6e5884ad7485394a62ba455a8851aee22bea425ca532e7a2ad2420ca5715725dc457f483f949a2b64556977115c120ee0f996e8906b0f3c7dd47a58aee1e92419c78525d51e960b387a4905f290c52f8a652ee229b23d2d0a9104a43aa06dc7a501b600aa412c825149e28e40a38aae90530fdc86b482785b20c1a409cafb15d22ad41b58a3c901f0ffc1a89154901301c495d47ef8b5e479a1a8c7ef06a238023fdcb4d0ff3157c6cd47ef86a21fba3f9c1a3033600aa3f8d65b07fd1fbe5b483dd1b711fae1b58e348fd3372472787171c691f9622f885f2c06219a3f1ca3f0abe2baa3f0c0630f4322dcad78ad30f422bea3efca9b0b961dfc3e247db822e2bf42d685d110ce1e7c5698afb147a4e4c56247d1956a3f3c57447c995d22bec38b8ab48f8b15dc8c247c1a046174442f923d14d65f1c79b8ad68f732bec55a8ed115d11ede1a983ca8d471aac35180328f4b1e9401547b18b32165c57547af88be5be23d3c7a716da0f3c5b147a99f9e2e1a3d3c3d707ba36f21b5c14b06d51e9699d80c08f470fdc12280912ba91e2e21b87f881d3064c3c540d781ae03a23d0c8b71ea648f42eb89272f3e136438186171e7600423c9c3dd0abe083a3c7d5652b825bfa3c5c18900551e2657f8fcf15711e1e1e9897482d3008400b81688a4b14945c7476f823639fa328d6cd09ed126e01084be8477046c24d40e981d200aa11cc239047619423b6c18326da00520e3c14b038d1da623a959c8cc70b543314757887a5d04b0a475582ba4e123a4c44103f51d162fd94168e831134939471d8efa4daa38dc4552f611c6693b8fce83ff035c2c181ff039604fa385cde50e2e398a380c7752b8d198e36b88d52d79194632886628dc711f4a3c46ddaee2398a369c7cf18c91b3e23894e481b3171cbd185a70486508c06c8a8c8d9b05740f046cb82b603a4a7d461b81e2186a35fc7030d6a222c33244a9895213da35ec6170e32225c32e46a1848a48ca34ec13f005500c639888570cb90016002803082a700140a945e7800a179a346c0052cfd005600280148cd300143c94667800a1e1a008c0050021199600288348cc7001442a4661800a4ec232ec00510a51946002878e8c87137437e463f866635a231bc5730bc1186e7ec956f254118260a381491bad181e05f93e48be7118c0b9814927c117c63118532809b114c02645ef8b423fb21ddc2d508f607c43a785c9123a1b1c369843325061c2c1dd87448bdb500c3f545e9823615c48b641c1ad2e07022f2c59b185d16361eb93948aff1dfcb5345258abe399a17dc0ef251d01362d29511040e013405dc47705f602ec9bc44eb88da0fb4a72430f8fb2) (ReplayFast.packedGroup 6 0xf545b449ff96560f545b547db848a498c3ed8f6d2f5d27f61cc87cc93f70e6440d49f9ac52562a4fbc3cf092d27d6085812693e3028c9d249ef8dce461a265d1f923fe132c84649e9880a262420149e7ab4e2e7a4f2c6e722f1054e0978152863b0f3426c42e1863a0b822bdc5992f3d14d62ac85ad08ca1cbc29a857b03d11b7e2d687cd0f9e1f5445b8861116a56bc36f85d28a6b3cf40bb853493c31e7c3d7479b917a1e6c92e49df8ab2275442f884924721c94a5b887582de21d24edc74d08d248e440b87270e5619724ecd3712699275ea9680b108320edc19248df8d92237a4eac5ab1df5273619c8af4937b0ce45ec43bf86622f6a15dc5c9123a1b1c08482bb077e26f218ec31d139908ee2e5823a8c1318245fa814b184127463a7847d24ae0b54228941b2ac603fc158803d2c7e52a24e7d71907e6198a4e6d7092641272e3a7831f05aa256415895630f09126623c9478823b11e43a7845106a607bc21982d72c160f9cb378499023a5a8c03b92ce93932444b7c49c58ab2083a1c7c35307d209141c796e11fd109ce07183e9048a498cbd782d7042e02341399576938324a462649bf884e10641c9465d8f1a19724ddc3e119e114d63978534936f3cf456249b59de238024d9c1092d5e3c3a023c047025515be2b791849363041c4d5c08f0249263e083898e935311ac78a49a59e7a321a4cec8051ca1266e2338f149333099c21e960906b60ba4781489d8e06179c44e458da5d60ee43c241b788ba16320dac43b0b3616bc22e81b70ba2083c0da8872932f49047a34995a5323d1a0e3c3d3038d0fee1fd91ea932710e421b8a868597092c1654991814604aa4c7c08f025126360a681430009262623a9330930f0b544e1498381fe0414015498184de0c9a4bdc33b19c525debe6940b1c0106f619f8bd0836f10ec4bb81b72c2a1f340de8ea892ef48bc21d81b7038658524bac33f18c125c62018cad22c125be086974a92d710148b0978107be440227ac10d09e923fe0b9846311fd1c062e0870091d3043436495e111d125661f3971892af201465d4955837e1bea4a9c7cf10d125360b793e09297112c9e74949889e038c4e18e1529f5251e0b98ac6928b11a43a68e0e92835aac61e493f9672157c6b046a78d4e4f7241fc80518d9152e3f7854b0d5e03cc41f493b9276472232ac6552a6d24ee14691e0907f0c4441f48e5812e0492435d3cb0ef51f0647287c08c5f4d3c8894603afa621aa0dac1b527fd125e23184968a7f056c30140298c5e00a20dbc59b036d0dd61ee837480ff14fc03f46bb8eea1aea3efc6ed0fbd1b361fa86cc8eab0fdc3aa49398aa23ba21d9c46d076513fe29484fe926b1554b16488b88ba222a02ec5a500b924c601c8aee925f136c989492b85aa3b9a02acf9700a924a623a89ba8bcf185c2f349258876249248bc45d1df1245622494c685031144140491388b61174636491188b6117c22e8c6e921b11646c149078b32241a484c39910bd241e21e820e920b166c21d820e92070f7421b820e920322ec3ec836c91ff051c9f0454b81e60c542a5486b90d62df246bc339197520fe094917328a6450a1d5c47f02160eaa2a5d0dd06224aa48e643ab8a960eaa41ec3311529204e1988b368c1f157c61345e3879a1b4a2e7c55f1da10c8e0858eff1e2210542108199033e09fc06082030166011c091421b807a498a0b0c03d024d05662e1815902c20374068860f0166086a0b0c5c302b2058419180b30c1e06e2176d441192d05862298161040506e69218421018101fe9a7807e80d329dc2e79366807300e40349551007201a42e58813089a0b54354830305da03b436485e303725af437c811903e624d2409c5cb007201a4237844d0ef63b0436b883c8f73029433a88dc8f1f2184369d2410da51e26a058ac880d300e403487b927b21e3c01c87b91eee408c46b87888f73045c03485cb271a4612034c03900d21134409883f0dee1ee4938842106061a8400c84b1145120fe01c806910261ee49388421003259ac25e8c47096256c405547b98072204c3c78f7720461ec43c4cae91992174443092410f721e22409c06911fe204c41f801891ff00e4034844d10260fcc1229237246a108485783032d161bdcb6a478f807240dc0344189a3a20a148d7406980d200e43c7890111fe3ddc8118189096219fc8c68af50cbe2b7a0c4c7d30311240677988ff80d23bd4258803900d21e3c53f8473089a19fc54d848b0522076cbbd418994fa29cc5408189150500ee2e092eb00751e3e3c785cb022e23e64639184905f1ac4382478f80d2172c417877b007217043c796510e7a1954a9b96a31025235e3e98a54912345141479062905f01a4417883f896202ba417c06914fe5dec258867e8da7555c36947a582de003a2a6c6b126dd0b0e28390bc831329ec52286b92d9101a601c80692a4600e40349409102501a6258803900d202a6226958480d302a401c844d0b9620fc03487a5091611cc23888d72d0902a62588039089a56149548039089a561405440db95ee29b4ad98afe81531e9401c844d0b7e122c3e98ff7083e1084239979b107e0b0c12280a90122036c28a81892b7a075c2a68725105d0b0e16183030d0e141241fc7a5112120be52a883f108220bc23581e91dda15742838ae68f4b00e41fc83f30fa6)) (q (ReplayFast.packedGroup 6 0x3260c5944101910446b6c88f48193062c4ed80c90d9e044401c844b126206741a983e702710676367847f246e4e7401c96552cda11fc91b85cb0ae2046c4488b2882234afc088847f246e1724b4a939d0072112c3a785cb2d26085cb48857102365f040ce94fb2caa0bd46a58b288d9f112cb008afb12622ba4a1a8a52827316ac08d91530ba221845888f4d173903260c589db147a2bec09c80c9166e2a5209cd2bf022211fc2e4969508960bcc10b86cf07ce04e2523ca471e8e294259bca53088a2ba457a8cd92d612bde57b8a5100b22b9a4edc18b13b600e406485cb13bf1e1411d49db81922a8a0c6c50729ad062e07c818b13b620140c68e50838338fc2ab8e28831b0634bdb81c093b7062c07c96b915a526762a88c2683831d0c4da802e831703e40c581c1100a021460a41c1831603e40e08ad288e316644ef41c188e20704529482f8e5e2b12179c5a721860bcc10446b38f9e49043598e7b0fc75a946bb46b38b36112402c875b1aca1a5c73a418b81f2062c4ce84690b36201425286af2f9a1c121bdc03906f62a5c1bd8aff14822be45768f4724fa5a921bdc0390b5a0dec3598a8f0d725b2402c8b368d6711a42d6859b0b86174438288610d621f3c57396a51475170e25890a886f7166c2348af70fc620ba0c7c5590aa22e1a098c4690e9a0b3c222859b03d63c4c38292390de6217c43088670d661cbc34c88110f9e3fc44ed813103f1062e57e85ad15f62ba402c8a3c81f30dec07c8d7882c303949f38047031d03e607c85c306f6042c7889587030a062c0b08331066a331a5ded587177929ce07395d712bd25e62e4810b2d89170e2e1944101f1170e539837b01f2116c2e1807d0216171c2828bfd17fe2c1c5fa86af0b3225e22e1c45b0b8601f408584b10a0a2ff45ff8b0717e21abc2cc85630e0929ce1bd80f914e6116c08585c70a0a1abc6288dfb16c63784a1a8de898a310ec2cd81c30e0a2d5c2a88b5894e7170c1bd80f9021612c4282833118a2039c6328a73269e13ec9c8812498cb039c3548d9302c931466968d371a722cbc2d68058964f1f3c9208c6486f703e424980f9010a31445f38c5106f62c9a66cd27d1e8d2c9e5a68da31dc221843e796b31b352b5e34786f286f7314407c837b08fe12042e586058c0a10321bdd5f30b86042c28284b10d5e0dec2cd87c10e0a2d446c385f91b3d256e19c8335164d181623f8ad709624f8a09cc5c908fe5a549ce895b2c364afc22986050272549a512c09f0031063623b83532be20fac0c69671081e2892188c31123a1314607c944118a1331619c83351a2532b66b08c8b867e39c24dec331137931bebdb8e8298a303e462889f581ce27d2628c0f918a2124e08585c72f6e3c440c2818b04d21414249941898a303e404280f9077e29dc22d810b066235d459c8c6f0387166c2d687052e0a23f40e18c5098df1abcb5f40f981f22a92632d4f10af503e607c8ab498c735842ae8d54844701149ac40f981f220f4b2c89cc81f32bec07c883d06720cd4228893114a62bd453f83f710521b4c56f8861044503e657d845b107a24c401c84510b5603e4287890710c20f343698a5298b3172cbe2856e909f1cbc79e884f1dd5314e3549640938b16ac22c843d0b320f5c4e2495f81ce1aa44af816485c33edc9af41398e9e07c409c82e108653086072812697bb10bc1924bd9812a075434e4bcb8ef60eba1bbcfcf0e2e05441bb4bbf8e8a1462540c1872ec528aeabc84cb9442048a151c5a71f850a5e2d38a808517169c5154289851241cc8d9829723410a26144828b054641fa144d1d50512426a264cbbf0992132a5dfc4c3099e13448434b6d8132023c015455b8ab639fa306c0df26b50f0630683c096d706c45b542af88420b641574a0f96da283c6d283351a152db66c58e43066e33d25b5d5350edd27ee22e89fb2df12d0e0f081dd014215b259fc1dd013e5c82598c6c92d352cb607f95f496574bfc7e24b23907609a2590c9fd2e792c0e19d833119a92aee23b840f04322aec0934ad9a47a22dc1b64ad782160862566d36128de04820e4c10d0b7e072255ec09f24952a6654c8e90855b11dc1564abb832e09a254cc7432da600ba504c12b141209a2546c0a302492a06515940094f70b9c40841c9a8da164c28981c894e7042c2e38a4d80fe14122adc55b1cb1292e097814f00091db60a2876c948b120450b4a438b8a0434b884a17942e37aa515c0e509623a7a50ec1070249072e0e58095143928a60509554944b03f404f8a1303b926ce16a89b29447048416b8a21820e00aa0e5ceff1e2210840c2818b039600f4abc4a1f86960f3cbd64a1d9e22042c0c2818b143700f4090421b85ba086a4d9cf0f2e9211ec0848185031626cc01e800a942b09b48d5892b07e2285250cc08b0055285ebd48d0c942b041407f8f490055086e16a821a8cab11e496794b70caa1dc2509c15702be00aa3d1c16f2ce5086e3d1821a94230fc4ba748a9848a0fdc4544a0f86820ce466a42d785ae55e2506c229045620423c6c72f16d100563c6801493af3c44085807928325e1a1dec77327ae559c36293692f0e1bf408383bc902f1ac4ae14813902e204c5ba481786720ccc59844118822205a3b5c46d0eea1b1c4eb876a9413041caee4a07868e1412502c3ed26f5044e22881129407) (q (ReplayFast.packedGroup 6 0x1a662cb8e768a93014c27e437f8072292c23385af2d5616fc34f87b10b8621cc2e8816f10be218425888570f9e02fc5768aff14821a647a296a314ae169c2a4437b8f620dfc1bd85bf007216bc2e185d110be218425888b7248202fc06d8a470b4e4a5441d84bd01d51a663c48a4086ff1a6401c837f0b32119c2d784b10c0621cc2e8816f10c2003c92088c31e8e2bdc51d46998b4e404c25e823c86ff11cc01c85c10e9e112c34c81ef0b4e4a54103848b06fe202c531469988ce454c25886030d321e94439431186225892461ca2d28162a2234cc46710e6251c51f42958012032414a869890b7025450c4295852a29aa413c77b27b10a561fa82dd08960a549ec848b08420064369c095011600ac1349578882715a4209429587ea112c2e5937d0ef6543ca91916109624aa433f9179197645448c68507052a3122209c413014258dc09482ab8556079234cc0091496032436986992b36252c58e8cc1197e2edc2d68059194d1b4e0648a6a8d3f1a7c7b2448f8896123a34cca6b19761a643698cbf18c2039c4138855866e3132413c3f30fb51b4eacd8bb68d330ccc65d460d8a9a33022bfcf2512610686228843d10c2219c0d086d2895324141e68698841311244134009801212a40428a4b041221542f28aef0b96216c08d88c308a21aa4aa380e70c1a0b5c66d8cd709fa26c450994790afe160c27786af129e04fa461c3311ad1216e23396252dda03ccb638e8690ab0cc4b2c8d688d1b16642cb8e648413002471f416d91861bf2041c5a700da0394ab840098952021452580c910aa002404182090362216c53b84670b5e07b48a988f902da084c2eb80f709621eb466f874d120227f47f8924103f207ec097868d0662594c6b94cdf9cf2157472f48f9a2a6119cb7683311ae908262e580090efe08242a2c4b10c0508262e588f88107519c14b965904120cc449f400988ce16bc3a780092d8e1b149b4947901e6020c2a28cdb04264f942d3816d94ee16bc3ec923d0f9e490442f83311ae6249c5ed816d1ac1215652584a9010a119c66f85bf0b5e3f1c42a8c570ba1215642f923d116e21547284cdfad8e12c40798fc723ba589266dc421082a551c49844a9810a292c06484a899b3039cb1b8c6499af319449844a9895232ba662c09f141112a6254885b92621b062588c648953314464b42098b7e169c22981ef0b96592c104885b0b26298c3bf85130d8246140df8053095215da64ac59b0b2e2eba628c33118c117962cc85e4826704cc4084be58b32165c73949d38b32165c654429788a60a5a3d1c8ab116648f43ce82110f465aa240bc697088e205a182c0e7060902160428e831496021419c8e3e91af166c23385af10e658942e8806301ea21849208c50810b292c46b8be5010a274c19c8c370b5e3a547388915066208746b883cd198a039c3ed4c5f90c21f3cada90b093a7392c4e98c57896247724e9c5cb0f0a292c23385af182a166c43996250ba2018c07a88610962274c283917893a7490471589d318a321641d348d78192292c46b8c9697fb2ff419c833118bd2ff664a833318ad2f96577803915452cde0739636949703e46bc4a2580c600da4a6c55d0ea920369de80a1028225340f2478f8dce1bb4ae1469988a21e3c287419186a6114c0ae95ad03222cfa1f1c45d087a16bc0f685990e96154449c890710e6217c430833b030205ec92083e3124e15ec406871305d25d52008c45d087a16bc2cc850f2f8e21cc379889b0e0a21843f280630d3249040088713124d1db62cd845d0b5e217c430923d0f9e1db2333c6672c651db62eb8213245e292c85847558b323d1c2839548869349c420f83f50162112c512971e81f303e41a483f5089636bc0648c6d154a1d543358f2524e22f9c23986d31b6224042e447559b361db45f38d23154a16bc1fa844b0eaa368c59b8dad01621dd49388be51b612cde22385991e8e535c45985070f3a36440fc814108251db6acd8aa48eab15442d78a5910be218491e8f4d253a0d4c6c244138ad24ef21a4cdaf01f203246368d8d1b360d242a8855d1b4612c46c84349887a11742d781ed0b321d2c2e8890710c220643e79241124e15ec388834917ce178ca788d2286930f34229815d1fe655d41a48d8508260f541748cd70eaa348a2f1c45108ba16bc2cc85d1120a178c430415380c6054c0fc40c58b5e48f479d85d704260e2475e8179166d00de22291bf018a07e401b876c81f303e46bc4be5883e2f367a68900966f00dc002489d8d262272386c68f00d903e6064870d01f22d32528d55b0ff75b74b1240f98ff62a94acd8be70b3631b42d7844b281617446c280f910c1123e1f9848e93b716642cb8d9c8e1b03243868d8d169a276c07285a70ff631b42d78daf0a1e2184920804f0af5277e47a8d9a93b731b40da8be691232f3419f8be48e1b1c343fd85cb10b61dfc47c823a90b700249b4823b0a824612386c5cb154600e44ef46cfa48e172207cc35307ce3d346d740c98192201407c45c98b92368a064c0c9154917263a1802f1b621cbc6c240f9819203e46c6419d84d204aa064c0c9100a06720b2c95f02ca0ae615c95688193032455a435f8e1a0d7a17acbfb00b237720cec0c901f237220c5c5c7089e216c12196c08193062c23f8eff0192062c23f927101f22b4a09cc8611271) (ReplayFast.packedGroup 6 0x217c22587a506a640b41f397451e9a30f23d2c5af0b32502c3d280591c111e962cc940b18111e863c680af089604749e78bb7194e0d5402c478d8ede48d43c6479582ea15c4890478d9cee165c2af940b1c3d1e2679b8921052a03cc18d946c8edf047465f47398a0e2b822f3c5e713151b662d580a714862bba1bfc59908920dfa359c4b501051ab62f28b8a815f02bc30186ad015e172c3e240af8d5a02bc1b080192b461acc4f8893f2f9a0cec46846b38d5a461426f836100324e9405740c185b603fc06a80c08d5b02bc1b0801914863bca345d665025111c613484fa885f11f43b28733085d0e1e0d491070bc902be1b080190d664aac05782918a8a046a057c3610032172c0578f010f0902be1b080190d661b5c08e85cb015e130425884710ae245fc37386d90ae24fa436b830d0f0a48d4b8581a92cee5c249ef945d220645ec35692a3228a0a448be918100ce185c1c340af8aee02bc33f917f20c645ec154868a8db30d8400c85cb2e321e1235dc5a7202608f2359c1170b961a7c3c191850aee172c34f8783096208ea34fc361003211bc2258ef309211a2e3728a7c8387117c0e1463fae6a2182217c42f28fd183647190748bd323cc8404221821211ecb65819f0332088413497028597025c16545e58a521d0c017857f8f1a2e7a290c4450b3607e2254c3e92e9d11c62e585e888af042423d81f105aa1144b9580e728063b2a0d0c2d508a258fa08ec361255a00660d0923508ae04740d0800914960324acd8b1d08ce14a408d9153003221ca22bc11d0012032458e8457247a217c49c85ab0a52046c2e885991709115e94e8a3286af0d5c654411d8012068452580c902390e3e3a785c50b250d5e6528f4718b5047608e869f13350c46430924119763d1c630411d823a078423683e7197e329c2388cc0823b5aac08e422d8a52172c2b8855903521e54890411d823a156465385970c1a32ea0f0c1e1195614d464141e19272217c45b89a5198104762258cbf0b322754430884324820784116835307ce3d346308bb72bce04740a087112bb6329a116c5290b9615c42ac81a9045a0c44641817722050c46a1a8bb6845b16644ea8861248207843e98c6083c33d1c65d41a1949600240d081e108b616ac294811b173a1664287890710c20f3419a833124822ce4bcf96530d1e1c447648b2883c32ddc0d0c1a10012292c064822d0622266c19a8357133607846299152862308b422d85590b56274c4ea88610f9e210c19a83110fa60e3c65484a9175d0e3e22896b317722e8c4e2838f17510c46628822d992e3f1c4cd41a1801216ac2948a4b019208b40d08b7708b60c4419c8b0f173250fc254431196ee116c188833917ca2e042a88a3b10e6256c0c082731c350c4619c8b1a83430c443e981a122a6266a0d0c45b192a275419c8bb5034232f2188c7d3110a266c64c8bab286a323a116c00914960324116427f9c56141c726422d97fa204c0f0c4671e1648f442f899b127216647e383311ac5017e71996611c7100660c08b6880130c4400c80090896032413f893100be0fd42bf90370bca029c2458e85083e115c6578c2d1e9a1f644308211042617440b780f30a9e079409381e10116034c116434990ae217a13fc3110032002422580c900be0fd457793d90eea49c474280a7083e115c6578349185a3d343ec8211042605bc0798b3f02ae123a02fca4b0192002400c83110a4232bcb55863f08ce16bc2f2827f0ba2217c43087cf2482017c75a8f0301861a3c743961110ad017e439816f171a3a24a0581e900be384231fc019185a1486004801905290c4652580c9001200642e58311264a32bc14a85e51262039c233827f2bbe5892188ca4b003218fc7414295ab362bba13fc5cb0edd00ee92089008033002401d8a4b052a09fc18892710842107c1fa807f27b20b74233844b19b6454c24780f32c4a153cbd58269198a0064abc8a132e41123e094812706f7022c134431184fe00ec14a80092b72519c01c83f50896294c57e89010f9e490457d8f4d2d523ad4781924906a60504061868f0e2213ec1ca8f8929964aa43dc427f801200ec9be85cb104d037673880d18aba396a03fc2dd02ba56b406880dd04fe03a404581dc80770a541bd800900fe566c5258467007615148a985bf0b5e1744439885f02de12c442b8cd7173e16bc8a985d110c21f3ca0583110896250402c96a91c1a05041a983e711a50c4673d87e3187d00ee3ba85c1091e3c7401d86bb0d4a148423385cb22a6180c2bb831080ff292c2a286b30b321ce4acd878901e651b425886af269e12ec03f936f0db21a2c3d08b9b162a246446b47a18b32172ca0580bf0aee1dec33b921d240240e490d83b30dd23872359c73908961514acd85af0f1203cca3691530d5e12ec2e8936f10c230fc5d086b301ce1e823c4c4670b5e084cb1287dd0b36165c45f8c2b2b66309239cc4670f121514acd85bf22a616bc2e596250ba221cc079886102de51b42589241001e15dc39c87a516723d1c5cb47a58b5e502c3d280591e0634f434b8e068f4b300c5e88e1b129a30023c4c5452b3616fc8a984670b96589443980f302de51b4258800f0aee1e2439cc0e718821ce23c4cb9d0b5e454c2e888610f9e502c7058d432d4a302a1bfc6df03f10dee0048a4b01920dfc1bd469f8b32)))) (q (q (ReplayFast.packedGroup 6 0x56a419f8c1683c3064c01f9153002256a40f08e37067e39ca0f0c0112b5216bc2e888610f9e46fc06390df10be48f418681450906078472989e30725064e01f91530b5e174443092411e8e30dc099c5af023b174443080d1a482111c3ad87cf29e100fe956803f176e00fc9568cbf023a00fc9568ca700221574ad480d10aba172c64b8cc1193e1dfc2d6845f0d721d84357833b0dfa19d462640d1a56e034464f411d807e4ab4008811d194a56a419f8c8e823b4ab401f855d256e12c464f403f807e0e1c25887ac81a317ac2e0891d0e66195c02985c1123a1854363842e807f00440688afb2b52393c73b845d088a153c00885510aba3a1472e80a1123e0f3405082dd018204740f18195032603a470f826907aa00fc68a411d8972284a068c22b01a216bc00885cb023a0bac3bf8ae902661174133923d116e084c079852519be266470483eb2e891496050812501863d9c34786fb2de639e2099cc5725a5047611584450b5e07b42a78361002206c42a8855d04122454175811d0a4a117413385d7090a084c031833b079a04cca4287a28a4b004472891dd25a63cdc05082dd01e612e41348124823b2bf47d5811c84571b8c068411d8a9e004454d811d07ee02940f240378b5e2454104874b088a07b422e82670bae12141098063026603cc459941b0f3a0b34408822b073a00da217d2c70df219bc217450f920212c471641338e9611149248f030e260ba40994483867e3a52068c2eb01a2120c96940d185d6315c19f8cad09620342241c33f1ce2154474141e1802256a40f04393ae46001479b4387933a30b2184c3091ad10e16789893917a90c661758d4e861315446b0411d823a2b4c175d5a90021085e3bf91ea823b047453f41e9a55a29aa0f0c5cb0dc63c5a0c7d6fd07265a2c00b882c82e3382c79e8e7a807f092c01f411d86762a52008c01106c2006406585cb023a25640b889cb0efd05c64ac964b26a50476065801108a20d8400c82d52a8e00441b080190196560408e85cb0f0a00441b080190196029c22882d501ce05c493183070d1e100c8b08b7713fe120c5cf857b2c122da208ec01106c20064065845105aa551c00880cb06c20064ac0869e819700441b080190b96032cb25811d063e3e8c98786e30efd04760088931014e0d8400c85e50dc6029c00889310bca0d8400c92ab261e032e0088931014e0d8400c971912b20fcc33185e4814f0d8400c80a70dc600441b08019014e1d3c2e580cb063e2564b0940cb86c2006405385cb1e2e00440538361139e0062053c01108a20d8400c82d5023a172c05395470d5224c401c86a10612494c91994e701961dfc7d18989070e25c2065c6c305aa11bcb8c895924ae0df41c283790e863b142c8870f0195029e008845106c2006416a811d0b961decaa8818f014e24c401c964b070e3e8c4c440a780220d8400c80e720e2114416a8301049a26240c785cb0ef655440f081b503d2180c053860e83d3047400883610032039c838845105aa0c0412689890b961decaa8818f03c2222c93185af03d21664483940b07c233ba0f4c18f0b960d8400c80110ef6554422882d501ce41c4180824d131207840da926313d230ec73b80a70b2e15dca0589bb23d507867e38976831f172c1b08019023a00443bd955108a20b540b889312c963e8c4c481e082e30d8400c811d0022554422882d501ce41c49318301049a26244b840af831e1492008c2910021029e060946501ca085c08289aa802305c405786db023a0d8400c830d00221b8c18c8b1d014e07b42e88b9f10c21d3423592410e0a07a43208b9d1672111c37987591fe21a4c30b86be802302bc1b080190dc614a40b8811d163a2e7c1758b7717062e740088b3885d705c408e8b1d173e0c641b082eb00310c662cc859717090bae2d785d110be22dc91e846f2ef2248418d831928d905c614880af06c200642f381ed0b5e05c40da845d05d61d2c2cc843d0a1e241ca0597c71e2a21cc43083cd07c203cc0b792411fe215ec49380310e025194b8782171e5e388467786c7130100c630b889b0e0a1904381868300611c06604822d04ee2f1a175c5e702e206d41b080191876519434c81b51876502cbe380f32e1e085c2d7845d10e605bc70f83532b220f3410784391ae508b66048c3d077230b20b8c22d015e0d8400c81710dc639420b8c5e70b5e1dbc2cc85d110c2490442f923d281607b411680af0db60d8400c846b13521c140f497231e6e1c94320816f02e203cc17594652e1e085c3808d3b137237f42238895113a1bca175d2410f9e0d8460a82eb1a9d1dbe1168e4e85d7197475a82eb1e051c0623a82750f6d179e057836100321b8c08e8cc10ede08b42cc85ad0ba2219c3cf811d06c2006464b8c6111364e4c19d87251382321a116c7a1045a15642a28294845b48d43c6822d0f4202bc1b08019023a179c2cc940b0b9638843ba8701052a06a43ca45e78b3216bc2e8885f116e48f423789a90f125de2116d2350f4202bc1b08019023a179c66087750e0208b414a45e78f1a1664057836100321b6c08e830d0b5a17444309241194e31844a88c87088e310c23286f30e0a07a434986410bcd1e861488361003202bc3c687a50f411976320924124921c0c920874b08923c0c9248ff11022185c341865c8f4b16bc2cc85d110c2) (q (ReplayFast.packedGroup 6 0x174443087cf24821264254973d1c6635247a38e368953153c2d785d110c2490401f8dc71a523d1c6e54499982a02d60de854f093212a4b6380b48a4b21849208c3b1f9e309a05ac45d0b5e048c2cd97c70ba221cc43080630f9e48bc858973d029a050c05a8c8b12fe199a1e5c479079512a60de84992d8e08a464a854f0bca179c78985d10baa14942548c608a4b329465185070ad23272254d73d0f9e20743c583310952321cbad8c6c89531b6463444998a9e12642d785c1007e2f3c19d8bbc893308a401f8c7c837b153c114803f0932221464d85d110be218445b87cf110600540de95af0d5e3054220973d0e92030cbc384fd15ae38da00ac8b7247a221401f8c731b822fbc69489a12b5e3cdcb918521237e1114357812f029e0014a3682cf1b860d6c00a44998a9e12a430a85af0a4a153c254861522a611742d78437007e1744107885f10c2219c1e787cf0f3e30f4b768c0909322f9a30ac229192a17946608f2b0bcf21843e7973d194d17961148bb68953153c114826f0b5e12a42e0c59b0b8112a622e85af007e2fcc5e78bff0b2e296421c87e52dda083c254885e84df00fc5d38c9518aa3204795845f06620c9c13787048a4b166c2e888610f9e1492091d15308ba16bc21b8873041e05bc1e783db0245170662f85d08b2300fc5fc833f179d1496ada87488953292c1e6974517d909be19d8a4b18e21abcaf08c44837b2eacb9e8c8e8247048c1378a11037a386a137c26f1775126621b9615079a5d14434442fa5ca0d2c1e78fda87c75874064439f8aae2b7a1c3c03f17f508a606c849304522ba21c2c3311b3508a61c28f77070e0e7c11497711c9d0e7e24992ad073b20f455243878926294a1c2c49306ab2bbc49c88610f9e00fc425432788be1d3421d81eb10be218443388b70f9e1e7c8ce81fb1f8a0e7c53d4319807e24e442f8861116e1f3cb9e83191e7a2aaa18cd73d15710c4622d845f17d50c2679e92310f150bae1e78c08845708ac61e42e98aa218c2091c9bd112102660708099024508ae3978c0884534ab406441058182123c082815d84d256340154131987a30240c0884e802b119c439817b2c4a03d43a68015247100fe1b08011007e0324098815d28ce2eda0aec22b02ba0d8401f8131001200440d88229184e30ec5ed83e3182908ae1b0803f01f2057441e8ad282bb04c41b0803f001214a400883f504560ba42a783870aae15440ae93bd1ca90ba6115836100220c2401f80f908ce04c400485290b9621cc0b7818105d60574a6d8c0884570d840088309026200fc00482e904550c26b07915285d314a4a33838684570d8400883f5007e03e42338131001214a42e5887314a605bc0ae86cd03d2137c2b6413186c200fc06480f9026231841988c9706c200fc0048529019204c495b8f1310c21f3c2cd8c6121be050417480110b96112c1fa82eb04560d4c23693bb2b0a5b6cb459537078508ae1b08011007e002429480c902624adc789885f116e07dc2d589a527b233043ba822b197d04c61748361007e00242d5852901f2004423383090262153c2ab85511cee395419892d307ea2032098c309088a0d8401f80f908ce0ba42cd80090a5200442e58f1310e621840b781810f9e490486f833102820bac70081311ca211e4a3c833329e21d6c7264131866204c4727430986c200fc07c84670b360024294830910e606041888d410632126418481f711f2353a18cc529061226146b888d71ae50c460fb8361007e00242948309070a21843e780f908ce166c439816f05d200442e582eb02825aa46b940158e4e0052175c3f516850ba61b0803f019229ac2cd8361007e002429480f90022119c174835307d62a545458f1310e621840b787cf21be0cc40a08ad30896234a174c467158a166c29485cb0302516c439426f867e0cec5e240ff87ee0d4c13691ab2d5a1b5401580ff05b63b9a114c15d27cd07a60f381dd0a9e2f2201fc01128ce00fa0c8c3eb0321063ebab885e82a730c42588c1e818b166c22e80c504520d6a099c5af0ba2217c91e88732e46118c70640d1867e30da01fd2ad007e318401f8bdb06c200440d8830d22a600fc06883190266318c258830882671174224874b0b5e07b42e897c710e621843e78ff10eda054a068cd73007f4ab40998bb7026600fc8a992ad031e09bc0f48ca701a2218452c85a92b2d07a609981e884df063c22281eb026600fc8a992ad002256a464c86e319861d34795889b25ce117c42f88610e4a0cec3e78c4f237e24a41738c89073e20420c7c011255a00fc099818f2b52172c3c292ab06aa08ae8a983110ba1063e09992ad002232f4ad4833f193104ce01f9153002204cc61d95a9182a16bc2e888612482111c3ad874b10be48f40f6845d2f8e241c2eb833b05d203cc0b78bc7102212a41ce8c08826700fc099818e802b16bc2e8886110be07b443996251fe2204403180148267454c09941e18ba221840c9c7cf248253c43ad418fa2a600fc0c98afb045616bc2e888610f9e437c0a0844510be48f422e97c7120a175c19d80f3079a05bc0c781e11c3e5d142548d1883c31f9474c418f88fa1b1c0f0941b165a0c9c2138419137e5ebc0c7826f2a4e1c1c125869c84570044ad48e4e83c300441f5835310e658940b780f32932506c20c96da832700440c981e11872) (ReplayFast.packedGroup 6 0x48a0efd1ab020905ae0b581dc837b305401bc1bd006e2a520dec1e3006e06f42d7801501e61174109923d007e099c0ef8ab683c708a45358037837a005401b85af01e6117410987d9247a206c08681e301f61d5c6b941e383f60cc46d740378452078c6308229006d07ee2cd8b2683c7043400a41bd94a6005408681bc816b56bc35783a080c722ec3ec8861016a174200ac01515a609bc1168015036200fc0f186db2d8e018c54b8a87001a2a3a031c59b007e09fc19d833105ce018c0fd973d153d07ee2d787cd0f9e48f445b88611202175c8ce825d0ba1018e01f827f0b5e5b1c19d82e7100e2bbc0fd83cd00c64b9a0fdc1fb03be5d1418c8abe85cf5b1c5548a830d92201caf08aef13ee2b2213fd6c715720cec1988a7514961b2440395e115de59f4555425d8a5a2bba0f1c26f045a005401f81e304fe2a1c5498aa306820cac9f48a7104ba1c9413683ad151109fe00a822d04de078c13f8aa306760cfc19593e914fa0974392826d075a2b0a13fc03f04fd078e01f82e7152e2a1c549833903c62a145448341062a29c2173c03f04fe0b9c0fd8aa306760cfc53e8ac3062b0fc42e042e7867e2be213fc33f156509be114801514d508b600a8a5283bf1f34133973d15d506368f48315153904be2d7859b0ba21534063c85f247a5c8c43087cf0b36111429091bf018e04bc91e81ed018b1d342358a0d0725018e21d89170a5a2caa01bc33118d9005601b801500c6296c71780c509623892062c4c123b9018e00a8037018a048c2ae855100c600fc0c6973d0f9e5b1c2878e3e831b08b46df4015806e048c2d78885007e174443087cf248200546e08c111a921104a78875b1c6d005601b80c5024616bc44285d110c21f3c42f88b703da00fc60a973d1a5214842228145002a292c16784672d8e220c6e595af24720d6c32e4015807e00dc09185af110a174443087cf10be08a400a8a431b99048e1148c96818b00dc11480c50246323c6a485af25a638cc2588e25031a38da091c0c50aba154409181df04de38f42588e2684df16bc442803f04de1f3c3ea8861116a174c71f84b11a8e216413f426f91025cf4116c4b11b85077e64684b11921048e60784b1182503164428c971c6a16bc2e888610f9e00fc60a80b7ae7a372205ac6332e45018e60a8037816a09bc09180b7006e060c07d400d8876166c22e85af2e7a05443e687cf13fa3af491e80c510c20f6c2eb821312720d0c031800d0fed060e6b08153aee235ca07dc03f1a6900de05b80370306054c0ef80fb070907ee19881e281f710ec2cd81b101f61f340fd833b0186002c68040fb887611742d7923d116e175c3af852d08ba16bc91e82130bae0c3436d80fa83c710ec3c580c51035077e0a996c71cf1060e21d859b08ba16bc0f6803f120a21cc2e883cd02de217c43087cf03f207ec0a0836306d20b9c0f18811013e51bc7d9415388761b6c22e85af03625cf4bb887cd0f9e48f440e886106620cec2eb82130f1624e407d8daf02a6345c4b78e2082a73a141dc8e1e806f02dc01f8ddd066200fc0c185510aba10ec2cd86db0b5e06c4525803703be08b42e981530f9a07ec061833b024a027c0508cdc82a710ec91e80c502a508b63a6843b0b3611742d781ed10be2184193923d141a1f3c2eb8a25042500de2cd80371bed077e01f8df8830710ec2cd845d0b5e241443985d106760f340b788610f9e49040fc94f102821d6c0f1809f19cd03ee45b806303da1d343b0875f0c82060c40880fb06b60d3c9d9418385a20b4c3df40b797b6454c6138387016e22ac7e78c3a82a711742d785d70ad2084a05bc5af093217442ae86db0ba6142c41b87c312720e1c21c845d036248f42eb821300c602dc16780fb2d8e054a07dc1ed0e9a0d6c408834d030502de03186db0a1620dc44387b5087206c42b480fb03be02dc1ad86b683bf22dcad78be718761c5c0ef822c893314941c3412384de02d40918499095216442ea8d5f0bca359452183391a39179621d859b0bca1f340fd83410186002c66645e588ba16bc91e88b70bae46743b0852d0d5e51b46ad45d58876166cb9e87cd0f9e48f445b881d10c2175cb0a878b02de0f6c6b885af0ba60ce437395af0baa290c69145d599a235145088d248b2302d41378123095212640d885910baa0cfc52185e48bab06c41378123016a12642548591067e39d42ea85e5866236622eac9f30876166c22e85af061a175440d881d247a1f3c2eb821303f226340fd45d5ac2a0cec3c583cd19fe381c2e0d627084e3b9a2c8c59b08ba16bcb9e85510aba1f343e7923d103a2184198833f0bae084c3c585d30ad3018c2858837001b1ed43e1800c8953126401f84a91a5a15442ae8d2f096234aa254c03f09520cfc6ed44a989320cfc2ae8551007e374c2588de2893310ec2cd845d0b5e241443985d1079a05bc43087cf0f8e07e21dfc3bf1a660d0466343bf867e25ea091c26f024603445ea85510aba2f5c2588bd28247048c2c8426f845200fc254826f2d8e0efc24c8cc10ad2316c2e0833118cd1706b8b85bf256d15a622f85ad2e7a15443e688b70ec21abca368cae84df08a4b63861504dd12a6114897519750efe5d785510aba0efa24ccc770aa2157463c84b118e90efe5d684b1176106f61df8be6816b06f4b6380b5110a153c1148c970b5e))) (q (ReplayFast.packedGroup 6 0xf4aeb42d387d60a020f1c01503c6113416b8c3703c6005422682d305af431407182030d9604840aa80d314410b4e169801503c62f9c16b8473255e0cdc5e342d7802a039cb1b8c1b0a0e0b4c5f39153217a30f2169c01503c64c6422685cb2b76198ca7b41e383c6005407184550406055438d90c51445078e60a8c3705ae0ba48a982f305a6078c19c8be905ce2faa0f1c437002a0c3c08681e30142039c09241e38a0e307c0f18c1c861f16bc21b91e90ba603cc1a088670f3e58543c583cd0652302c1738c0c85e70ce45f342e985d200540e5833917490ba600a89b3068204345d180e700150b5e16b8c3685cf10f42cc85af03c610245e042d785ae0ce452542d7802a039ca0342d3ab020052168c4752b950aae29489b484735f0c5b541e992be09520d0c6032cb90646792819082fb037c0d04153889e4cd20a7c44f05e505161718014814f06c4053401986c20062004c361001104ce09e835e81f30d8407c40d381a60b5a098c45b2dd9033e230830e819b166c1b7401da7b60072001c0cf0006033207dc9b30191005600a8d6101f6005454a40fb82fa005407d8153002a2f6a097c12f266900162d786b9041211242cb837f20221b7c79b9723028a053c0028eb480d31104098401580d22ba400a813303d208e422785a7252a081c0aa84b901d507a600a82ab00d22bbc01f81e915f50aae034835483d32ad40f482e8847300fc0348ab510a2294a0fec03f156907a60a0943a826701a400a8133007e2ad42278afb0b4e4a54103814102aa0ba407584bd15dd04ce01f81330aba0472099c069045200fc529844514d62ad4098c59702a205e2034c0152b360054034854f007e04c40fe80a12a3604ac09983ef07f24f249b08ddd03d234020fec01500d204c42a7803f03fa0fe4109c09f2bae561c0f3c2ab03cd07f672a8ddd0a9e0b9c68082372262130c26893c1225e21ec82c4131802a01a42a78229007e15742a8811d0142546c09580f302660f341f783f927924d8409881e9178e33bc7dd8d1483d308dc82c828f225504ce05082ab277904c65fd8c7d1bee37942d782090826084c1f784631b71047608e8dd4825f1064193411d90f2306a034c11d002a5aac00a959b025e005408e8131045201a41fc809f03d211cc24584172012111c2cc81fd0472309c704817908c604ca11ccfcf11661e74b9e8c3706660d320feccbb176e329c0a8858b082615f43aa831883d304bc2cc8229007e07a2034c03f045204c400a812f03fa166411c85af06c6166461b80690eaa0fbc0ca8a29183508e665d833d189907f62cc81e9865631f2097c12f02fb566c00a412f845200fc0978df6826705040f4412f869e32fa08ec0152b3600540989153025e0fe40fe8133032a11b4ac28417086a0f143928377023905e62d7863f0ba104ce0fe85af025e027c00a83f922a604741a781790ba25dc4099886102de1f3c7ee81dc82f307f408e834f025e454cac380f3087e1c8c3ac88b1100622ac91e874b03da30241b4892d187a118c1a5872d0e52243c408817d02f20e9416882d304720dca08ec11d03fb04bc114803f18fa08a45db8cbf194e3f3c459879d03fa575a1bbc34f0b5e0da42e8977110be546473c43698e4630f442e8758825f04bc00a836908da04c40ca83ef278619ac20c95d31de90da600a822906d20ddc1a79153070a16bc0f680690ba25dc44308e091b36251473c438588de10fc2d780690ba25dc442f8e092de239e2034c43f0e4630245e38069250a1d621bbc22906d204768a9811c825f0054acd803f0b961dec1bb83850e3e46640978723069d0e168a9832a86ef00542e5877b2a4608a473e8369807e2edc63e8445197e313411b942506ee329a1a1d7791e410c9e086952a83c333044d28cae82630054acd8015045200fc8a98343064e16bc08e843f069e07842d78c271f9e22ac91e88b702620fbc73e846d0cd61dd420b8c3d1ee611ac3af80f30e4a2a04247413182621d744a0411d8b5e00fc6fb811d17f50d0e8a98229007e0c9c2d7832b069e0d8c01f8229064e454c195834f002a0d0c1f785af186e309c61687551e8e0ba460d88ab02820284424887503b90d3e2d79153187639dcaf4973c868716bc8a98343069e0d8e2e8977110c2265c738434f8e9610fc0f68c37026230247a38463069622ac40882cf069b290c5f34343987639dc74297bd1c3d0cae2d78df71be21e647a3432798fa329c6578bb7062a32fa18ccbad0e8e328218ac15105d104be2d791530ba221843e788692e7a04bc7384131984e04c461642e79efa51bca8a84c884ff11acb12852d1ff501a621f823700d109be1c1877e84bb0a7414d908c812716b4049422d879a5d3a0fdc03b1f9d048e34286b50ffa223a00ac123002a2b4a0f1c5990f1d048e09180151529048e091801503f6078c66485af14b22ba20f1c1e315dd07ee22e85af0872217c433923d0f3e175c109961502de03cc1e6833b007e2ad453f878b158a5d3c1ce41e392722ba20ded26d1271048e114801514d5024e22f820e80d30f441b94015802a00de74d841927ce0554bd180e52af228ac0498082802b00dc56981bd006e005409185af021a166c079803f00d2078c3f481fb1c9e36243ac8467294107eeb9e97710f9a363c91e957c83c716bc6e08dcb14960824abe4123806e) (q (ReplayFast.packedGroup 6 0x6cc1a6959b069f0dac613415b83660bb41a6880521821f3c4309771088616640d885cb069e08e40ad8ca6869f051c0bc8ca685db06cc1a682ed100a43043e78861197e16bc47a8e76869b0d340d981b100322ad21a6c1b3062b2bec0ffc36b15d106ce0ff88050365080eb9e8b82836728f40ff81b3003e07fc064800d1eee2bbc1018daf17ce0c546cd420383fe5aac0d9800d0e822bd4006833714fd07fe10181ff2b3628f2101c20303fe00645af834396220caebb88b8284072e740ffc1b30fa606cc0dc81ff001a00e45778a4b037a366a0ffc1b903fe003452941ff801a07fc535800d036600e400688e11516235a0ffc00d03775aac57a41b9801a2bea0d9d6ab002a2d3400a8b3906662e5a0adc5af0a8a17420aaca5f156e16644cd40cb819628c206bc64f078d007e0d981550a7e056c00f80d683671c6c0dd841f08aa080c0ff820682b7171c0ad81550a7e06cc0dc420ba6c2547410543298f9e1d220d3c82f15f901ae03581a6840b4d84a8e8204864f1d343a58e98863303a4adf802a86230434403430f882e4502184c54f108d0aae1558e5085eb22e459840cfa53a06040f68437079e0d2c06742d796620434a8d88b885770f7422d8906847701f40068103019208ec15d880516a50aee0068103019208ec5838b61009e2d742d58a43094a2d8c357845f019a23f437688bb248215ea11dc457007d040ea208361100a040a10dc1091575040e0278529001a040a027c21b009e08ec15d82d72b3615642d585990ba2217c91e80a71b92029c7f18c7c85af086c02785ab0576029c17a42bb8436013c0538df684770f8c027c23b0b4e039416b84430b32086c2ac85ab0ba22184920804f0eb508ee18482d70886166410d85590b5625b42e8886124821d6c347823b05761dd437d86c7176e266c5f342bb8476086c4b682e884770c24294800d04760b5c2cc821b0ab216ac2e888670f3e25b41848c15138a5be4604845b05762f9a184c2d70886086c2cc85590b56174443092410eb61a3c03682d70b32086c2ac85ab0ba2217c91e896d06122edc8e18c3c8613201416b8599043615642d585d110ce1e7c4b689352c3a0bcc60c83112df10bce3d78c1085af0b5c18486111c9e086c16b830902c20bca184c2d704360c244b68bb9127a5aac60b423b8eea08ea184c97905af086c4b682d705db566c61d42d786c2086c29485cb05ae03943bf82ec85e724f465f42ed801a31644c8896a85af086c4b682d685d32edc49e8c1485af30f410d91530ab216ac2e8886713c23052161c00d0022292cb2c8331165d086e006801104362d7a12fd65906622cf210dc00d173a06f45c1421196a22c144b28b4e83830424610416581ce1aa40b29472831b15442a64145837a2e0208ec00d1639040e2e595590f060ffc1a8857f23ed03de5258d9f2ee236ca006c00d166e0052009c44110c25dac433400d802a0034ac08013001a040c0fb818d1b22396c19c8e2908e649c408e8e54810b510464f4013801a0054ac0800d002a004c81b847324e24abc0428a4b1be20cdc6724085801a00540098473255e5d84081859b03d6051422080850b5e0704233821b0e96097c28394cd0ba603dc07a885f10c248f450683a70421097e081800d00260054bb08473255e40dc0e081e30437213419b8d14838336bc0c2d7711b3502160068013002a40dc23992af12ae20fc40288548027040c00a818d002606141b0808501f2155c0e08e4b13ba235c72741c18bc60ce474a4185802616bc081818d0b3605140c28d8d1c96277423385070fde174c07b80f510be218491e8211074e393a0c2c103002606340c281c106723a540f1d7711ce107062d7859b1b5a36bc2838864830b292c07dc3391be1004e00682ed031a0034a2081e31975003600a85cb031a004cbbb800d1cbe06340068015002626cc7148e5b193e0b9c72e4013801a397c0098015001a06346c88e5b2d9222fc3ee80fb193e3cdc0798f0681f7396c35893191c0611342e580fb1eee49cc1a58e572c4633ec1e6825e81bb1bbc8c64013801a06346c88e290672396a006c18d002a172c00697770026005400689b3031a040c2cd8e511d2e330428385af0ba60d0443088671a2e1f3c3cf8a15216248bc10e8e21018605041e788a91bf1004e00a800d031a172cbbb8012816f16b42cd8342802716b400a800d061a0634081859b01ba141c2e9885f10c2219c91e87cf0f3e0614a0e92c100263cec10e88b70206005491e892125823bc49e48e35043602da009d7230b3638044e38012830b16b408180151366325c0668cbe81bb040c00a89b30b5a166c7258cbb0876061406e85d0830b217c3f292c11c3500360c681030b3600540069319030a36c474b8e210a0e1184402854b19810616006818d0206166c2e585ad100a06143bd95230cfe07048c6839910be174426785d28383215465d41858b5a36b4525850709aa366a006c18d001a39446d883391d2d00360c681030b3607040068d8d0586392a006c59b05ae0034525833901ba04c2006c14503620614283800d1ce10b5e65d8c9703c70ce463641c1831a005407d81c12ab2078c19c8e1b061231ba0f1d7b70b9107062d681030b36363472585cd2f6e07020c6cc65002906162d6859b031a174c4318dae8207005466c81e2807b4afc9ce8103030a) (ReplayFast.packedGroup 6 0x24006801902c203ec0c6826197fe0dac615418dab3601b4347817b01f6373419c8df482f7166407d836b042a38e20b0c00d01f62c545cd959b06722dea02fc00900be05840bd818d001a0064130800d009e16bc1318de702aa377a131c59b088243040a381790f9e24047094261809e0034131418d8b36003400c818d04c6098448087cf1fda377c0e38df284c72e345c28b612eea2402130c59b0c1209846eb81c71bc509862cd8441218205e43e6855f116e56cc730418d8b3600344cd826116ba06345ab42618b36266c0068235170505ee0b08009001a006407d817b1bf639ec2af8068835b03ec6f48e67015e01a20b0c05f001205840d6800d009e2c4c2d78c2902aa30ba0d6c16100be00240d68c2922a6071c61c41ad801a2c4a0b0c05f026303ec61e410f886e1e4a02fc5af08ce0584004805f001a00640878131035a03ecb2c85bf10ae206c19889c91a6d06b6004804f001a0064b2c81ad1cca1a343c98de68263003402f810f2cb20cc459d410f809e566c0988e410b5e16fc71b8857021d017eacd85af001a006402f826104c609fc1718df3001a0064b6488bf103223d46ef42e388ce16bc21b83dd2e0a5b74675427f8b5e0ce448488f51cc1098e006833917310986acd81311c9a38dc7e381c78abe15320bfc5cb1c7a38bc75f817e8263566c0068b7880bf003402f8131135224f40ba8597213e1ac46ed4131801a0ce45c085970aa204c202fc52901f6172c75f81c7135249542cb87dd117e017a0e3cb7516de05fe2cb854c82c30024006801901f605840bd8dfb0b5e03ec4e48821103223d473d417b801a03ec5d04161ab3603ec7294009801229aa07cd0c112da1f3c4808da280c716bc03140f781f62e7a07ac0fb01ee2faa004c00901ea292c54f8aa72ee2292207ac00902b611ac07a801501f103d68a980f51261055647a85bf069100260048161038e05545258a9f145e173c553415588d6596407cc0f915de11ac3d8811714a103e600a803f0f623c540aa80f91471058607d8aed15fe071c00c8a4106d62ae207cc1bd147d03d623394592dca5892021c0fb198100265358af5008600fc171800901f200442d7816120221ac445d88bf213e1f7440c816f02fe3cdc49c80f511b61ec4575854d05ce0e9c2a78acb0d9a293a0b0c0f90012004407d88eb15da154457f88d7038e295a06dca4b1682363c1b58d8880872a9455a815b00861ec457a854d126200542e18aee8087056c06d8af5000716644d481bd08861d3423385af03da40443588817217a153445d88bd117e22dc84f95c30a0e14b429592411fe205fc0bd827f0d2a1a4437488150eb203d427687ff0e2a0e9c3d587b30cd220ac33280030942191c18b82610f2e021c1b383650085036e07d80db117e206449c8aea82b72bf407dc0fb02c2098c01f801108a2003401c815b077603220adc263002200345358263007e004400687d302b62bec131803f0022003401c8a531516178a0c0c03f126216ac0088ac5030221cc48b839f07aa20a453f415b84c6056c008800d15a5098e0b082632e260322131c16118fa16bc13180fb05d2013c0b0834d087a0bb40db8de52cb636e2176c00d05d90d360b08df682ab055451842e982c22ad207dc0fb02b62232131c15b02c2372207dc1611496098c174800d003203ea1a1c00d06722d72176c16116bd0ba60b08a4b139a098e0b0815b04c6003400c8dc884c7056c56942358aa201a2077c5990b5610dc1ee855913aa579c077890710c20504205880124820dc43ad82352f2107fe00a8a2d06d62a3a0fecad5146a0dac565401f803e00520e3c7d3002906e6574813910d906d65bb8c151c6a0054b9e893102731f3c09c4161836a07f40b081b903fe071a0fec1b9038e0dac0da815b0b96098c17681fd05d2117422c89130b1a321a174c59905771c3410a41fd8372098c1b081b103fa09c60d8811684c706e40e3836b088606d417683dd04c6290c577893d14d5098e2cc8913209212143478821103227540368aee838f098c65f82bb0372056c727843707ba098c65f827108b6121440f87cb273a57cc73b816f1c3e157c0e3427184e20aeeb898dae84e3056c7278e850ab216ac22d8699041d098e0dc815b1c9e10dc2e585af127a06dc74283831c3d07f60ad85cb070607f20dac15b0b9606d415d82710576290c0dc826306860dac2cc89131346309a15dc1b903fe098a0dac1b904c60d0c0ad834d057630b40da9441195d0aee2d5804f0ab225b44e282e9057630dc6048be7067e04245ed834112562f1a1a6c1b915de25b4529434386d60bb60ad8e3484c706e40ad85cb04c6454c61d896d13463a1422d84591b5e163470f427188fe18120fec8c7101d06e60fe87d304e20d0c0dc4271837200340fe803915de06f457441b983722e72131c15b1c9d07f600a815b05da2ce45218b7706622d320ddc1a50819056e0ad8a430376056c95a8263037707f40dd92ad02b506ee0dd826384c6056a0ddc1bb04e20d341a88aef03fe12c439c435195f616644ea899515290d360dd8a6b0b5e2beca6b8a9485db005451e4271947a056c00a826385aa1134239874f0b8a3c349f486d702325af447b827111aa098cbd986ab2e8d06ce498801482b706cc0d88019069a566c0ad80c917f637dc63e8ddd0b5e01620adc15b05da))))) (q (q (q (ReplayFast.packedGroup 6 0x17e00c801f014e2ada00cc0030132587400c805f086e007c1ee81b113a602bca8b8092815f03ec057409980be10dc00f83dd000602d404c85ad2e0a1abc271805f013216b400f83dd086e5c1435780b50902029c07d81b10006172c3c080db08f6042410c8e9b27ce458409a841902d20cb40d540db803e02642d6805f0f5e208440c88f5103a490400c8ca9194603bc1ab4099816a006400f80fb00060264b7180af99560dac661409980be03ec04c8e750fa60cfc6b2409981f6007c0d880af016a006402f843707ba12042cb836b1d12330c2d58099041e116471140b5803e056c2d6805f08be120408740198006007c07583970b5e017c1ee84372c2a208440c88f5103622dc22e8ceb01e606dc49e80a70032039409280db01ea10dc7028d5b016a07a4a4f8cfc8033017c00f800301d624f400c8aee81eb017c2d7801f07ba10dcb8286af08ba17f467540eb803e16bc02f83dd086e585440d88b708ba33ac079891702de120405380fb0006172c3c180db2e0a562c3578725036225ac8b0975307fd036e02f801f0b5e0f7421b96151042206447a817a80bf03d407c805f003e03ac1b580db1c1214d414a814f194d03d607c80eb003e0dac06d800301ea0e5c227959b003e169c05381b10006172c653814f09d6045408d857104163d5468040f981d6017c00f859901b6000c07a89a9052a00660f7801881eb036c00f80f52b3609c207ac0db2b36017c00f800301d60dac2218ae70de61a3c34b82fb03fd03ae06d959b15f5036e72787eb003d026600f85590a5203ec0d880030b96030408482ad0f0202642b7405f8076017c00f40198d920062064d2ad000501f627f8c86803f007c00192ad2b3601f4064800d00062c745bb8b8b173a0b9c1888b968193003411d804f172e2c745bb82e7173901f600680f6803f28f4001807d003e56a455a401f83de056c2e580fb0efe00142d5801528b21ec42e8885f1f4a007a03ec00515d206f457d401f800622dc4db831f156900662df946d023201f2002c015001a24c2001c0190006032400280db01ea16b400f90c10f9e21844ef40db800a006400180c901b603ac402893104522c145a29771169d03ae0028019000604e407540db800a055200fc161000b000c07c818b003e006406489db01b610dc1ee80050ff2024a002c0190006032407d800482c300645f341558032000c07d85290d9e006400180c9160a00245a24139819203ec00684a516821abc10840eb803206cc517407d8b4e1b4441d84bb0b2603ac28985488033000c09c8019100a0c5406440198272006423485ad0006032403e8155094a1abc47e88bb117e23043e788190f3e430447a82f282ab01f409c81b1003211a42d68003019229540fe81551346183a0aac1b103fa1ec4481407d8272006423485ad0006032403e810f95d2165c0878ad2827304e4001880502c104e607c801908d2000c064813902aa058425286af11fa22ec9208fcf16de259458441618006032407c813902aa289cbb88a3882ab03e409c801908d2000c0648a3f094a1abc47e88bb0f9e080c5894139800603240068015037224c207cc00300fa007c51e40198006032401d801900bf0dac0bd404392a6218201dc0fb1d31006607b800d02b5002609c973c8007000c6368043007616b40018009001a006402f80f902aa31dc02c8ba682ab0dac65340f9ab3603e463b8c730abe10f40a2c70d0de503e6acd859908d20dac15d8c8e80bf010c01d80030012003400c805f177231fc2d690c10f9e218447a8ca880bf010c01d80030012003400c8c7f2b3611a42d689d31932043c6544043801200340018b1c8077010c001c009000600ec02f859908d603e478a8a4b06d6110c6ca89010f9e49047f6875b0e1a2f8207cc00d01f2051458240f9801a566c5a082e7169600340278b47149624048cf8b4480bf00ec0018a4b00be03e400480030076017c4ed846b0b5e2fa4525959b1b1e043c6ce405f8006017c0044145949600345a2823500d22d1c25887c080bf00345a6403b8006292c004800d01f62d44002cdb306d6367a001c009001a006402f8161000600142d780591bba16644d490c1028e1f3caa789010e1500162d7800d00320014027803b16ae2d6435c820906d90016006801900762d745ab88fb000900ee006832a8007058402f8009001a006400181450b3226a42d7803b069e2fcc0aa8bf480771664233959b00da5964347803b26ce1bcc3ad855f13da370201dc5991352110c1b582150eb600ec717414580be05840048003001a00640bf8599028a2fe40e38bf2828b16644d4959b028a10f46e381c71b8105fe1b584430b3226a40a28c268007003400c8003009e05fc0068019160e566c1618b5282ff0034221817f0b320034acd806d0d1e1d6c92089ed12022dc2001c003001a2c1c1a1959b16a5000e0068443000605140bfcb0903f62c2a0a2c599001a566c036868f0eb649044f6890102fd000e00680030289058602f8009001a00640b0818d0b5e01640bdc0fb1cf10586004816100be119c0068019035a03ec13080fb2b365964036868f02f637341988d38835b003407d8b15001a03ecacd825f16f5058602f8009001a00640b0818d001a16bc02c8599133603ec0d68a011cea235c258925a831b003407d8b632ee22e1a0b0c05f08ce) (ReplayFast.packedGroup 6 0x4be42a78042809f2bec0118afd003e0d843e88ae9115622c428887170b3a22dc422805d0b7256bc56f86af0aa6010e531932d0a4d008e00f80230076227c57a403b95a6010caa1803a808700ec0088003089e14a4b3493cf153100fe00197268077007c57d803b14c2297453495a714ca29bc2d88719202100ee552801f15f62b4cad387d315ea2bf45748a950b3a205a01cc0031b4d00c60018e6a803f000c578401980060eba00ac0031d21004e0018e8e8023000c722400d87a22572004c10d0b7e12f45918126800b04349d284b1097a4422001c003255a00240088005007e000c2288013001a00c400a801924f622ec4d2401980860056004803f0022000c00c8031001a1664009800508a259f4031927b1811003600980090022001400a801f001a01f4018c009007e004400195a90b96592c169400d8b3600240088005001a00fc00195a908d659f40188e0108760602018c11308620b4a00fc0090022003453680090022003400f8013000a59f4563401f8006002401f82d5002256a422880fb0b961e047d18fa5131100560098019002a2ee4004803f0006004400280192cfa1aa4a7382d31815005600c8bb90026002401f8011000656a400c85cb000a03ecb3e87812c32302a009c009002200140068003007e114401d801f24f621840188f128013000c00a80130622002400a8013009e3792009c0150026201401c80590b5a01a4224805f0222004c00a8009094a1abc0e18dc080bf01642d68069002600e400a800d00122d7411d8b5316b2033428384b116a901660348013007200540068009000603ec6fa8b6300b25b8c04c89731bd1016600480fb002a00e403480030026172c3c080fb1b9a04240068f3300b237a411096070962150c07088e50f4e496c1fd405981f600345b194351bc1004e01c8009002616b4053805f18fe016463b405f815e029c00480930abe158c02f4093802602bc01c859b012502be01c859b014e004c4d480091bc9029e00a800d00122d7a04cc0390012000c07d87cf24823ad47a38f03018612dc69c4069801237da00ac009002a2abc004855f0aa200140654015801200540648a5e802b005401c859b002616b42e889a912620024001830d018e2a1a00ac0150012032a00ac009002600e42cd85ad0ba2217c45b80051e7a2aac00a80032a02297c001847505aa02da01cc01900122fea009c0fb1bf2002600980088063005401c80fb09dd0026004811700125164002401380120034148400980d2166c04c85ad0ba221843e790c110be11040f5874d00620024009800d000603ec053846506961c1440886af059a548408e40a7962e5b8c35640698026002404c8031016a03ec001801900d214d461696e3176d01a65d496e300d2301204cc0310026000c00f859b013243043e788610ba216a480580ae8133004c018800d000603ec58f81032dc62e3a034c22b0c1500c603480310b5e07b4001830d0b3611040bc85d1029a050c42f886101320ca2018c01300d200240188019014e24dc60440698012004c006801900d2166c2208179028e03da034c0fb162a303446c8c3e8013004c001830d001216b403481eb0b3611042e8885f10c21f3c3a492f1029a050c04c90c10436047204cd23d018901a6009809900d102d6006801900062c0408196e3161501a603480028133006400980090132029e61691530125026600680191622454c4d4409388d62942034c21b008700645db4031801a0262004c01f0882166c009800d00060024018814702f2086c0574031801a03ec5c38b8f00d2581c58f401f803204c2009c019000603ec8a98013003e16b42e8885f10c2219c45b87cf0f3e00c422080a721821d24b9e8f3d01862d940b880150de65d043478fc5251e37f2018c019003e309c00c8042803f006407d8840802700648a980310b5a174443087cf016a4bc4412801922a600c42d685d110c21f3c05a973d0882000c00a801f01b6117c049870500260f6c35797851a05036e00c9153006216b42e888610f9e02d486081b4816b006461380190062010e7688c3a8063006407d80b5006200140218f12806302d4001800915de029c01885af0faa22d406d97a1015d036e07d87a9174102d600c80fb185630fc1b581bd000a2c52053c0050032166c2e888610f9e2094978409980322c42004c0fb12da0022018c00501f64304520400980122e1a00fc0032bfa005200cc019003e029c01885590abe158c6eb805f8962373a018c0b5003e017cacd8019014e000c07787d326ce036c02781c101d6117c795809310c20f5c92080990de6594c4d780308133007c05a80a7003203bc02f959b0fa64d9c00181c101d6024c1eb85ad18fe377c04c8dba81d7017cacd801f014e00649b380b5000603ec69c8c810b5e1174be388730676083c07580f302de08b467440db80be566c00f80a700321f4c9b380ef016a000c06d845f11361c1404987250d5e0f341eb83bf0702349c19f8db681b71f4c05a8019003e029c06d40ef8b2e16646ef40eb816a006400f80a7036203ec6408dfb0f4e16bc48340db81f637d419f8d38816b017cacd8019003e029c6e580fb1b9a37042af82a326ce051202fc0c900bd026623580030b2e157c47a818f041d017e02f85990032007c05380fb1572297c557846b1352157c38287fb15dd)) (q (ReplayFast.packedGroup 6 0x36a210cc0031d1908560018a0a8423000c6c0420f8006301a105c0031b6908260018dfe840f000c5bf4205800638c2101c0031b2d07fe0018e6c83fb000c73741fb8006359a0f6c0031c7507ae0018e7e83d3000c74041e3800632120f0c00318f5077e0018c928397000c5b941c78006391a0e1c0031a6107060018b5a837b000c6ec41b9800637120dbc0031bd906d60018dee8367000c5b341ad80062e420d5c0031619063e0018b94831b000c5c94185800634fa0c1c0031ad906060018c5c82ff000c6a6417b800635720bcc00312d105c60018b2482d3000c6824163800633820b0c00319a9056e0018cce82ab000c625414f800633d20a6c0031a1d05160018bf68287000c61141398006344209ac003178504c60018d0a824b000c28641238006142208ec00317c5046e0018da0822f000c6c54115800630ca088c0031cd1043e0018e8a8213000c65b41038006392207dc0031d2503e60018daa81ef000c6b74065802e008403240eb8a863c4206cc5bd13ae036206dc5650a3d03662ef94410ef901e6a0a80d90ae603642d288a1048650cc10f8079249a081a019c7510ea600ca068c6290449033e429867e8197000c61a40c7807a004205cc5b10e9a07ac2d08267247a22dcb918f371ea656bc395852f106202e409140c58c920b4201ec003007a30d40018deb00063a3c05ac0032f1d00f605a803d018a031cacf80ce818f567c19f8df0818b567c06840b5807a02d461680c5195e54941988da2818b3a140628e86816b124c01e80b5018e032c16b80cf89060cfc0f140cb818e032c65f80cdaee2329a065c0cb04ce5dc443b8e788197032c74c40c798fa37dc6fc80c590ee099a05ac03d187a2fec5db80c506622f9c05a8c370682077c5e340b586620b5c5f3403d81d6031c00180eb016a033461a8d6b1d2200f474583391e2e369a01ec003019e32d44d9803d1b4e0cd468640cf80063a3c22e80cf1b4e1b1ca0280f325861f6491e881b0ead033e0018e8f0e96033c70b800308f23a3c20686c502c61cd439d86f9046218a443e8cb3014e036a066c0b501ee0334a929441067236c2066c0b501ee03346b98e99067256046d740cd816a03ac07b80f901f6040cac080cc82075dc419c8d9a81f733046ba89f7067238846d88a150682345a07ccbdb187a0ce4ac08be681ef03ac05a80f701f251040e58d7481f303e474a83bd1d3103e607c80fb134e56046b840fb922603ec1de8cba81f703ec6d68d9b2ace1c5c18440fbaee2032419a8d0081f3330474b845d0192345c19a82d71b6103de61b83bd187903d6050867e81df039c7ec40eb816a37e40758df11a6a0ce4ac08d7881d7000c1de8dea8193575cac380c301e63ad49d192c2816b03ac05a80c7985a1b7474240b5818e03ac3ae86db0efa03bc05a8d730396032419c8daf142a0d0468a40b580061d7436d877d016a3c640e58d6a816b1d7436d877d0eba0ce40c280f518c202d445588b703c20d0450a8c4c81eb117cbb689e52b5d03be001936b186903ae0638de51a6a0ce427f8d791b7228541a08ce4818f031c69a8a731be1036e40e821c818f031c0c18bda819b5dc46b040c794e6031a065ccbf1b5e2c8473b40c9997e27dc70f40c79d2a078c61b40c598120bac4ae40b7800637bc7498fcf1cdd00ee0068aef119200ec04cc0030191024600180c6807702443e9800d15de1e143bf86f527d6000c467975f061600ea048c003018a02dc0ed80cb0e3e0c2c0489227243e2b6c26792148123031405b87d3001a2bbc3c2877f04de0ff404d809105660264363847d064a109c16d8318816f032c05b800306161c7c8358f852311032e00684b115dd00ee0018ab1159e264c5488a6715e600ec560947103da1d2c45888b50696200c20840c580060314064c71f06164662063c71f06164572062c003001a2bbc38f830b04de5d7c8ae40b780062b6a057c0030e3e0c2c8fa40a78006285a04cc003159e2a441988aa08127000c72c405d80062f2a027c0032216343201dc003156200ec5794023803e1694006954d15dd003600695c5003d003655a80930046113c00f95bb01320a4cad3800d2a520504053804f0e3e16943e9820500ba2ba411b85290e861c5c0d391ba809f110c677804f1a01029e7108e7905ca345a006ccbf1a2a387c0068e98813359a4049405d9ac214442c5855300ba3552049c01f0046024c4d380a7015e026405b92ad0a52078445d9241016902de4d38e99197e387c2de847b085d026601189a7013102be053801f0126008c4d382ab0a52182a053c01f0126550405780a714d502d67e78ca6814f2384011801f15f602d422e85b303da269c1938ae90fa2144438b859d115622c445b8831108a1d84053958a816b269c57e40af8046007c0499541192e07b44d38e5108d616c419389dd1c9e1fa471a85110b3a3f3c45588b1116e20c442287610ebe029e34287270e561b6c186805d268a1ad4177854f1112148c24f866081332b1450f8afc8127007c38e801f1eea008a027c7170b3a013a03ec003153101a60018d0c80c7000c70b405f800635aa02cc0031969008e00f95c500462ad2027d68f0eb1010e0018dea80470364011403b9f9e2b92011c04f194e013c0118cc10b622bec01d801f0b4a244428887170b3a3f3c45588b1116e21143b086af0b72) (q (ReplayFast.packedGroup 6 0xa045f8431b903648f47f18e5685c32bbc51b80bf087a1b6c91f893d079a2b749448281155907e65be845d067e354c0fc87d9103a3f8c26c83411aa237441e6839119f107e622e88930b4210f43e781f907c20f340a0845d1aa60cfc6aa953b19ba0db46ea42b98dde4892158c129003d0a9e3a1802f20f6397a14ec01d003d0a6638186830e5a1af2130c5a1102e0da211bcdf11d2a1c5c7384035856200d210dc5b5122d086621e844702fd02ce059807c838b11f40e28bdc841f24dc1044131889a0b54a09813101ce0ae4180413185aa04c2105c2bf0cfd070e74b95391c3506b67c68e5c831346443708328828f02c42378491028e10641fc8130828f11bc002832708de124420c80b1021a25f49d24131800a11bc086868a804f17ecbdf4005804e00149d29259268904be0199444804f48d4021821b00b200143928027028e004a013c12f01621dac09780052aa211bc953873d038648d41db8e7d026204b4a3780270cfe13a40d68239031104be0028765025e0edcb4d412f800a1d94097420380be1a5c08741c387da11bc24584191359051e00a8f53117649047e78030816b23c414788e6800b001405a801281bb03748bc4135a2a20a1489f412d8bd2545483740b5825a001491a80b5008504b609a8005825a0fb41f7810d000a4d149d28355263904d6acd80ca825b04bc058813502f611d4a729235266a105c20d841d089a0f0c1e2826d06422b34060820304160b84034812d035a051c0e1833d1be1051e1ef912d21ce08dc0a38bda835b08ac19e81ac825b2b3437a8129024e01143f98f430259082e1528a8110b60482101c12704d206f609d81b38b4640120cfc19f05320a9c8d8419fa3da0a748d3417b88ea557a09ac31b282104c60a6815b02e204d40b1972f0261057e0f0909f03690006322800082b319b4378411d95a60f5c56241158372071c102878704110446121971a821705240de40b3803e066440280110166086418886c102f6087a059c01f0646045400f88050022042c45280b3033e044408e81ab03660f3c1a5973b040d04766a9820f0f0e050a08ac01f100a004408588a5033224341d582608223051410581c107ae116449181bc8167007ca20801f0166007c0cc819f02be044411083110359044600f88050476057c00f810b114a2014008826102b20664088961d023a248c1014111822a248c088415f803e2014008815f02f70cc40c1415f803e2014008819f02be0cc4115415f803e05644028011021622940af881d0f9e0cc45ed8f4502f5057e198815e833f0dbc2b3819e86df4d140cfd7b7003d02be3bf80ae8333201495689f5065502ce069810b1dfe3c442108199033e02ccb358a1a86db0fa4800436b83820f6c0b843698d6256cc84f953d080e22ea1b3d13121565e9483c4365834a0f0a041d55301050d8e1b1913b0c3a44ba1b1c6210c3e45a21afc78522c10d461a88cf686bb0f841ec8e0086af14f4bef435580de137ca0c435187c20f5c677434f8e8600fc916434d87d63a8a1a4c45f13f10d160e5833904410b461688341067a05fa195c32b02fe0ce41144343838e0ce410f432d8ef63f22195c333067e045a075c3370666056a06cd4410126201436d877d01d60362194c6ed24250c9e7e48400864b2f7caae8d1a81d703ac2f04319a8821b6c38e43158aaa0c5218bc5b10f36562a0f3c11f03cd0c561ee814b1a410c2e02f823700850c262dc8a4c85f714f428c42f38b4619447ec42efa39e5062174c5f72de90ace1a2842d0836016c34783031ec9044e00f811312de0aca089c243003e5d2402c83cd06a65ab417489d10562044c00a42e9803e090c07f8069048b0cec02f40998efe0262121c18d047706c411d8243079a00441ee8043003e0914008801f036208ec174824300be25bc176c33100710bae01c805f06620042174c10f00220f7402181b10476090c1e6801f048a0b9e19f805e848b004c1a98fe908a209141398711289a3dac06542e5867e043a171c17102ea055216dc45328010b460a7815b067e04c2161c05308e10966313862d0dfd057e0c1817f2726061206fc7430efe00fc894403588a210cca54803501be0b420abcfff27a24eda027c785009d03a60f5849700c502763ef87e10dce1bbc91140958c9e50c4094404f8cfe0a4c8c6401d81a6039c04e8b3718ca55a40458095013e216c0ab85fb0c020d7428b82590cf6057c16182db01d256f400e94072896013a16dd56902ae2cdc0458601097d0b0e2fd80950b020b6a0abcb3702ae55a404a8b3701ce17dc16182db895e13e2168c4172d050b0eab48095013e02742fb82590116039c01b80d30b0612ec063844d0602109c210848b02bf073c5ec41578d460226073808909f50276073812b01a6039c09381070142216c16e84bf0c02027445480952c36114449784f90b065f2ca469526813b034c0af815710b6288a044d4cb060900061d18703013a1cc400088a30fea0222001c00329d90aee00197728567000c52242ad8006156a155c003141d0a8e0018b02852b000c185429380063c9a148c003171109fe0018cb884e3000c5d9426380063862130c0032eb9097e001975e8487000ca85423b8006593211ac00328e108c6001954a845b000c58c422b80062cd2114c0031a3d08960018c6a8443000c5a4421f8006) (ReplayFast.packedGroup 6 0x6ee2d081df070606ea0e3d559003d06ee0e58117037251240f641998196007c0dd810f1066066418381c7031e042417981e8860f043c1958093055506ee17580110072004c06585a108b6114423c8efd07121a3c06183070d4e0b640dd4309841e0c240128101091d0c265098309030e0a9442d812a86130fac1a981dd167e027c20a83c08447088c0cc8058844705cc03141bd828a0a540b3871f21e102d638f814502ce43e202bc057031901c6012801b0c35015e9b58777173e1de4038949100ae2e745888619163901c60c68a3d100a02d405f807100d607cc0de40718b4604a4095807104d216e40f99796816b015c40281a9000a146c2d1936b25f20dec4c7830901ce09a411181f3027606cc20e88a72b0a0ed459497d701690ae637682b88613168c18484d709ed0dee27c8f29262a04aa1bbc0bf1075021e04394c3024507060e084032e350dc60be8f36801b003457743559172237218ed16f06d6458a185c8b9059109be92c826e860333bc3978d1684df22e41e3426b904609aa0bec7d9247a54ec40d831c80530d4c228907105aa05f4a4b847500520c02077c6a901dd0916329929083f705fc0c281fb0302125c5ed415b848645820a7c15b067e053a0e7c06900220cd401c413183b64d1400f806902620fbc0e7826f026207561f792eb07d602620e7c13107d60fbc008803d218a0912098c1db00d2007c0508371053a0fd4a3781310e3e0a5418581eb00620d548d64131803e04c442d938b003e0dec098c01f06e202840e781d52b7a145420b841f09220ddc33f8775026216fc4564377a7920dc41fa8069053a51bc9824373a38e0a148d44371803e007400f836f014213d4027436f845200421b6c4c1260d021e26080868247130409140238cbe008a1b5c4cd00450da6263802286cb1314011435d89a2008a1aac55300450d462698022850f133c01140b9867e02e2000c28700010d0623c836486531bd4317406588aa019201ec4810079088e08f822286330c640cc40d18c9e0342151c0170d65045608a81ca828716742d0814284530a8c114833502b50c9e224874b0b1e2162192c56100450c860658059002a16d403188ff0085062e16a844d08de10ca02bc05713ce4a4c07295290282062c2d28321268a16940f780bf0a7a15ca190c90b15de4d142a787d3173a2ce458e8b830b3a111c34b85112b86162c3578b5f263a01d435d4057aa862e5a02ac0550c6a4e4415894cb0b72168c26b85dc80ab01542798f092996264478494cb0642140426b85dd003d015602b80551e12532c19084d7064a14042ee43218b4613c419043258a060c8e37c809d021d0c864c8801e8637140c37e42bb8a7a12fa04bcad307ba2ad2046c097011a00aa153c2bb054d0bce21d923e85df1bb437391f085c3445c373911c85771bbc46642ad857a19fa153c9ef22dd0a0601e8e4a841f022c99941a7834e2bba019c6a500a600ccbce420780c606341e9804283f306842bb871f02ce0a540a290f8838307041ae8a0316ed07061a88b28823b047451e41ad82a20dac0e541ab84b212ba0a4c2ad0319051e0dc81ed041e040a098c68121a904662d381ef0a7903662dc86d727d2141408c8f2c811302fc04440c98dd64632049c3e90721021617984fd05de4c72011ce5d0126355456f80231cbe0214714833f1cb60524064409395be021471480931b220ce46328e5a812739740118e5f010a38a456f8131193e024caae8c1b028e0b5493d841508a25de406c414791761f6440e95af1ea63cdcb918fc50d5e03cc1d292b308ea380a098c20715bd036640d87571ba90226a0a85a503de14f403c40858046397c56f808501b2327c72e80891b2211bc09880051aaa395470184470d2e1674b7896de8113397456f808501b2327c0118e5f13d60984acd8c1a810b024c0118e5f1cb61de42f08085193e16d4044846d1c060a9c2b3959516fa39542d28e5d0be6306a044c085193e008c72f80931cb61de40a38d9108d24a9c7e48c1b1cba37542d081491cae0a9c9bf8e7d16f9021672d842b0125008e0498e5d15be5ee460d808900460212044c0890356396a044c0930b7607e4714877710e1008e0fb80932a6638a40d58e5b0292395c0118089253a1a3c3eb41ab812616ec3b988710125052604985b70b4655345be81ab1c52566c4388c1b0ef2396c72e8e5502923e340d686971aa906ae04985a32a9a2df41038c9f035a35540d58e5f01260cfc72d95670ee612b20d6ce55012655740448c1b0d1e05240d641ab83560cec67d41ab8872024c2d183311b2255345be81ab0f764b544cf40c998ca35541038c9f08ba395c0e0833b19f60324aeb80e51835070672b843916fa070491f81ab19f5081e04985a3017e4cf40f88f11092614ec2b941c187c2397421e923f1cad06ae2408b7d07ba3cd46ea8277066236420a8c15107c20f7c0dc4151829e0f740b14145821606ac0e08151040d042e15d810b028903fea6592c88047380c06c802301fd07e619f8d5481ff1b6c0fc8add090200f419f83390682346c07f8cca8047380c0fc80bf0902008c140803d07d60b4c170833917bd0b86701839106720d0466942819c06327c36d928924d229e4bc597850dae2b8a011d55d004507e664f80bf08ba07e41708b7d06360ce426c833f2df20c941e68d552aba)))) (q (q (ReplayFast.packedGroup 6 0x50c06b867682970fc409841438cfe060c94040a7813e029a0a0c051025503f60ca934c81df14cc0c1867e81d31d0c066c1a7005d031e45a879f115648f4b2b810325d2077a05cc26304fe077a052c0a502d5024620b83c080af15ac2b28b8b0ad6567c2b280c70d5a033404880ef0ad6159402b8b9f163a2e745bb8b1116720cc405c40cd88ee103c55d85f501fa065c5b6819c818f15ac51e409181ca04ac27292a08077329c0f185f9045900c600f8003ad56033420684212c86024401d96ab0d8a00c437c86750ada000c1e682130485000e36280310df202440ac81b700265aac066840d083e031c2e2891d00da000c0658143124a0e2438880c300e5024604880cd018e171448e82288063024406685c5123a031c11480cd26d21bdc34781b700265aac018840d08f2105420f80c70b8a247400186c501d2032c77e8f8d1ece0f3412181410186027ca938a1d112e0b22074c505006e039416d955305460404404822e819b024401886c50b8a00ec0a580e9037207bc22981e7019a0c8a0f3c6c50b8a5a1c33a85ed05ea07b41a387ec8373290cb55819901d2052cad286c50b8a06e41e68243013e079c37b82c91d6614120f3c0e900625aac0dc8243007606643b190c7079a1b142e286f90cea50a42b6850503ce13ea0dcc0cb0026024406381b700765aac0cc8235028607ec77e82f1071103a606396ab007606dc0dc80cb0332016411880e8837301b400980910062031c36285c52d5600ec0db868f00b606e422980cd83d61e44066868903db4d7428241ebae124f7c2d382008373032c0cc823504623bf20a5d6ab0d8a171401d847d0ece597c28283470cea073a063d6ab002100c6048803b018e184401882d705d500c60638611007606dc14a871f0ae207fc0c6803103be08140f681b902ea052c88f89d921f100c6018805903d60c5402140c78076031c10187752a4602d2101c013033207a2063c03b018e02d614a857103fe02d2063c03b04065d340634203ad5606641fe4091803a00ec2b881b7012206a4148910303ff08e40c64091ad5659640cc403b802600ec04880cb052e007a048c091036e07dc0cc803103fe08ec0088235124507fe048818d037f007c008801d00be290c1764091929600eeb55965b037e063404883fd03d200ecaeb81bf031a07a4072803a83d3032c0218011006220d4031409184be02420dfc2950e3e08ec0d887f122b906dea20801e836b4c7c0c1911280c30a3c03094eb126506be168810e83470ccc01c41a18406004a0cdc36920cd060e31386710306068408741838c52189c31186710306068c27d947d060a030c0cd80cb04063d9a0d1c19b003d068631191108307189c31181832222007a0c1c1a10ce618a431386230c4a4444182947d0306068c0fc83f32085068e04f93a50666087a0d0c6290c46066c00f8e4f060a0cfc0c1419b8c46189c8884193854e344a0c7c0a32e490426084818f20be0d94832418f86a2459c1b4831c82fb1fa438f828919ed051623a88b9035e4d52020d13120060104842411b8e8600bc7f381118602341a084c31d20c1013e1928ae8801f168c00f804f0bd6536c3bf819505ba0fac0078353097612f408486fd0df651b431181010cfa216c509802b069a23142a08415296d042625e800f009e17aca6d877f0212065416e83eb0a0604441e38ef504d2002a088c4bd09760b7439b81bf04b20b0a084d5d9001d013e00785812b2e169c0278ef5022206643bf810882234e1c9f1891a8213013c007848d18ca0dba027c04f0b4e48d407fc1990efd013e1f492eb091a0442007c04f001e1234975811102120b7466240bd891a032c1a180930655003e08485a7009e0d4c2c385850b021e143bd846d0896536c1d9800f0346066c07f80bd04d213ec2f882ca817b066c0d183530fe64cec05e92ef09f61d14a9341098b0a042491a878482131234027810f0cfe0a4c8f7824305560b4c168404f87ce0fa402740fb848606842bb821681f310f4b29875b0e221a3c43f877f12a9033623a810d16621b24afa82752f0e08f2040c01f090207dc0148081011a0c344b7805f0676055405c8168811b066401481c700260204046805f01960cc408d80b90449023600f80f7011a0cc407c408d92de0cec09c4081803e004c0cc81c704fe032c040833f021e0cc419d808d01f225bc09c408d88760cfc133810f019a207424283cd067603ec4b7974502a9020600f80cb002616840cc81c7005210ec0c080f702121f3440d88ab2d523ad47e292490eb6050406183cd0e221a3c04089bf072a55d420a808d021e0cac27d827728ed0236abc95d30452023412584ca8213066407b8ad9030103ee2df82670662215c11240cd8b42064a014c1c70332032c13f8029019a007c00e80e7280e049c01c80f301f616840848b9f134606d2084c0cb13fa0514b5440fb81f606dc0c785b507ba07a2066c0cb021203340f04029819605f4084801f012607fc0738029044907fe08480cb01260cd40aa417d819610ec0cc801f003a039ca03812701e608740be80fb031e27f4b5881fe82fb007c00e827f012605f479b8b9f02720f8449181fc843b03e41b8821e833300440cc801f003a0e0c01e8a43061107a6437821c833306640ddca43003d06661218013031a071c06581990376000c2d089a30085) (q (ReplayFast.packedGroup 6 0x2dc3c28005021e02e60758038816f02dc05c806d018b00c4001801f03060afc051867702860312063c003003e027c07a40b985d602de001848d0031021e1e1806b86b201aa01dc1990026032c001810f0166053c09c803b2f120552036c003035d00ee001810f016605540bc816104c204e2018c01f010e566c0188069019600ec043801308921d2c03680b5053a00e41e68003021e02cc00f83ed07e60164021818d00c6088c1a585ef041a1f3205ac039011b000c087833300bd021e0368003021e0cacab4801e80db4e9400f403b803e00ec311806d05820934043808d016a0bfc17e8247016e0484005898306b23d0205ac00305d202d205bc08d003e01b4160803b00060bfc7af8991019d02d600196d12df61d1434481c50ed2002a046c01f00da0b0401d808d05fe04aa04cd1f306264712046c2eb010f007c03682c10076000c03e82e90102033c4b3899080ff000cb11406d8076007c0368eaf025501b601d86230062000c087806d029e05343478003003e01fc0658f6701860f94155407f8006007c89982d9138501b603e806d007700ec160803100d100ee00f9569003e01fc001803b01021e14001810f23261bb48bc408380061e140ad4081800621ac058407f8c52007ca8a825b0036282203ec003263649d2036c0032ded00ee09580e728bd00c61418003021e00c482d828520b218a498690690dce4182018c2830006043c14d828f225618a4986914b0dce450a015c0b30075009e21e821a801f09941624003801e5aac00a80030016004c00f802700fa00ac018844b24e20fd420f807f179a032a018c02b000601f42df80130062032c42b82952e2900c60018030804f00ac0c68003004e032c018c01f2b36002a013c5b50006004c05981f706420d8410a806325d205cc2f987d90fba427c92088bf24923c0c14c8f528007003c91a8081000602d4007846d003e0014018806d07de083c2458417010604040ae801b030e2a041e08027157a096c0c7856c8107561c09382a50781000e0408003096207e2040c00f003e001401c806d09d601a4197805e80db01b491a800e80db003c0b2801e8067566c00f400f8022003c0188014801f12043ae80130efe003c37e86ff0d5e1a3c0198243087a117c2429705103a15e4841403389021d74005801f00da00cc240875d003e004c00580b30196020401e403389021d74001800a80530c6c094400f81660164014800f09021d74005801f0066044c041808d0079020e005801f00db064404c40338b6a12043ae8013087a1dfc22f801f090a5c1440d86af247a1bec79b868f01e63bf461080ca8053003c2408013087a117c00f8243090a206c91e802b1e6e03cc384400f89021d74005800f0066000e2588002801f12043ae800b003e1dfc474800f06de5964014400f801619d41f4800f01f500ce24082430eba002c00f877f11d200e419a8331006605c411588ed18c900ce240875d0016007c3bf88e90072004c21e845f00da499c019406d866a02cc0aa89fb02c500ce00f80130ce219b404185950b42032c03681ef0065020e240800b01f2004a01dc1e106ea329a005c00b03821dfc00580130166007c01d80e70106032ca0389910256319408780dd22f20d1415f82bd0dce088c7d687db02bd020e00f80e700da5964af3810f051602cc00f82910352446437386ef224a448c3438987057a0f92019c5bf006500ee01d817f0106021c08b82cf0166077c08182090026086405b80cb06b6099a05bc00b0076035400f82970229020e01d817f0016072c10480130432043c34b805b016e020c19540b7821e004c05980cb018e2162041c01f021a002c0e585a701ca2a3479480bf010607240a3403b8026086400580b301be00ec043810f067e08ac0c087bb01ed00ee00580d501be004c10c800b007608ac19882208077007c00580b9002602cc05b803b194e032c3c3829703c102de1eb801f01661eec06381fd016e248c14b80ca81bf061406f83310421037e17280878016007c18880d48017002c043810f003e0074758832a810f002c00f801d035d002e00f801d025a021c3bf800b002500ae05980588017007c04f8311006e12f40f482dd07ee09a4005810102da00acb6786d4810f1dfc00f801d036200fc3a180df0db6485c0968283013e4294043835d0ada4882096c01f09ea0dba06fc01f0efe00740d7810f007e1d0c90b80df0dde060c91440b9816602e206fc03f0e86043c37386ed069e4a1c8c840d581660a440d480de816706dc0e380b2815f012c0a040898b4616e425e890b06ee09a203cc5a30112242c03c40a78a22155428e4091954a0c646d6408b83e600aa007c4e70007000c007801f0706022c06080a68117000c00780af0296007c04f808b070606541e084210122029e42d82dd014d02be00f842706b21b4a048c0d52af1003e001814b032a11b4048801e8007003c1f78003032a19ac2a0830e801f007c00e800307061dfc0ca85290736003c1f583f103b21c7c00f829521fa449c8518157035e04b414d88e92a2646f2007c003017e06540578159001e52dc211853c82b30e0c04c40af87060264001853907061dfc05f800f1f464d22001c003032a07540f24003832a000c0f240a78296007c05380ae8123022c04f8005012219aa001c3ef003e1e14001877e81af) (ReplayFast.packedGroup 6 0x8fa00ec01d240503460679089212e189c85a800a819f033c84480d1212a0a1c84740d181a214dc7618f93016503467618f930191033e1a8917081970194064c00b0166014425785fb0bee126c28c403b8c9a00ec59993ad016d031e3268048818b192402440c1a0aa414c1b29056817b01d415d408ba85a0d1c094408787f204c2035c06b010e022c9a44087806207d42c940798062021a001c0790005015e02b800280e301c400140bb81b2000a05cc0db000502160428002816f444400140b58a36000a059c1b3000501360268002814b18dc00140a3940a000a04cc6190005025605d8002811f3b1c001408da6d6000a044c8710005021eaa6800281074f540014081a7ae000a03fd59f000501f6ab3800280ef4c740014073a82a000a036d2a1000501ae2db800280d3176400140658ace000a031c5650005017e2dc800280bb15ac00140598ee6000a023c5bb0005010e3bc8002807f1ddc001403b8bc2000a01cc5df000500de2ee8002806b176c00140338b4a000a018c5a3000500aeac18002803f0ae44779208803b0d7490c401980de006200ac0030112005200cc003125e4a8408f86128013000c05f85a3021a002430940158006168c48592a109fa02bcab74013a68a000a008c011002642441b2909c80270dac1b49206802347f4845835123f5002e7ec8003803a002c018800300b9002e00c801d0022040c009800b0166077c01d84551d36007a008c003021e004419c80388023004c018801100560074009843d00220054005803100325e2c96081512e8500760198031002206c400e8003021e059c38f8295021643ec37790f6806700cc23c8031003200440d8801f01c600d400284eb29ca53ec01c894900ca551421380370e7a233c96b83cb008e03f201bc031052a00440d88003021e02cc9a885710472447c19b82e302d100d60198031002206c4001878510661c7c14a85710472487a019c031002206c4001820700660ffc1af4033802206c40188033037900c600c801f01ce00d49318421246e00d401880190006043c00f803700161e0413980bc806f006400f80e7006a498c1248037003200440d8801d0006043c0598785055e0a440d491230dde446201bc019003e09cc0cc40358062000c155801d0006043c01a877b01b900d600c807d00325d8400f803f0032000c021806908e61d3c01892a901ce41c401b801d267e049c0838035084e4c14128824f05ee258403982a08087007400182a7021d00fe00f801901ce41c40188451003a000c087848d07ce0d4c236877b2c16171432a8765034a1aac04e40378032034c00f4031803e03040188019003e560416a800b08ea05ecb2580348063006400f9581006d006601880b5003e0434093801f00061dec072803f0016568c00c403f803a000c087801f000a03fc06e403788de000c1964031837602d2008c18d002200dc00f4011831a032c059827100220a74001810f003e017c0188005034500c6001829d034200fc1fa95a9010200c4034403f81660164031846300060a7402f810f0026216445584490e96010c1a58327102200e41668003003e00fc3bd810d0dae54aa01fc00300310046001810f053a0b9c008403b81961684224801d0006043c07f918d01921b94ae14031803a000c018827b04f217dc174801704ae067a018c01d0006043c00f910b2cf202841c5802323a60a348f6401d803a01ac018803b056a01fa00ec03100d600fc01d82b5003a11cc067403f807e01ae018803b056a0074041403f806200ec15a80808077000c018864f009200ec25a882c807700c4327803b003e001413e8003131e012201dc01d000600ec01f81ad06bd00fe01d80310c9e000c33c88cb035d00ee0e7803b000600c432780d128724a5c0d7403b880a0076018801f007600fc002826d003a01b2024c67f030619da01fc039053a023201dc0310cb2000c327803b030619dc00f803f00921dec2399271056a564c03593a5257901ae010801700ee0292024c01f007e00c432c9523012900fe0df800a807700c432c973f056100c603580870062000c059801f0076093416f80490c52114404c829d246a00fc2399275278a19fc98686792d120de4a6096ff011e4ed42c481a9027e10ca01fc03100760b7c04c9235010e0a7403580030cfe192c27484b100061dec01f81ff24410266001806b007618a404c8087261a5e0c155403b80d6021c3e980a3016e000c0cc8781026a00ea05bc0a3010e1f4c14e92350379028e001809901460174051808701321134001801f065a108412040a3810e0264018800308e649d4270820a8133021c035800b003e56040e7406b8062007c051809f057e060c00186770c9201ac3bd80d7018a00e404c80b1048501ae0c18003003e00c405186770c9217fc0a1809f057e021c05980d50aea052405c80b700d60d0205cc0b3052206a488a807d0485021e0188003021e02cc00f80c7010e02e40c182bf014619dc0a185ff0c920ba406b80d5052206a42ba814922361b8488e40d780061dec058800a81ab000c14f96ff0f09033ea7281bc8173000c0878069067a017a043c0310006021c05b81af0006043c00f8005017102de001801f03060afc05180d6810f00c406380030166007c05b877b0f0a11e40678183057e028c88981432dfe021a067c01f0006))) (q (ReplayFast.packedGroup 6 0xc401b8283003215cca658eab0a79006603780208023017c018828309f200440378045003e137c01b40118022001414180191fcd00461418031016e017c3268623295a00da002c07b000a001e0f9800704d20aca002c03100be00dc141807b000a008432d80290062135c113853d11710016141865b00464f241d88ef508ea017c01880b70d1e1ef401b80050d3600e40088043031612243a2812e802300c402f8039050601ec011865b016e3bd49d393e90022014c3be4011850600c402f80230cb600a401b8009016e1a3c3de80050d3602cc2028ef527920c7c00e853d1172137c008851725ee0d8c3a286db11be048c0168839253e0db482f82a922cd001605b86ab0c561a942fd868f0f7a00c427c82830cb6008c0148ef500f64e9c9f493c90762007423a8009005e009400d8eb7044e02cc09b803501e200143be860c806b50ec1198404805f0a0c00480b70d1e1ef401884f90cb600a403d82692d1a089c17d80b2805300eca5794b50c4602da011c28300464eb414180230cb602dc31194ad0025008e141801d26ca00c403d802109f20114005801309be02b2010c4db0096007e00580ac803b015400cc0b71d5e01b2005c01300130174004800d018d0026005805d017e0024032810900be00a47c183511d4d002e02e80bf001201947c7800b021100260e8800880230974898400980ca24bc02e80650012004404683c900de506400e809b276a017405f803500ee13e4059934b0176006200ec06f00ba0024055804500d90066000800d0ef90046000800d011a4e743be400980f2028400c4001802202c4008801300ba01e4006803f00d202fc00094cb003a4ea445c892f00520b1c214811a8003004c03480010012017403c800d003e0744bd383c900da194c531401f818e0422008c01100f202d44b1401187de000403c808f0199002e02f802880030024009805d00f2003400080bf00220fd41fc83ef010e19fc0958129016a55a407082552b6e258c1b381110016409cab780ca8023004c02e800900f202c401f8011013e0d54194801e80230084058803f0026000402e8079001a19fc008804727861d0c01781c30222008c49d404783ba00249c196672d310086004801300ba01e400681d7039a008433f8ef5016201a401f8ad1017e59e49e180290015008600981d70252017403c834706a900260098009287607640a940098042004c02e80bf001200c42378079001a023493880470912012404280b705aa532c18140498d1e016c0598133031601c45df40478062504c5688071010a2efc05940218cd6004c02e807907de105c0a24009802601740828021001100f602b802a802f01f402c86c50c850036006805d00250036009803d00da012403c808b115e003400b91cf2852011a024c01300f200f408481db03a249641378049003203a201ec079125e00f2028c46b0f922bec4928a52809301649b440478d5202da01ec0bf00be00f4014808d1f063a9c1a88f8f1ed2007a01ec109011a06d400f4029806203244a1956f0036005c1ab401d848a007200fc05f140d00767d89377094601dc99480310c0d00462a19377265222e49f184a7017e02ca005c1110e860042000c05d00ca022c00e803d0002007c02e80bf00ca04ac094830b0052002c02880752832011c25f86570ee2108c07382e901a9002e02e8065003e000401e8029061604a4057956f0092002c2fb94312cf2344a014c30b025200a402c8051015e55bc1c640518e86004445c8cb10221012605784ae807b0004032805d007a0744137403d80ca01740958129117201d425f8657054a0f1a000c1db025604a402e80e701c200f41fc83f507de094c02484f3285218ec25780010bee50c402882370512344a028c0430355012601e83f903b604ac07080e707ea094c03280b512c60fbc00f805d0092010c04640498cfe004445c81110386008c1b9403d83b604ac07080e700ba00f4a6580b72b560fdc4b3403d83b604ac07380310252017405f80490d1e016c01e82e9017900f602e8065011601fc0ed81d927ce017403288b9058a046c1f5803d02f901260ed812b01c207649f3812900ca017405b94290016012401e805107e2019c37c945102f9019e032828080a30ff445c82c4809301740ed812b01c212bc2fb863b285207649f381290186074c1e6806507ee0fac85694310fce046c03f8e71186e392c2cf84251975007e24e80b700ba0d941b4849d017e0194347805b006200740958129011622e403a9419097e4f9483e8269213218e432b831302761b9c00880c1024a0ea4033826b106d007602e80650031002e376800a8003000400e93230139007600e86db018d000636d801d00a2007c062820b0286012433f82ad056e478c8c88721013e44c48e5920d0ae614a400040c59f2602740379419019e483a00fc0511f260074062809d00de506400f80cf806a18f2062c0510db600741058143018a012433f82ad056e4644390809f0ae614a437382ef245646dc00091d8802b00542b940518dda007438f80510db6082c0a180c50cfe0ab415b8189013e1bb42b991310a521b848f2921100024732028c6eb22dd007626b80b68017002c00e819b211d0076005836922e1002e7c980cf01a2034c00580b700a20354a14801c81ab02dc018853d0191034e81d90070c4e) (q (ReplayFast.packedGroup 5 0x120402f800b00621df401c4003800e002451e800700c62bbc001800f0b660004288854f02ea12547f14003800e002451e800700c62bbc001816f02ee14c45624003800e018c5778005000e000c004854f000212045298015014e047424e809500d90016003800b255a000424084ab00da03b454a833101210006003800d15a602d4003800514fe004c57e8afb00022bbcaf9806314d602fc08c809914a50006005800701522a540008a3d15ea005c535817511325d4455240178016001c57a92ad06662a92006c00d005a001c05a8afc801b001c569875d002e0074000800d0016001c0008a3d002e006c535875d003a00c457a84b1097a427c35782b30032013c170400da6e612c425e8547017e003200bc0070eba07c4bd380e9017202fc018853b00250036018806a8017001c00f8ac5000e002c0518ad3000e003451e80070042002c0518023002e596c0128029001e009c04b8ae914a609dc7a289fd1549009e00385b5087a58541a4802700a22074392816f07d20d4c1878f4d14a5005e02f802b000e017c005801715de008c01480210022009401e800708be294c5358d531e162ad491e809304ce2a52016c00715a500a6003800b01462b4c003800d0042002c01180330102009451e8a6b15d216741ba8ab507d209dc1a98aa513da594c3888fe9107900960038afc8047001caf9801715fa001c00580a315a6017c00395f308ee4b940b78aef00420094003845f0016003451e8ae914a60c5c3928022804b017c00395f315de0084039804d0a9e004401e8ae92c5a2ad2011c0070b42268c55a809312520e72010c00715f5007e02f801f0086022200fc00715a62bec21e8459001a28f41cd811d003e294c019808115fa1eec0018a6a803f001c574892315a5005e0068016803b001c074401b800e2b140b98a6a80331b4429e4015800e2b4c52994bf15d1003e0038a6a8017001453f80078016017c4c78031000e00ac05c808906f6001413480150252043426b84dd0a0612cc27b82f90032014c00d813b027a0074041800f03250076005805f005600544c7803106f609a426b84f701ce12cc003801900a604a428184dd021a0a9c6be400f8e7e1df400e82c50592003c243837c803b4aa462383ed0789006e00584b30062017c01584d709ee263c003837b04d2006402980150252140c26e810d01120014059838f083a09343be801b2b0a43d200dc24d0016344c13e801b1d76010481080611f99006e37786e7207d00663a885170165005626f800b8026002c00a4017802e01640524011801215ca002c28300be00449d68031000a135c01b4005801602fc008800500be) (ReplayFast.packedGroup 1 0x4c0038ae900be002c0038003017e2bd40008005084603bcabf4005802200c429e40018002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37293 : (runProg 6 (evenMask 217) (s37293,get4 s37293 0) p37293).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2504 := (m.upC 48 0 [32, 16] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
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
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6233 := (m.poolC false [10, 15] [12] 0 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h24 h60 h64 h80 h88 h99 h102 h103 h104 h106 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u35 := (R u99 Z1765 99)
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s37293 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3564,Z6544,(R u1 Z3 1)⟩,⟨Z715,(R Z4669 u106 106),(R (R Z7802 u64 64) u104 104),Z715⟩,⟨(R Z1463 u124 124),Z5128,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u113 Z2512 113),(R (R Z5660 u60 60) u124 124),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z163 u8 8),Z3811,(R Z6817 u64 64),(R Z163 u8 8)⟩,⟨Z988,(R (R Z4797 u8 8) u126 126),Z988,Z988⟩,⟨Z1606,Z5246,Z1606,Z1606⟩,⟨(R Z2680 u124 124),(R Z5855 u126 126),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R u103 Z330 103),Z4074,(R (R Z7296 u16 16) u80 80),(R u103 Z330 103)⟩,⟨(R Z1142 u88 88),Z4904,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u103 (R u99 Z2021 99) 103),(R (R (R Z5400 u60 60) u106 106) u124 124),(R u103 (R u99 Z2021 99) 103),(R u103 (R u99 Z2021 99) 103)⟩,⟨Z2893,(R (R Z6112 u16 16) u80 80),Z2893,Z2893⟩⟩,⟨⟨Z531,(R Z4342 u106 106),(R (R Z7471 u16 16) u80 80),Z531⟩,⟨Z1346,(R Z5038 u106 106),Z1346,Z1346⟩,⟨(R u109 Z2313 109),Z5527,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3314 u126 126),(R (R Z6312 u16 16) u80 80),(R Z3314 u126 126),(R Z3314 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3618,(R Z6616 u104 104),(R u65 Z25 65)⟩,⟨Z776,(R (R Z4727 u60 60) u124 124),(R Z7832 u64 64),Z776⟩,⟨(R u93 Z1490 93),(R Z5172 u106 106),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2532 49),(R (R Z5706 u60 60) u124 124),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z185,Z3855,Z6875,Z185⟩,⟨Z1004,(R Z4821 u8 8),Z1004,Z1004⟩,⟨(R Z1733 u38 38),(R Z5275 u126 126),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2764,Z5960,Z2764,Z2764⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4130,(R Z7382 u64 64),(R (R Z400 u80 80) u88 88)⟩,⟨Z1193,Z4939,Z1193,Z1193⟩,⟨Z2156,Z5427,Z2156,Z2156⟩,⟨(R (R Z2996 u106 106) u124 124),Z6158,(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨Z557,Z4425,Z7498,Z557⟩,⟨Z1368,(R Z5056 u126 126),Z1368,Z1368⟩,⟨(R u45 Z2339 45),Z5572,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3351,(R (R (R Z6345 u16 16) u64 64) u80 80),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3707,Z6664,(R u1 Z45 1)⟩,⟨Z906,(R Z4750 u8 8),Z906,Z906⟩,⟨(R u29 Z1506 29),Z5193,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2586 49),(R Z5741 u126 126),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R Z244 u101 101),Z3886,Z6985,(R Z244 u101 101)⟩,⟨(R Z1036 u88 88),(R Z4844 u8 8),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1818,(R (R Z5311 u60 60) u124 124),Z1818,Z1818⟩,⟨(R u103 Z2819 103),Z6008,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z459,Z4211,(R (R Z7412 u16 16) u80 80),Z459⟩,⟨(R u24 Z1219 24),Z4968,(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨(R u99 Z2223 99),(R (R Z5451 u60 60) u124 124),(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨(R Z3047 u124 124),Z6210,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z580,(R Z4486 u106 106),Z7581,Z580⟩,⟨Z1407,Z5082,Z1407,Z1407⟩,⟨(R u109 Z2420 109),(R Z5601 u106 106),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3417,Z6392,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3759,(R (R (R Z6785 u16 16) u80 80) u104 104),(R u1 Z91 1)⟩,⟨Z943,(R Z4773 u8 8),Z943,Z943⟩,⟨(R u29 Z1564 29),(R (R Z5219 u60 60) u124 124),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R Z2649 u60 60),(R Z5839 u106 106),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u102 Z286 102),(R (R (R Z4037 u8 8) u60 60) u124 124),Z7174,(R u102 Z286 102)⟩,⟨Z1091,(R (R Z4866 u8 8) u126 126),Z1091,Z1091⟩,⟨(R u99 Z1854 99),Z5347,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨(R u24 Z2844 24),Z6052,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨Z502,Z4261,(R (R (R Z7443 u16 16) u64 64) u80 80),Z502⟩,⟨Z1307,(R Z4989 u126 126),Z1307,Z1307⟩,⟨Z2257,(R (R (R Z5491 u60 60) u106 106) u124 124),Z2257,Z2257⟩,⟨(R Z3235 u64 64),Z6272,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z4543 u60 60) u124 124),(R Z7706 u104 104),(R Z614 u80 80)⟩,⟨Z1430,(R Z5108 u106 106),Z1430,Z1430⟩,⟨(R (R Z2486 u80 80) u104 104),(R Z5637 u106 106),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3488,Z6442,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3575,Z6554,(R u1 Z10 1)⟩,⟨(R Z721 u80 80),(R (R Z4683 u60 60) u124 124),(R (R Z7807 u64 64) u104 104),(R Z721 u80 80)⟩,⟨(R u29 Z1472 29),(R (R Z5135 u60 60) u124 124),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u113 Z2519 113),(R (R (R Z5690 u60 60) u106 106) u124 124),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z167 u8 8),Z3820,Z6843,(R Z167 u8 8)⟩,⟨Z992,(R Z4801 u8 8),Z992,Z992⟩,⟨Z1645,(R Z5256 u126 126),Z1645,Z1645⟩,⟨(R u113 Z2714 113),(R Z5862 u126 126),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z334,Z4082,Z7307,Z334⟩,⟨Z1146,(R Z4914 u106 106),Z1146,Z1146⟩,⟨(R (R Z2051 u38 38) u39 39),Z5407,(R (R Z2051 u38 38) u39 39),(R (R Z2051 u38 38) u39 39)⟩,⟨(R u113 Z2933 113),Z6128,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z542,(R (R Z4359 u60 60) u124 124),(R (R Z7476 u16 16) u80 80),Z542⟩,⟨Z1350,Z5042,Z1350,Z1350⟩,⟨(R u109 Z2318 109),(R Z5535 u106 106),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3318,(R (R Z6322 u16 16) u80 80),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3633,(R Z6624 u104 104),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4734 u8 8),(R Z7842 u64 64),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1494 93),(R (R Z5176 u106 106) u126 126),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2552 113),(R (R Z5714 u60 60) u124 124),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z189,Z3868,(R (R Z6933 u16 16) u80 80),Z189⟩,⟨(R u24 Z1008 24),(R Z4825 u8 8),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u102 Z1750 102),(R (R Z5296 u106 106) u126 126),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u102 Z2776 102),(R (R Z5972 u16 16) u80 80),(R u102 Z2776 102),(R u102 Z2776 102)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4167,(R Z7397 u64 64),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨(R Z1198 u88 88),(R (R Z4949 u60 60) u124 124),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2189,Z5432,Z2189,Z2189⟩,⟨Z3012,(R Z6166 u64 64),Z3012,Z3012⟩⟩,⟨⟨Z561,Z4446,Z7525,Z561⟩,⟨Z1380,Z5061,Z1380,Z1380⟩,⟨Z2382,(R Z5579 u126 126),Z2382,Z2382⟩,⟨Z3357,Z6352,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3716,Z6690,(R u65 Z64 65)⟩,⟨Z922,(R Z4754 u8 8),Z922,Z922⟩,⟨(R u29 Z1510 29),Z5198,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2602 113),Z5746,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z268 u8 8),(R Z3982 u8 8),(R (R Z7077 u16 16) u80 80),(R Z268 u8 8)⟩,⟨(R Z1040 u88 88),(R Z4848 u8 8),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1832,Z5316,Z1832,Z1832⟩,⟨(R u103 Z2823 103),Z6018,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z472,Z4231,(R (R Z7418 u16 16) u80 80),Z472⟩,⟨Z1254,Z4974,Z1254,Z1254⟩,⟨(R u99 Z2232 99),(R Z5457 u106 106),(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨Z3051,Z6224,Z3051,Z3051⟩⟩,⟨⟨Z593,(R (R Z4502 u60 60) u124 124),(R Z7606 u104 104),Z593⟩,⟨Z1411,(R Z5086 u126 126),Z1411,Z1411⟩,⟨(R u109 Z2424 109),(R (R Z5605 u60 60) u124 124),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3430,Z6412,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3765,(R (R Z6789 u16 16) u80 80),(R u65 Z115 65)⟩,⟨Z960,(R Z4780 u8 8),Z960,Z960⟩,⟨(R u29 Z1568 29),Z5229,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R Z2653 u60 60),(R Z5843 u106 106),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z290,(R (R Z4043 u8 8) u126 126),(R (R (R Z7194 u16 16) u80 80) u104 104),Z290⟩,⟨(R u24 Z1099 24),(R (R (R (R Z4886 u8 8) u60 60) u106 106) u124 124),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1864,Z5351,Z1864,Z1864⟩,⟨Z2852,(R Z6072 u104 104),Z2852,Z2852⟩⟩,⟨⟨(R Z509 u106 106),Z4293,(R (R Z7450 u16 16) u80 80),(R Z509 u106 106)⟩,⟨Z1321,(R (R Z4999 u60 60) u124 124),Z1321,Z1321⟩,⟨Z2277,(R (R Z5496 u60 60) u124 124),Z2277,Z2277⟩,⟨Z3258,Z6282,Z3258,Z3258⟩⟩,⟨⟨Z618,(R Z4563 u106 106),Z7714,Z618⟩,⟨Z1441,(R Z5113 u126 126),Z1441,Z1441⟩,⟨(R u49 Z2493 49),Z5642,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3495,(R Z6502 u104 104),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3589,Z6562,(R u1 Z15 1)⟩,⟨(R Z747 u16 16),(R Z4703 u126 126),(R Z7812 u104 104),(R Z747 u16 16)⟩,⟨(R u29 Z1477 29),(R Z5141 u106 106),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2524 49),(R Z5696 u126 126),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z175,Z3825,(R Z6861 u104 104),Z175⟩,⟨(R u24 Z996 24),(R Z4808 u8 8),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5262,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨Z2736,(R (R Z5867 u60 60) u124 124),Z2736,Z2736⟩⟩,⟨⟨(R u103 Z341 103),(R (R Z4110 u60 60) u124 124),Z7317,(R u103 Z341 103)⟩,⟨(R u24 Z1154 24),(R (R Z4918 u60 60) u124 124),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u45 Z2084 45),Z5411,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2946,(R Z6140 u104 104),Z2946,Z2946⟩⟩,⟨⟨Z546,Z4382,(R (R Z7481 u16 16) u80 80),Z546⟩,⟨Z1355,Z5047,Z1355,Z1355⟩,⟨(R u109 Z2324 109),(R (R Z5548 u60 60) u124 124),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3326,(R (R Z6328 u16 16) u80 80),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3665,Z6638,(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4738 u8 8),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1498 93),Z5182,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2556 113),(R Z5733 u106 106),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z193,Z3876,(R (R Z6940 u16 16) u80 80),Z193⟩,⟨Z1019,(R Z4833 u8 8),Z1019,Z1019⟩,⟨(R u103 (R u99 Z1796 99) 103),Z5302,(R u103 (R u99 Z1796 99) 103),(R u103 (R u99 Z1796 99) 103)⟩,⟨Z2796,Z5980,Z2796,Z2796⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4179 u60 60) u124 124),(R (R (R Z7403 u16 16) u80 80) u104 104),(R u1 Z414 1)⟩,⟨(R u24 Z1203 24),Z4955,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R Z2210 u35 35),Z5438,(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨(R Z3023 u60 60),Z6180,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z565,(R (R Z4458 u60 60) u124 124),Z7552,Z565⟩,⟨Z1388,Z5067,Z1388,Z1388⟩,⟨(R u45 Z2394 45),(R (R Z5585 u60 60) u124 124),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3375,Z6374,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3724,(R (R Z6749 u16 16) u80 80),(R u65 Z68 65)⟩,⟨Z927,(R Z4764 u8 8),Z927,Z927⟩,⟨(R u93 Z1531 93),Z5207,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2612 113),(R (R Z5751 u60 60) u124 124),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z275,(R Z3994 u8 8),Z7082,Z275⟩,⟨(R u29 Z1050 29),(R Z4855 u8 8),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1836,Z5326,Z1836,Z1836⟩,⟨(R u103 Z2830 103),(R Z6026 u64 64),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z478,(R (R Z4241 u60 60) u124 124),(R (R (R Z7422 u16 16) u64 64) u80 80),Z478⟩,⟨Z1278,Z4978,Z1278,Z1278⟩,⟨Z2243,Z5467,Z2243,Z2243⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6238,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z600,Z4510,(R Z7617 u64 64),Z600⟩,⟨Z1415,Z5090,Z1415,Z1415⟩,⟨(R (R Z2458 u16 16) u64 64),Z5611,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3454,Z6424,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3773,Z6799,(R u65 Z125 65)⟩,⟨Z969,(R Z4784 u8 8),Z969,Z969⟩,⟨(R u93 Z1582 93),Z5235,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2667,(R (R (R Z5847 u60 60) u106 106) u124 124),Z2667,Z2667⟩⟩,⟨⟨Z294,Z4054,(R (R Z7199 u16 16) u80 80),Z294⟩,⟨(R u24 Z1111 24),(R (R (R Z4895 u8 8) u60 60) u124 124),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u102 Z1968 102),(R Z5361 u126 126),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2867,Z6086,Z2867,Z2867⟩⟩,⟨⟨Z513,(R Z4306 u126 126),(R (R (R Z7463 u16 16) u80 80) u104 104),Z513⟩,⟨Z1328,Z5006,Z1328,Z1328⟩,⟨(R (R Z2291 u106 106) u124 124),(R (R Z5503 u60 60) u124 124),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨Z3263,(R (R Z6296 u16 16) u80 80),Z3263,Z3263⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4655 u106 106),Z7723,(R u109 (R u93 Z660 93) 109)⟩,⟨Z1447,Z5117,Z1447,Z1447⟩,⟨(R u49 Z2502 49),(R (R Z5647 u60 60) u124 124),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3501,Z6512,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3613,(R Z6606 u104 104),(R u65 Z20 65)⟩,⟨(R Z771 u80 80),(R Z4714 u126 126),Z7818,(R Z771 u80 80)⟩,⟨(R u93 Z1486 93),Z5147,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2528 49),Z5701,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z180,Z3848,Z6870,Z180⟩,⟨(R u24 Z1000 24),(R Z4814 u8 8),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5266 u126 126),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2752,(R (R (R Z5872 u60 60) u124 124) u126 126),Z2752,Z2752⟩⟩,⟨⟨(R u103 Z345 103),Z4117,(R (R Z7376 u64 64) u104 104),(R u103 Z345 103)⟩,⟨Z1186,Z4932,Z1186,Z1186⟩,⟨(R (R Z2133 u97 97) u106 106),(R Z5417 u126 126),(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,⟨(R Z2970 u60 60),Z6148,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z551,(R (R Z4411 u60 60) u124 124),(R (R (R Z7487 u16 16) u64 64) u80 80),Z551⟩,⟨Z1359,(R Z5052 u126 126),Z1359,Z1359⟩,⟨(R u45 Z2332 45),(R Z5568 u106 106),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3331,(R (R Z6336 u16 16) u80 80),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3690,(R Z6650 u64 64),(R u1 Z41 1)⟩,⟨Z900,(R (R Z4744 u8 8) u106 106),Z900,Z900⟩,⟨(R u29 Z1502 29),(R Z5188 u126 126),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2575,(R Z5737 u106 106),Z2575,Z2575⟩⟩,⟨⟨(R u1 Z207 1),Z3881,(R (R Z6944 u16 16) u80 80),(R u1 Z207 1)⟩,⟨Z1029,(R Z4837 u8 8),Z1029,Z1029⟩,⟨(R u99 Z1800 99),Z5306,(R u99 Z1800 99),(R u99 Z1800 99)⟩,⟨(R Z2812 u39 39),(R Z5998 u104 104),(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨(R u65 Z446 65),Z4194,(R (R Z7407 u16 16) u80 80),(R u65 Z446 65)⟩,⟨(R u24 Z1210 24),(R (R Z4963 u60 60) u124 124),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z2218,Z5442,Z2218,Z2218⟩,⟨Z3042,Z6192,Z3042,Z3042⟩⟩,⟨⟨Z573,Z4469,Z7558,Z573⟩,⟨Z1396,(R Z5071 u126 126),Z1396,Z1396⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z5595 u60 60) u124 124),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3385,Z6380,Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z87,Z3739,(R (R Z6779 u16 16) u80 80),Z87⟩,⟨Z933,(R Z4768 u8 8),Z933,Z933⟩,⟨(R u29 Z1554 29),Z5212,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2616 113),(R (R Z5780 u60 60) u124 124),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u102 Z282 102),(R Z4006 u8 8),Z7091,(R u102 Z282 102)⟩,⟨(R u93 Z1077 93),(R (R Z4861 u8 8) u106 106),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u99 Z1847 99),Z5339,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨Z2835,(R (R Z6042 u16 16) u80 80),Z2835,Z2835⟩⟩,⟨⟨Z491,(R Z4247 u126 126),(R (R Z7439 u16 16) u80 80),Z491⟩,⟨(R u93 Z1292 93),Z4985,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2249,Z5472,Z2249,Z2249⟩,⟨(R Z3181 u64 64),Z6256,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z607,Z4531,Z7623,Z607⟩,⟨Z1421,Z5098,Z1421,Z1421⟩,⟨Z2467,(R Z5633 u106 106),Z2467,Z2467⟩,⟨Z3462,Z6434,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3794,(R Z6810 u104 104),(R u99 (R u65 Z129 65) 99)⟩,⟨Z983,(R Z4789 u8 8),Z983,Z983⟩,⟨(R u93 Z1592 93),Z5241,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R Z2676 u124 124),(R (R (R Z5851 u60 60) u106 106) u124 124),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R Z321 u8 8),Z4066,Z7275,(R Z321 u8 8)⟩,⟨Z1131,(R Z4900 u8 8),Z1131,Z1131⟩,⟨(R (R u102 (R Z1972 u101 101) 102) u104 104),Z5376,(R (R u102 (R Z1972 u101 101) 102) u104 104),(R (R u102 (R Z1972 u101 101) 102) u104 104)⟩,⟨(R (R Z2889 u88 88) u104 104),Z6094,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z524,Z4322,(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),Z524⟩,⟨Z1335,(R Z5010 u126 126),Z1335,Z1335⟩,⟨(R u45 Z2297 45),(R (R Z5518 u60 60) u124 124),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3310,(R (R Z6308 u16 16) u80 80),Z3310,Z3310⟩⟩,⟨⟨(R Z694 u16 16),(R (R (R Z4662 u60 60) u106 106) u124 124),(R Z7742 u104 104),(R Z694 u16 16)⟩,⟨Z1456,Z5123,Z1456,Z1456⟩,⟨(R u113 Z2507 113),(R (R Z5651 u60 60) u124 124),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3546,Z6528,Z3546,Z3546⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3566,Z6546,(R u1 Z4 1)⟩,⟨(R Z718 u80 80),(R Z4670 u106 106),(R Z7803 u104 104),(R Z718 u80 80)⟩,⟨(R Z1464 u124 124),(R Z5131 u106 106),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u113 Z2514 113),(R (R Z5669 u60 60) u124 124),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z164 u8 8),Z3813,Z6829,(R Z164 u8 8)⟩,⟨Z989,(R Z4798 u8 8),Z989,Z989⟩,⟨(R u24 Z1617 24),(R Z5251 u106 106),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u49 Z2682 49),(R (R Z5857 u60 60) u124 124),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z331,Z4075,(R (R Z7300 u16 16) u80 80),Z331⟩,⟨(R Z1143 u88 88),Z4905,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u103 (R u99 Z2022 99) 103),(R (R Z5401 u106 106) u126 126),(R u103 (R u99 Z2022 99) 103),(R u103 (R u99 Z2022 99) 103)⟩,⟨(R u49 Z2895 49),Z6114,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z536,Z4354,(R (R Z7472 u16 16) u80 80),Z536⟩,⟨Z1347,(R (R (R Z5039 u60 60) u106 106) u124 124),Z1347,Z1347⟩,⟨(R u109 Z2314 109),Z5528,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3315 u124 124),(R (R (R Z6318 u16 16) u80 80) u104 104),(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3619,(R Z6618 u104 104),(R u65 Z26 65)⟩,⟨Z830,(R Z4730 u126 126),Z7833,Z830⟩,⟨(R u93 Z1491 93),(R Z5173 u106 106),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2549 113),(R Z5707 u126 126),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z186,Z3857,(R Z6882 u64 64),Z186⟩,⟨Z1005,(R Z4822 u8 8),Z1005,Z1005⟩,⟨(R Z1734 u38 38),(R Z5292 u106 106),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u102 Z2770 102),Z5962,(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4134,(R Z7387 u64 64),(R (R Z401 u80 80) u104 104)⟩,⟨(R Z1195 u88 88),Z4941,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2157,(R (R Z5428 u60 60) u124 124),Z2157,Z2157⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),Z6160,(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z558,Z4426,(R Z7500 u64 64),Z558⟩,⟨Z1369,Z5057,Z1369,Z1369⟩,⟨(R u109 (R u102 Z2357 102) 109),(R (R Z5574 u60 60) u124 124),(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,⟨Z3352,(R (R (R Z6346 u16 16) u64 64) u80 80),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z61,Z3708,Z6668,Z61⟩,⟨Z907,(R Z4751 u8 8),Z907,Z907⟩,⟨(R u29 Z1507 29),Z5194,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2588 49),Z5743,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z247,(R (R Z3963 u60 60) u124 124),Z7054,Z247⟩,⟨(R Z1037 u88 88),(R Z4845 u8 8),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1829,(R Z5312 u126 126),Z1829,Z1829⟩,⟨Z2820,Z6012,Z2820,Z2820⟩⟩,⟨⟨Z465,Z4214,(R (R (R Z7415 u16 16) u80 80) u104 104),Z465⟩,⟨(R u24 (R Z1224 u8 8) 24),Z4969,(R u24 (R Z1224 u8 8) 24),(R u24 (R Z1224 u8 8) 24)⟩,⟨(R u99 Z2224 99),(R Z5452 u126 126),(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨(R Z3048 u124 124),Z6212,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z581,Z4494,Z7582,Z581⟩,⟨Z1408,Z5083,Z1408,Z1408⟩,⟨(R u109 Z2421 109),Z5602,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3422,(R Z6398 u64 64),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3762,(R (R Z6786 u16 16) u80 80),(R u1 Z99 1)⟩,⟨Z957,(R Z4774 u8 8),Z957,Z957⟩,⟨(R u29 Z1565 29),Z5224,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R Z2650 u60 60),(R (R (R Z5840 u60 60) u106 106) u124 124),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z287,(R (R (R Z4038 u8 8) u60 60) u124 124),(R (R Z7188 u16 16) u80 80),Z287⟩,⟨Z1095,(R Z4867 u8 8),Z1095,Z1095⟩,⟨Z1858,Z5348,Z1858,Z1858⟩,⟨Z2846,Z6058,Z2846,Z2846⟩⟩,⟨⟨Z506,Z4262,(R (R (R Z7445 u16 16) u80 80) u104 104),Z506⟩,⟨Z1310,Z4990,Z1310,Z1310⟩,⟨Z2260,(R (R Z5492 u106 106) u126 126),Z2260,Z2260⟩,⟨Z3237,Z6276,Z3237,Z3237⟩⟩,⟨⟨Z615,(R Z4545 u126 126),(R Z7707 u104 104),Z615⟩,⟨(R Z1437 u60 60),Z5110,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R (R Z2487 u80 80) u104 104),Z5639,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3489,(R Z6446 u64 64),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3581,Z6556,(R u1 Z11 1)⟩,⟨Z722,(R (R Z4697 u60 60) u124 124),(R Z7808 u104 104),Z722⟩,⟨(R u29 Z1473 29),(R Z5136 u126 126),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 (R Z2521 u97 97) 113),(R (R Z5691 u106 106) u126 126),(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩⟩,⟨⟨Z172,Z3821,Z6846,Z172⟩,⟨Z993,(R Z4802 u8 8),Z993,Z993⟩,⟨(R (R Z1653 u80 80) u88 88),Z5257,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2720 113),(R (R Z5863 u60 60) u124 124),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u103 Z335 103),(R Z4094 u106 106),Z7309,(R u103 Z335 103)⟩,⟨(R Z1147 u88 88),Z4915,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R (R (R Z2053 u8 8) u38 38) u39 39),Z5408,(R (R (R Z2053 u8 8) u38 38) u39 39),(R (R (R Z2053 u8 8) u38 38) u39 39)⟩,⟨(R u113 Z2934 113),Z6130,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z543,Z4370,(R (R Z7477 u16 16) u80 80),Z543⟩,⟨Z1351,(R (R Z5044 u60 60) u124 124),Z1351,Z1351⟩,⟨(R u109 Z2320 109),Z5537,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3321,(R (R Z6323 u16 16) u80 80),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3635,Z6630,(R (R u65 Z34 65) u97 97)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4735 u8 8),Z7843,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1495 93),(R Z5177 u106 106),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2553 113),(R Z5715 u126 126),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z190,Z3873,(R (R Z6936 u16 16) u80 80),Z190⟩,⟨Z1009,(R Z4826 u8 8),Z1009,Z1009⟩,⟨(R u102 Z1751 102),(R Z5297 u106 106),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u102 Z2779 102),Z5974,(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4174,(R (R Z7398 u16 16) u80 80),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨(R Z1199 u88 88),(R Z4950 u126 126),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2193,Z5433,Z2193,Z2193⟩,⟨Z3016,Z6170,Z3016,Z3016⟩⟩,⟨⟨Z562,Z4451,Z7546,Z562⟩,⟨Z1381,Z5062,Z1381,Z1381⟩,⟨(R u45 Z2383 45),Z5580,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3359,Z6358,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3718,Z6692,(R u65 Z65 65)⟩,⟨Z923,(R Z4755 u8 8),Z923,Z923⟩,⟨(R u93 Z1527 93),Z5203,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2603 113),(R (R Z5747 u60 60) u124 124),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R Z3986 u8 8),(R (R Z7079 u16 16) u80 80),(R (R Z270 u8 8) u38 38)⟩,⟨(R Z1041 u88 88),(R (R Z4852 u8 8) u106 106),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1833,Z5317,Z1833,Z1833⟩,⟨(R u103 Z2827 103),Z6020,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z475,Z4234,(R (R Z7419 u16 16) u80 80),Z475⟩,⟨(R u29 Z1255 29),Z4975,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u99 Z2235 99),Z5458,(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z6233 u16 16) u80 80),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z594,(R (R Z4503 u60 60) u124 124),(R Z7607 u104 104),Z594⟩,⟨Z1412,Z5087,Z1412,Z1412⟩,⟨Z2435,(R Z5606 u126 126),Z2435,Z2435⟩,⟨Z3434,(R Z6418 u104 104),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3767,(R (R Z6790 u16 16) u80 80),(R u65 Z116 65)⟩,⟨Z962,(R (R (R Z4781 u8 8) u60 60) u124 124),Z962,Z962⟩,⟨(R u29 Z1569 29),Z5230,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R Z2654 u60 60),(R (R (R Z5844 u60 60) u106 106) u124 124),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨(R u102 Z291 102),(R Z4045 u8 8),(R (R Z7195 u16 16) u80 80),(R u102 Z291 102)⟩,⟨Z1105,(R (R (R Z4887 u8 8) u106 106) u126 126),Z1105,Z1105⟩,⟨(R Z1870 u104 104),Z5352,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u24 Z2853 24),Z6074,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R Z510 u106 106),Z4294,(R (R Z7451 u16 16) u80 80),(R Z510 u106 106)⟩,⟨Z1322,(R Z5000 u126 126),Z1322,Z1322⟩,⟨Z2286,(R (R Z5500 u60 60) u124 124),Z2286,Z2286⟩,⟨Z3259,Z6284,Z3259,Z3259⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4577 u60 60) u124 124),(R Z7717 u64 64),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1442,Z5114,Z1442,Z1442⟩,⟨(R u49 Z2495 49),(R (R Z5644 u60 60) u124 124),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3496,(R Z6504 u104 104),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3591,(R Z6566 u64 64),(R u1 Z16 1)⟩,⟨(R Z748 u16 16),Z4707,(R Z7813 u104 104),(R Z748 u16 16)⟩,⟨(R u29 Z1483 29),Z5142,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u49 Z2525 49),Z5697,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z176,Z3842,Z6863,Z176⟩,⟨Z997,(R Z4809 u8 8),Z997,Z997⟩,⟨(R (R Z1657 u80 80) u88 88),Z5263,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨Z2743,(R Z5868 u126 126),Z2743,Z2743⟩⟩,⟨⟨(R u103 Z342 103),(R (R Z4111 u60 60) u124 124),Z7318,(R u103 Z342 103)⟩,⟨(R u24 Z1155 24),(R Z4919 u126 126),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u109 Z2121 109),(R (R Z5412 u60 60) u124 124),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2952,Z6142,Z2952,Z2952⟩⟩,⟨⟨Z547,Z4402,(R (R (R Z7482 u16 16) u64 64) u80 80),Z547⟩,⟨Z1356,(R (R Z5048 u60 60) u124 124),Z1356,Z1356⟩,⟨(R u109 (R Z2328 u101 101) 109),(R Z5549 u126 126),(R u109 (R Z2328 u101 101) 109),(R u109 (R Z2328 u101 101) 109)⟩,⟨Z3327,(R (R Z6330 u16 16) u80 80),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3668,Z6640,(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4739 u8 8),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1499 93),Z5183,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2557 113),(R Z5734 u106 106),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z194,Z3878,(R (R Z6941 u16 16) u80 80),Z194⟩,⟨Z1023,(R Z4834 u8 8),Z1023,Z1023⟩,⟨(R u103 (R u99 Z1797 99) 103),Z5303,(R u103 (R u99 Z1797 99) 103),(R u103 (R u99 Z1797 99) 103)⟩,⟨Z2802,Z5986,Z2802,Z2802⟩⟩,⟨⟨(R u1 Z420 1),(R Z4182 u126 126),(R (R Z7404 u16 16) u80 80),(R u1 Z420 1)⟩,⟨(R u24 Z1205 24),Z4956,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R Z2211 u35 35),Z5439,(R Z2211 u35 35),(R Z2211 u35 35)⟩,⟨Z3037,Z6182,Z3037,Z3037⟩⟩,⟨⟨Z567,(R (R Z4459 u60 60) u124 124),Z7554,Z567⟩,⟨Z1389,Z5068,Z1389,Z1389⟩,⟨(R u45 Z2395 45),(R Z5586 u126 126),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3380,Z6375,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3733,Z6769,(R u65 Z69 65)⟩,⟨Z930,(R (R (R Z4765 u8 8) u60 60) u124 124),Z930,Z930⟩,⟨(R u93 Z1532 93),Z5208,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 (R u99 Z2613 99) 113),(R Z5752 u126 126),(R u113 (R u99 Z2613 99) 113),(R u113 (R u99 Z2613 99) 113)⟩⟩,⟨⟨Z276,(R Z3999 u8 8),Z7084,Z276⟩,⟨(R u29 Z1051 29),(R (R (R Z4856 u8 8) u60 60) u124 124),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1837,Z5330,Z1837,Z1837⟩,⟨Z2831,Z6030,Z2831,Z2831⟩⟩,⟨⟨Z483,(R (R Z4242 u60 60) u124 124),(R (R Z7434 u16 16) u80 80),Z483⟩,⟨(R u93 Z1281 93),Z4980,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2244,Z5469,Z2244,Z2244⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6242,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z601,Z4513,Z7618,Z601⟩,⟨Z1416,Z5092,Z1416,Z1416⟩,⟨(R (R Z2459 u16 16) u64 64),Z5613,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3456,Z6426,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3774,Z6803,(R u65 Z126 65)⟩,⟨Z970,(R Z4785 u8 8),Z970,Z970⟩,⟨(R u93 Z1583 93),Z5236,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2670,(R (R Z5848 u106 106) u126 126),Z2670,Z2670⟩⟩,⟨⟨Z300,Z4055,(R (R Z7200 u16 16) u80 80),Z300⟩,⟨Z1114,(R (R Z4896 u8 8) u126 126),Z1114,Z1114⟩,⟨(R u102 Z1969 102),Z5367,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2868,Z6088,Z2868,Z2868⟩⟩,⟨⟨Z518,Z4310,(R (R (R Z7464 u16 16) u80 80) u104 104),Z518⟩,⟨Z1329,Z5007,Z1329,Z1329⟩,⟨(R (R Z2292 u106 106) u124 124),(R (R (R Z5506 u60 60) u124 124) u126 126),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3298,(R (R Z6298 u16 16) u80 80),Z3298,Z3298⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4657 u106 106),(R Z7729 u64 64),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1450,(R Z5120 u106 106),Z1450,Z1450⟩,⟨(R u49 Z2504 49),(R Z5648 u126 126),(R u49 Z2504 49),(R u49 Z2504 49)⟩,⟨Z3505,Z6518,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3614,(R Z6608 u104 104),(R u65 Z21 65)⟩,⟨(R Z772 u80 80),(R (R (R Z4722 u60 60) u124 124) u126 126),(R Z7822 u64 64),(R Z772 u80 80)⟩,⟨(R u93 Z1487 93),(R (R Z5154 u60 60) u124 124),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2529 49),(R (R Z5702 u60 60) u124 124),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z181,Z3850,Z6871,Z181⟩,⟨(R u24 Z1001 24),(R Z4815 u8 8),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5267,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2755 u38 38),Z5954,(R Z2755 u38 38),(R Z2755 u38 38)⟩⟩,⟨⟨(R u103 Z346 103),Z4118,Z7378,(R u103 Z346 103)⟩,⟨Z1187,Z4933,Z1187,Z1187⟩,⟨Z2150,Z5421,Z2150,Z2150⟩,⟨(R (R (R Z2993 u106 106) u124 124) u126 126),Z6152,(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z2993 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z554,(R Z4414 u126 126),Z7490,Z554⟩,⟨Z1360,Z5053,Z1360,Z1360⟩,⟨(R u45 Z2333 45),(R (R (R Z5569 u60 60) u106 106) u124 124),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3333,(R (R Z6340 u16 16) u80 80),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3691,Z6656,(R u1 Z42 1)⟩,⟨Z901,(R Z4747 u8 8),Z901,Z901⟩,⟨(R u29 Z1503 29),(R (R (R Z5190 u60 60) u124 124) u126 126),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2576 49),Z5738,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3882,(R (R (R Z6945 u16 16) u64 64) u80 80),(R u65 Z221 65)⟩,⟨Z1030,(R Z4838 u8 8),Z1030,Z1030⟩,⟨(R u103 (R u99 Z1808 99) 103),(R (R Z5307 u60 60) u124 124),(R u103 (R u99 Z1808 99) 103),(R u103 (R u99 Z1808 99) 103)⟩,⟨Z2815,(R Z6000 u104 104),Z2815,Z2815⟩⟩,⟨⟨(R u65 Z447 65),Z4203,(R (R Z7408 u16 16) u80 80),(R u65 Z447 65)⟩,⟨(R u24 Z1212 24),(R Z4964 u126 126),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2219,Z5443,Z2219,Z2219⟩,⟨Z3043,Z6194,Z3043,Z3043⟩⟩,⟨⟨Z574,Z4470,Z7564,Z574⟩,⟨Z1401,Z5073,Z1401,Z1401⟩,⟨(R u109 Z2411 109),(R Z5596 u126 126),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3386,Z6384,Z3386,Z3386⟩⟩⟩,⟨⟨⟨Z88,Z3741,(R (R Z6780 u16 16) u80 80),Z88⟩,⟨Z934,(R Z4769 u8 8),Z934,Z934⟩,⟨(R u29 Z1555 29),(R Z5215 u106 106),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 (R u99 Z2617 99) 113),(R (R Z5783 u60 60) u124 124),(R u113 (R u99 Z2617 99) 113),(R u113 (R u99 Z2617 99) 113)⟩⟩,⟨⟨(R u102 Z283 102),(R (R Z4021 u8 8) u106 106),Z7093,(R u102 Z283 102)⟩,⟨(R u93 Z1082 93),(R Z4863 u8 8),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u99 Z1848 99),Z5341,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2840,Z6046,Z2840,Z2840⟩⟩,⟨⟨Z496,Z4250,(R (R Z7440 u16 16) u80 80),Z496⟩,⟨(R u93 Z1293 93),Z4986,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2251,(R Z5488 u106 106),Z2251,Z2251⟩,⟨(R Z3182 u64 64),(R Z6262 u104 104),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z611,Z4538,Z7624,Z611⟩,⟨Z1424,(R (R Z5099 u60 60) u124 124),Z1424,Z1424⟩,⟨Z2473,(R Z5634 u106 106),Z2473,Z2473⟩,⟨Z3463,Z6436,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3795,Z6811,(R u99 (R u65 Z130 65) 99)⟩,⟨Z984,(R (R Z4792 u8 8) u106 106),Z984,Z984⟩,⟨(R u93 Z1593 93),Z5242,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2677,(R (R Z5852 u106 106) u126 126),Z2677,Z2677⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z4069,Z7280,(R (R Z323 u8 8) u39 39)⟩,⟨Z1138,(R (R (R (R Z4901 u8 8) u60 60) u124 124) u126 126),Z1138,Z1138⟩,⟨(R (R u102 (R Z1973 u101 101) 102) u104 104),(R (R Z5379 u60 60) u124 124),(R (R u102 (R Z1973 u101 101) 102) u104 104),(R (R u102 (R Z1973 u101 101) 102) u104 104)⟩,⟨(R (R Z2890 u88 88) u104 104),Z6106,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨Z525,Z4326,(R (R Z7468 u16 16) u80 80),Z525⟩,⟨Z1336,Z5011,Z1336,Z1336⟩,⟨(R u45 Z2298 45),Z5521,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R (R Z3311 u124 124) u126 126),(R (R Z6309 u16 16) u80 80),(R (R Z3311 u124 124) u126 126),(R (R Z3311 u124 124) u126 126)⟩⟩,⟨⟨(R Z695 u16 16),(R (R (R Z4663 u60 60) u106 106) u124 124),(R Z7746 u104 104),(R Z695 u16 16)⟩,⟨Z1460,(R (R Z5124 u60 60) u124 124),Z1460,Z1460⟩,⟨(R u113 Z2508 113),(R Z5652 u126 126),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3547,(R Z6538 u104 104),Z3547,Z3547⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3572,Z6548,(R u1 Z7 1)⟩,⟨(R Z719 u80 80),(R Z4671 u106 106),(R Z7804 u104 104),(R Z719 u80 80)⟩,⟨(R Z1465 u124 124),Z5132,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u113 Z2515 113),(R Z5687 u106 106),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z165,Z3816,(R Z6840 u104 104),Z165⟩,⟨(R u24 Z990 24),(R Z4799 u8 8),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5253,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2693 49),(R (R (R Z5860 u60 60) u124 124) u126 126),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z332,Z4078,(R (R Z7305 u16 16) u80 80),Z332⟩,⟨(R Z1144 u88 88),Z4907,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R (R u103 (R Z2027 u101 101) 103) u104 104),Z5403,(R (R u103 (R Z2027 u101 101) 103) u104 104),(R (R u103 (R Z2027 u101 101) 103) u104 104)⟩,⟨(R u113 Z2921 113),Z6118,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z539,(R (R Z4357 u60 60) u124 124),(R (R (R Z7473 u16 16) u64 64) u80 80),Z539⟩,⟨Z1348,(R (R Z5040 u106 106) u126 126),Z1348,Z1348⟩,⟨(R u109 Z2316 109),(R (R Z5529 u60 60) u124 124),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R Z3316 u124 124) u126 126),(R (R (R Z6320 u16 16) u80 80) u104 104),(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3620,(R Z6620 u104 104),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4731 u126 126),(R Z7836 u64 64),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1492 93),(R Z5174 u106 106),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2550 113),(R Z5710 u106 106),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z187,Z3861,(R Z6883 u64 64),Z187⟩,⟨(R u24 Z1006 24),(R (R (R Z4823 u8 8) u60 60) u124 124),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R Z1735 u38 38),(R Z5294 u106 106),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u102 Z2772 102),Z5968,(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4138,(R Z7394 u64 64),(R (R Z402 u88 88) u104 104)⟩,⟨(R Z1196 u88 88),Z4947,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2158,Z5430,Z2158,Z2158⟩,⟨Z2999,Z6162,Z2999,Z2999⟩⟩,⟨⟨Z559,Z4431,Z7516,Z559⟩,⟨Z1370,Z5059,Z1370,Z1370⟩,⟨(R u109 Z2359 109),Z5577,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3353,(R (R (R Z6348 u16 16) u64 64) u80 80),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3710,Z6676,(R u65 Z62 65)⟩,⟨Z920,(R Z4752 u8 8),Z920,Z920⟩,⟨(R u29 Z1508 29),Z5195,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2590 49),(R (R Z5744 u60 60) u124 124),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z255,(R Z3974 u8 8),(R (R Z7068 u16 16) u80 80),Z255⟩,⟨(R Z1038 u88 88),(R (R (R Z4846 u8 8) u60 60) u124 124),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1830,Z5313,Z1830,Z1830⟩,⟨(R u103 Z2821 103),Z6014,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z466,(R Z4226 u106 106),(R (R Z7416 u16 16) u80 80),Z466⟩,⟨(R u24 (R Z1226 u8 8) 24),(R Z4972 u106 106),(R u24 (R Z1226 u8 8) 24),(R u24 (R Z1226 u8 8) 24)⟩,⟨(R u99 Z2229 99),Z5453,(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨(R Z3049 u124 124),Z6218,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z585,Z4498,(R Z7587 u64 64),Z585⟩,⟨Z1409,Z5084,Z1409,Z1409⟩,⟨(R u109 (R u103 Z2422 103) 109),Z5603,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3424,Z6408,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3763,(R (R Z6787 u16 16) u80 80),(R u1 Z100 1)⟩,⟨Z958,(R (R Z4777 u8 8) u106 106),Z958,Z958⟩,⟨(R u29 Z1566 29),Z5225,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2651,(R (R Z5841 u106 106) u126 126),Z2651,Z2651⟩⟩,⟨⟨(R u102 Z288 102),(R (R (R Z4039 u8 8) u60 60) u124 124),(R (R Z7189 u16 16) u80 80),(R u102 Z288 102)⟩,⟨(R u24 Z1096 24),(R (R Z4884 u8 8) u106 106),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1859,(R (R Z5349 u60 60) u124 124),Z1859,Z1859⟩,⟨(R u24 Z2847 24),Z6062,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R Z507 u106 106),Z4263,(R (R Z7446 u16 16) u80 80),(R Z507 u106 106)⟩,⟨Z1316,(R Z4995 u106 106),Z1316,Z1316⟩,⟨Z2273,(R Z5493 u106 106),Z2273,Z2273⟩,⟨Z3242,Z6278,Z3242,Z3242⟩⟩,⟨⟨(R Z616 u80 80),(R Z4547 u126 126),(R Z7708 u104 104),(R Z616 u80 80)⟩,⟨(R Z1438 u60 60),Z5111,(R Z1438 u60 60),(R Z1438 u60 60)⟩,⟨(R u49 Z2490 49),(R (R Z5640 u60 60) u124 124),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3491,Z6494,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3582,Z6558,(R u1 Z12 1)⟩,⟨(R Z745 u16 16),(R (R Z4699 u60 60) u124 124),(R Z7809 u104 104),(R Z745 u16 16)⟩,⟨(R u29 Z1475 29),Z5137,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2522,(R Z5692 u106 106),Z2522,Z2522⟩⟩,⟨⟨Z173,Z3823,(R Z6857 u104 104),Z173⟩,⟨(R u24 Z994 24),(R Z4803 u8 8),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R Z1654 u88 88),Z5258,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R Z2731 u101 101),(R Z5864 u126 126),(R Z2731 u101 101),(R Z2731 u101 101)⟩⟩,⟨⟨(R u103 Z336 103),(R Z4095 u106 106),Z7314,(R u103 Z336 103)⟩,⟨Z1148,Z4916,Z1148,Z1148⟩,⟨(R (R (R Z2054 u8 8) u38 38) u39 39),(R (R Z5409 u60 60) u124 124),(R (R (R Z2054 u8 8) u38 38) u39 39),(R (R (R Z2054 u8 8) u38 38) u39 39)⟩,⟨(R u113 Z2939 113),Z6132,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z544,Z4374,(R (R (R Z7478 u16 16) u64 64) u80 80),Z544⟩,⟨Z1353,(R Z5045 u126 126),Z1353,Z1353⟩,⟨(R u109 Z2321 109),(R (R Z5539 u60 60) u124 124),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3323,(R (R Z6324 u16 16) u80 80),Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z35,Z3639,Z6632,Z35⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4736 u8 8),(R Z7851 u64 64),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1496 93),(R (R Z5180 u60 60) u124 124),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2554 113),Z5716,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z191,Z3874,(R (R (R Z6938 u16 16) u80 80) u104 104),Z191⟩,⟨Z1017,(R Z4828 u8 8),Z1017,Z1017⟩,⟨(R u102 Z1757 102),Z5298,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R Z2782 u126 126),Z5976,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z406,(R (R Z4177 u60 60) u124 124),(R (R Z7400 u16 16) u80 80),Z406⟩,⟨Z1200,Z4951,Z1200,Z1200⟩,⟨Z2199,(R Z5436 u106 106),Z2199,Z2199⟩,⟨Z3017,(R (R Z6174 u16 16) u80 80),Z3017,Z3017⟩⟩,⟨⟨Z563,Z4454,Z7549,Z563⟩,⟨Z1382,Z5063,Z1382,Z1382⟩,⟨(R u45 Z2385 45),(R (R Z5581 u60 60) u124 124),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3372,Z6360,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3719,Z6694,(R u65 Z66 65)⟩,⟨Z924,(R Z4758 u8 8),Z924,Z924⟩,⟨(R u93 Z1528 93),(R (R Z5205 u60 60) u124 124),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 (R u99 Z2604 99) 113),(R Z5748 u126 126),(R u113 (R u99 Z2604 99) 113),(R u113 (R u99 Z2604 99) 113)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),(R Z3990 u8 8),(R (R Z7080 u16 16) u80 80),(R (R Z271 u8 8) u38 38)⟩,⟨Z1042,(R Z4853 u8 8),Z1042,Z1042⟩,⟨Z1834,(R Z5320 u106 106),Z1834,Z1834⟩,⟨Z2828,Z6022,Z2828,Z2828⟩⟩,⟨⟨Z476,Z4235,(R (R Z7420 u16 16) u80 80),Z476⟩,⟨(R u29 Z1260 29),(R (R Z4976 u60 60) u124 124),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2238,Z5459,Z2238,Z2238⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z6234 u16 16) u80 80),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z595,(R Z4506 u126 126),(R Z7608 u104 104),Z595⟩,⟨Z1413,Z5088,Z1413,Z1413⟩,⟨(R Z2456 u64 64),Z5607,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3451,(R Z6420 u104 104),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3769,(R (R Z6791 u16 16) u80 80),(R u65 Z117 65)⟩,⟨Z967,(R (R Z4782 u8 8) u126 126),Z967,Z967⟩,⟨(R u93 Z1580 93),(R (R Z5232 u60 60) u124 124),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2661,(R (R Z5845 u106 106) u126 126),Z2661,Z2661⟩⟩,⟨⟨(R u102 Z292 102),(R Z4046 u8 8),(R (R Z7197 u16 16) u80 80),(R u102 Z292 102)⟩,⟨(R u24 Z1107 24),(R (R Z4888 u8 8) u106 106),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R (R Z1894 u38 38) u39 39),Z5353,(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,⟨(R u24 Z2856 24),Z6078,(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R Z511 u106 106),Z4298,(R (R (R Z7461 u16 16) u80 80) u104 104),(R Z511 u106 106)⟩,⟨Z1323,Z5001,Z1323,Z1323⟩,⟨(R (R Z2289 u106 106) u124 124),(R Z5501 u126 126),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨Z3260,Z6288,Z3260,Z3260⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4578 u60 60) u124 124),Z7718,(R u45 (R u29 Z634 29) 45)⟩,⟨Z1444,Z5115,Z1444,Z1444⟩,⟨(R u49 Z2497 49),(R Z5645 u126 126),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3498,Z6506,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3595,(R Z6602 u104 104),(R u1 Z18 1)⟩,⟨(R Z749 u16 16),(R (R Z4710 u60 60) u124 124),(R (R Z7816 u64 64) u104 104),(R Z749 u16 16)⟩,⟨(R u93 Z1484 93),(R (R Z5145 u60 60) u124 124),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2526 49),Z5698,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z178,Z3845,Z6864,Z178⟩,⟨Z998,(R (R (R Z4810 u8 8) u60 60) u124 124),Z998,Z998⟩,⟨(R (R Z1658 u80 80) u88 88),Z5264,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨Z2745,(R (R (R Z5869 u60 60) u124 124) u126 126),Z2745,Z2745⟩⟩,⟨⟨Z343,(R Z4114 u126 126),Z7346,Z343⟩,⟨(R u24 Z1158 24),Z4920,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u109 Z2122 109),(R (R (R Z5415 u60 60) u124 124) u126 126),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2953,Z6144,Z2953,Z2953⟩⟩,⟨⟨Z548,Z4406,(R (R Z7484 u16 16) u80 80),Z548⟩,⟨Z1357,(R Z5049 u126 126),Z1357,Z1357⟩,⟨Z2329,(R Z5566 u106 106),Z2329,Z2329⟩,⟨Z3328,(R (R Z6332 u16 16) u80 80),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3670,Z6644,(R u1 Z39 1)⟩,⟨Z883,(R Z4740 u8 8),Z883,Z883⟩,⟨Z1500,(R (R Z5184 u60 60) u124 124),Z1500,Z1500⟩,⟨(R u113 Z2558 113),(R (R (R Z5735 u60 60) u106 106) u124 124),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3879,(R (R Z6942 u16 16) u80 80),(R u1 Z195 1)⟩,⟨Z1024,(R (R (R Z4835 u8 8) u60 60) u124 124),Z1024,Z1024⟩,⟨(R u103 (R u99 Z1798 99) 103),(R (R Z5304 u60 60) u124 124),(R u103 (R u99 Z1798 99) 103),(R u103 (R u99 Z1798 99) 103)⟩,⟨(R Z2810 u39 39),Z5990,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u65 Z434 65),Z4186,(R (R Z7405 u16 16) u80 80),(R u65 Z434 65)⟩,⟨(R u24 Z1206 24),Z4961,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2212,(R (R Z5440 u60 60) u124 124),Z2212,Z2212⟩,⟨Z3038,Z6184,Z3038,Z3038⟩⟩,⟨⟨Z568,(R Z4462 u126 126),(R Z7556 u64 64),Z568⟩,⟨Z1394,Z5069,Z1394,Z1394⟩,⟨(R u45 Z2398 45),Z5593,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3382,Z6376,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3735,(R Z6771 u104 104),(R u65 Z70 65)⟩,⟨Z931,(R (R Z4766 u8 8) u126 126),Z931,Z931⟩,⟨(R u93 Z1534 93),Z5209,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2614 113),(R (R (R Z5771 u60 60) u106 106) u124 124),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u102 Z277 102),(R Z4002 u8 8),Z7088,(R u102 Z277 102)⟩,⟨(R u93 Z1070 93),(R (R Z4857 u8 8) u126 126),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1838,Z5335,Z1838,Z1838⟩,⟨(R u103 Z2832 103),Z6034,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z486,(R (R Z4243 u60 60) u124 124),(R (R Z7437 u16 16) u80 80),Z486⟩,⟨(R u93 Z1286 93),Z4981,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2246,(R (R Z5470 u60 60) u124 124),Z2246,Z2246⟩,⟨(R Z3179 u64 64),Z6252,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z605,Z4515,Z7620,Z605⟩,⟨Z1418,(R Z5095 u106 106),Z1418,Z1418⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z5614 u60 60) u124 124),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3458,Z6428,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3787,(R Z6805 u64 64),(R u99 (R u65 Z127 65) 99)⟩,⟨Z979,(R Z4786 u8 8),Z979,Z979⟩,⟨(R u93 Z1590 93),Z5237,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2673,(R Z5849 u106 106),Z2673,Z2673⟩⟩,⟨⟨Z314,Z4058,(R (R (R Z7201 u16 16) u64 64) u80 80),Z314⟩,⟨Z1127,(R (R (R Z4898 u8 8) u60 60) u124 124),Z1127,Z1127⟩,⟨(R u102 Z1970 102),Z5368,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2871,Z6090,Z2871,Z2871⟩⟩,⟨⟨Z519,Z4314,(R (R (R Z7465 u16 16) u80 80) u104 104),Z519⟩,⟨Z1330,Z5008,Z1330,Z1330⟩,⟨(R Z2293 u124 124),(R (R Z5507 u60 60) u124 124),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3299,(R (R Z6300 u16 16) u80 80),Z3299,Z3299⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4658 u106 106),(R Z7731 u64 64),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1451,Z5121,Z1451,Z1451⟩,⟨(R u49 Z2505 49),Z5649,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3506,Z6520,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3615,(R Z6612 u104 104),(R u65 Z22 65)⟩,⟨(R Z773 u80 80),(R (R (R Z4723 u60 60) u124 124) u126 126),(R Z7826 u64 64),(R Z773 u80 80)⟩,⟨(R u93 Z1488 93),(R Z5155 u126 126),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2530 49),Z5704,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z182,Z3852,Z6872,Z182⟩,⟨(R u24 Z1002 24),(R Z4816 u8 8),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1712,(R Z5270 u106 106),Z1712,Z1712⟩,⟨(R Z2757 u38 38),Z5956,(R Z2757 u38 38),(R Z2757 u38 38)⟩⟩,⟨⟨Z347,Z4122,Z7379,Z347⟩,⟨Z1190,(R (R Z4934 u60 60) u124 124),Z1190,Z1190⟩,⟨Z2151,(R Z5424 u106 106),Z2151,Z2151⟩,⟨(R (R Z2994 u124 124) u126 126),Z6154,(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z555,Z4418,Z7494,Z555⟩,⟨Z1363,(R (R (R Z5054 u60 60) u124 124) u126 126),Z1363,Z1363⟩,⟨(R u45 Z2335 45),(R (R Z5570 u106 106) u126 126),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3337,(R (R Z6342 u16 16) u80 80),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3694,Z6658,(R u1 Z43 1)⟩,⟨Z904,(R (R (R Z4748 u8 8) u60 60) u124 124),Z904,Z904⟩,⟨(R u29 Z1504 29),(R (R Z5191 u60 60) u124 124),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2577 49),Z5739,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3883,(R Z6951 u104 104),(R u65 Z226 65)⟩,⟨Z1031,(R Z4839 u8 8),Z1031,Z1031⟩,⟨(R u103 (R u99 Z1809 99) 103),(R Z5308 u126 126),(R u103 (R u99 Z1809 99) 103),(R u103 (R u99 Z1809 99) 103)⟩,⟨(R u103 Z2816 103),Z6004,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u65 Z452 65),Z4206,(R (R Z7409 u16 16) u80 80),(R u65 Z452 65)⟩,⟨(R u24 Z1214 24),Z4965,(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨(R u99 Z2220 99),(R Z5447 u106 106),(R u99 Z2220 99),(R u99 Z2220 99)⟩,⟨Z3044,(R Z6202 u104 104),Z3044,Z3044⟩⟩,⟨⟨Z575,Z4474,(R Z7565 u64 64),Z575⟩,⟨Z1404,Z5075,Z1404,Z1404⟩,⟨(R u109 Z2412 109),Z5597,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3388,Z6386,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3756,(R (R Z6782 u16 16) u80 80),(R u1 Z89 1)⟩,⟨Z936,(R Z4770 u8 8),Z936,Z936⟩,⟨(R u29 Z1556 29),Z5217,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2628,(R (R (R Z5786 u60 60) u124 124) u126 126),Z2628,Z2628⟩⟩,⟨⟨Z284,(R (R Z4023 u8 8) u106 106),(R Z7148 u104 104),Z284⟩,⟨(R u93 Z1083 93),(R Z4864 u8 8),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u99 Z1852 99),Z5342,(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨Z2841,Z6048,Z2841,Z2841⟩⟩,⟨⟨Z497,Z4254,(R (R Z7441 u16 16) u80 80),Z497⟩,⟨(R u93 Z1299 93),Z4987,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2253,(R Z5489 u106 106),Z2253,Z2253⟩,⟨Z3211,Z6268,Z3211,Z3211⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4541 u60 60) u124 124),Z7690,(R Z612 u80 80)⟩,⟨Z1425,(R Z5100 u126 126),Z1425,Z1425⟩,⟨(R (R Z2483 u80 80) u104 104),(R (R (R Z5635 u60 60) u106 106) u124 124),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3465,Z6438,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z141,Z3799,Z6812,Z141⟩,⟨Z985,(R Z4795 u8 8),Z985,Z985⟩,⟨(R u93 Z1594 93),(R (R Z5244 u60 60) u124 124),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R Z2678 u124 124),Z5853,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z328,Z4070,(R Z7291 u64 64),Z328⟩,⟨Z1139,(R (R (R Z4902 u8 8) u60 60) u124 124),Z1139,Z1139⟩,⟨(R (R u102 (R Z1974 u101 101) 102) u104 104),(R Z5397 u106 106),(R (R u102 (R Z1974 u101 101) 102) u104 104),(R (R u102 (R Z1974 u101 101) 102) u104 104)⟩,⟨(R (R Z2891 u88 88) u104 104),Z6108,(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨Z529,Z4330,(R (R Z7469 u16 16) u80 80),Z529⟩,⟨Z1344,(R (R Z5018 u60 60) u124 124),Z1344,Z1344⟩,⟨(R u45 Z2302 45),Z5522,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R (R Z3312 u124 124) u126 126),(R (R Z6310 u16 16) u80 80),(R (R Z3312 u124 124) u126 126),(R (R Z3312 u124 124) u126 126)⟩⟩,⟨⟨Z696,(R (R Z4666 u106 106) u126 126),Z7757,Z696⟩,⟨(R Z1461 u124 124),(R Z5125 u126 126),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u113 Z2510 113),(R Z5656 u106 106),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3555,(R Z6540 u104 104),Z3555,Z3555⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3574,Z6552,(R u1 Z8 1)⟩,⟨(R Z720 u80 80),(R (R Z4682 u60 60) u124 124),(R Z7806 u104 104),(R Z720 u80 80)⟩,⟨(R u29 Z1471 29),Z5133,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u113 Z2517 113),(R Z5689 u106 106),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z166 u8 8),Z3818,Z6842,(R Z166 u8 8)⟩,⟨Z991,(R Z4800 u8 8),Z991,Z991⟩,⟨Z1639,(R (R Z5255 u60 60) u124 124),Z1639,Z1639⟩,⟨(R u113 Z2708 113),(R (R Z5861 u60 60) u124 124),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u103 Z333 103),Z4079,(R (R (R Z7306 u16 16) u64 64) u80 80),(R u103 Z333 103)⟩,⟨(R Z1145 u88 88),Z4908,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2047,(R (R Z5405 u60 60) u124 124),Z2047,Z2047⟩,⟨(R u113 Z2927 113),Z6120,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z541,(R (R Z4358 u60 60) u124 124),(R (R Z7475 u16 16) u80 80),Z541⟩,⟨Z1349,(R Z5041 u106 106),Z1349,Z1349⟩,⟨(R u109 Z2317 109),Z5531,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3317,(R (R Z6321 u16 16) u80 80),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3632,(R Z6622 u104 104),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4733 u8 8),(R Z7841 u64 64),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1493 93),(R (R (R Z5175 u60 60) u106 106) u124 124),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2551 113),Z5713,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z188,Z3866,(R (R Z6932 u16 16) u80 80),Z188⟩,⟨(R u24 Z1007 24),(R (R Z4824 u8 8) u126 126),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1736,(R (R (R Z5295 u60 60) u106 106) u124 124),Z1736,Z1736⟩,⟨Z2773,(R (R Z5970 u16 16) u80 80),Z2773,Z2773⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R Z4162 u106 106),(R Z7396 u64 64),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R Z1197 u88 88),Z4948,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2159,Z5431,Z2159,Z2159⟩,⟨Z3011,Z6164,Z3011,Z3011⟩⟩,⟨⟨Z560,(R Z4442 u106 106),Z7517,Z560⟩,⟨Z1376,Z5060,Z1376,Z1376⟩,⟨(R u109 (R u102 Z2364 102) 109),(R (R Z5578 u60 60) u124 124),(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩,⟨Z3355,Z6350,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3715,Z6680,(R u65 Z63 65)⟩,⟨Z921,(R Z4753 u8 8),Z921,Z921⟩,⟨(R u29 Z1509 29),Z5197,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R Z2600 u35 35),(R Z5745 u126 126),(R Z2600 u35 35),(R Z2600 u35 35)⟩⟩,⟨⟨Z264,(R Z3975 u8 8),(R (R Z7075 u16 16) u80 80),Z264⟩,⟨Z1039,(R (R Z4847 u8 8) u126 126),Z1039,Z1039⟩,⟨Z1831,Z5314,Z1831,Z1831⟩,⟨Z2822,Z6016,Z2822,Z2822⟩⟩,⟨⟨Z471,(R Z4227 u106 106),(R (R Z7417 u16 16) u80 80),Z471⟩,⟨(R u24 (R Z1227 u8 8) 24),Z4973,(R u24 (R Z1227 u8 8) 24),(R u24 (R Z1227 u8 8) 24)⟩,⟨(R u99 Z2230 99),Z5454,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨(R Z3050 u124 124),Z6220,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4501 u60 60) u124 124),Z7591,(R Z588 u16 16)⟩,⟨Z1410,(R (R Z5085 u60 60) u124 124),Z1410,Z1410⟩,⟨(R u109 (R u103 Z2423 103) 109),Z5604,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3427,Z6410,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3764,(R (R Z6788 u16 16) u80 80),(R u1 Z102 1)⟩,⟨Z959,(R Z4779 u8 8),Z959,Z959⟩,⟨(R u29 Z1567 29),(R Z5228 u106 106),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R Z2652 u60 60),(R Z5842 u106 106),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u102 Z289 102),(R (R Z4042 u8 8) u126 126),(R (R Z7191 u16 16) u80 80),(R u102 Z289 102)⟩,⟨(R u24 Z1098 24),(R (R Z4885 u8 8) u106 106),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1860,(R Z5350 u126 126),Z1860,Z1860⟩,⟨(R u24 Z2850 24),(R Z6070 u104 104),(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨(R Z508 u106 106),Z4274,(R (R Z7447 u16 16) u80 80),(R Z508 u106 106)⟩,⟨Z1317,Z4997,Z1317,Z1317⟩,⟨Z2275,Z5494,Z2275,Z2275⟩,⟨Z3244,Z6280,Z3244,Z3244⟩⟩,⟨⟨(R Z617 u80 80),Z4550,Z7712,(R Z617 u80 80)⟩,⟨Z1440,(R (R Z5112 u60 60) u124 124),Z1440,Z1440⟩,⟨(R u49 Z2491 49),(R Z5641 u126 126),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3493,Z6496,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3585,Z6560,(R u1 Z14 1)⟩,⟨(R Z746 u16 16),(R Z4702 u126 126),(R (R Z7811 u64 64) u104 104),(R Z746 u16 16)⟩,⟨(R u29 Z1476 29),Z5138,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u49 Z2523 49),Z5693,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z174,Z3824,(R Z6858 u104 104),Z174⟩,⟨(R u24 Z995 24),(R (R Z4806 u8 8) u106 106),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R Z1655 u80 80),(R Z5261 u106 106),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2734,(R (R (R Z5866 u60 60) u124 124) u126 126),Z2734,Z2734⟩⟩,⟨⟨Z340,Z4106,Z7316,Z340⟩,⟨(R u24 Z1149 24),Z4917,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R (R Z2055 u8 8) u39 39),(R Z5410 u126 126),(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨Z2942,(R Z6138 u104 104),Z2942,Z2942⟩⟩,⟨⟨Z545,Z4378,(R (R Z7480 u16 16) u80 80),Z545⟩,⟨Z1354,Z5046,Z1354,Z1354⟩,⟨(R u109 Z2323 109),(R Z5540 u126 126),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3325,(R (R Z6326 u16 16) u80 80),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3641,Z6636,(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4737 u8 8),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1497 93),(R Z5181 u126 126),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2555 113),(R Z5732 u106 106),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z192,Z3875,(R (R Z6939 u16 16) u80 80),Z192⟩,⟨Z1018,(R (R Z4831 u8 8) u106 106),Z1018,Z1018⟩,⟨(R (R Z1762 u97 97) u106 106),(R (R Z5300 u60 60) u124 124),(R (R Z1762 u97 97) u106 106),(R (R Z1762 u97 97) u106 106)⟩,⟨Z2787,Z5978,Z2787,Z2787⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4178 u60 60) u124 124),(R (R Z7401 u16 16) u80 80),(R u1 Z408 1)⟩,⟨(R u24 Z1202 24),Z4953,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2205,Z5437,Z2205,Z2205⟩,⟨Z3018,Z6178,Z3018,Z3018⟩⟩,⟨⟨Z564,(R (R Z4457 u60 60) u124 124),(R Z7551 u64 64),Z564⟩,⟨Z1383,(R Z5066 u106 106),Z1383,Z1383⟩,⟨(R u45 Z2386 45),(R (R (R Z5584 u60 60) u124 124) u126 126),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3373,Z6362,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3722,Z6696,(R u65 Z67 65)⟩,⟨Z926,(R (R Z4761 u8 8) u106 106),Z926,Z926⟩,⟨(R u93 Z1529 93),(R Z5206 u126 126),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2605 113),(R (R (R Z5750 u60 60) u124 124) u126 126),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R (R Z273 u8 8) u38 38),(R Z3991 u8 8),(R (R (R Z7081 u16 16) u64 64) u80 80),(R (R Z273 u8 8) u38 38)⟩,⟨(R u29 Z1044 29),(R Z4854 u8 8),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1835,Z5322,Z1835,Z1835⟩,⟨(R u103 Z2829 103),Z6024,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z477,Z4238,(R (R Z7421 u16 16) u80 80),Z477⟩,⟨(R u29 Z1261 29),(R Z4977 u126 126),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2242,(R (R Z5461 u60 60) u124 124),Z2242,Z2242⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z6236 u16 16) u80 80),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z599,(R Z4507 u126 126),Z7612,Z599⟩,⟨Z1414,Z5089,Z1414,Z1414⟩,⟨(R Z2457 u16 16),(R Z5610 u106 106),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3452,Z6422,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3771,(R (R (R Z6792 u16 16) u64 64) u80 80),(R u99 (R u65 Z118 65) 99)⟩,⟨Z968,(R Z4783 u8 8),Z968,Z968⟩,⟨(R u93 Z1581 93),Z5234,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2666,(R Z5846 u106 106),Z2666,Z2666⟩⟩,⟨⟨(R u102 Z293 102),Z4050,(R (R Z7198 u16 16) u80 80),(R u102 Z293 102)⟩,⟨(R u24 Z1108 24),(R (R (R Z4891 u8 8) u60 60) u124 124),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u102 Z1967 102),(R (R Z5360 u60 60) u124 124),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u24 Z2859 24),Z6080,(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨Z512,(R (R Z4302 u60 60) u124 124),(R (R (R Z7462 u16 16) u80 80) u104 104),Z512⟩,⟨Z1327,(R Z5005 u106 106),Z1327,Z1327⟩,⟨(R Z2290 u106 106),Z5502,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3261,(R (R Z6294 u16 16) u80 80),Z3261,Z3261⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4579 u60 60) u124 124),(R Z7722 u64 64),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1445,Z5116,Z1445,Z1445⟩,⟨(R u49 Z2500 49),Z5646,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3500,Z6508,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3596,(R Z6604 u104 104),(R u65 Z19 65)⟩,⟨Z750,(R (R Z4711 u60 60) u124 124),(R (R Z7817 u64 64) u104 104),Z750⟩,⟨(R u93 Z1485 93),(R Z5146 u126 126),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2527 49),(R (R Z5699 u60 60) u124 124),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z179,Z3847,Z6869,Z179⟩,⟨Z999,(R Z4812 u8 8),Z999,Z999⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5265 u60 60) u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2749,(R (R Z5870 u60 60) u124 124),Z2749,Z2749⟩⟩,⟨⟨(R u103 Z344 103),(R Z4115 u126 126),(R Z7370 u104 104),(R u103 Z344 103)⟩,⟨Z1160,Z4925,Z1160,Z1160⟩,⟨(R u109 Z2128 109),(R (R Z5416 u60 60) u124 124),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2965,Z6146,Z2965,Z2965⟩⟩,⟨⟨Z550,(R (R Z4410 u60 60) u124 124),(R (R Z7486 u16 16) u80 80),Z550⟩,⟨Z1358,(R (R Z5051 u60 60) u124 124),Z1358,Z1358⟩,⟨(R u45 Z2330 45),(R Z5567 u106 106),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3329,(R (R Z6334 u16 16) u80 80),Z3329,Z3329⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3689,Z6648,(R u1 Z40 1)⟩,⟨Z894,(R Z4741 u8 8),Z894,Z894⟩,⟨(R u29 Z1501 29),(R (R Z5187 u60 60) u124 124),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2574,(R (R Z5736 u106 106) u126 126),Z2574,Z2574⟩⟩,⟨⟨(R u1 Z206 1),Z3880,(R (R Z6943 u16 16) u80 80),(R u1 Z206 1)⟩,⟨Z1025,(R (R Z4836 u8 8) u126 126),Z1025,Z1025⟩,⟨(R u99 Z1799 99),(R Z5305 u126 126),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R Z2811 u39 39),Z5992,(R Z2811 u39 39),(R Z2811 u39 39)⟩⟩,⟨⟨(R u65 Z441 65),Z4190,(R (R Z7406 u16 16) u80 80),(R u65 Z441 65)⟩,⟨(R u24 Z1208 24),Z4962,(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨(R u99 Z2217 99),(R Z5441 u126 126),(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨Z3041,Z6190,Z3041,Z3041⟩⟩,⟨⟨Z569,Z4466,Z7557,Z569⟩,⟨Z1395,(R (R Z5070 u60 60) u124 124),Z1395,Z1395⟩,⟨(R u109 Z2409 109),Z5594,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3384,Z6378,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3737,Z6773,(R u65 Z71 65)⟩,⟨Z932,(R Z4767 u8 8),Z932,Z932⟩,⟨Z1553,Z5211,Z1553,Z1553⟩,⟨(R u113 (R u99 Z2615 99) 113),(R (R Z5776 u60 60) u124 124),(R u113 (R u99 Z2615 99) 113),(R u113 (R u99 Z2615 99) 113)⟩⟩,⟨⟨Z281,(R Z4003 u8 8),Z7089,Z281⟩,⟨(R u93 Z1076 93),(R Z4858 u8 8),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u99 Z1846 99),(R (R Z5337 u60 60) u124 124),(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R u103 Z2833 103),Z6038,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z488,(R Z4246 u126 126),(R (R Z7438 u16 16) u80 80),Z488⟩,⟨(R u93 Z1287 93),(R Z4984 u106 106),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2247,(R Z5471 u126 126),Z2247,Z2247⟩,⟨(R Z3180 u64 64),Z6254,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z606,(R Z4527 u106 106),(R Z7622 u64 64),Z606⟩,⟨Z1419,Z5096,Z1419,Z1419⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z5632 u106 106),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3460,Z6432,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3793,Z6808,(R u65 Z128 65)⟩,⟨Z980,(R Z4788 u8 8),Z980,Z980⟩,⟨(R u93 Z1591 93),(R Z5240 u106 106),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2675 u124 124),(R (R (R (R Z5850 u60 60) u106 106) u124 124) u126 126),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z317,Z4062,(R Z7269 u104 104),Z317⟩,⟨Z1128,(R (R Z4899 u8 8) u126 126),Z1128,Z1128⟩,⟨(R (R u102 (R Z1971 u101 101) 102) u104 104),(R (R Z5370 u60 60) u124 124),(R (R u102 (R Z1971 u101 101) 102) u104 104),(R (R u102 (R Z1971 u101 101) 102) u104 104)⟩,⟨Z2877,Z6092,Z2877,Z2877⟩⟩,⟨⟨Z522,Z4318,(R (R (R Z7466 u16 16) u80 80) u104 104),Z522⟩,⟨Z1333,(R (R Z5009 u60 60) u124 124),Z1333,Z1333⟩,⟨(R (R Z2294 u106 106) u124 124),(R Z5508 u126 126),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨Z3300,(R (R Z6306 u16 16) u80 80),Z3300,Z3300⟩⟩,⟨⟨Z671,(R Z4659 u106 106),(R Z7732 u64 64),Z671⟩,⟨Z1453,Z5122,Z1453,Z1453⟩,⟨(R u113 Z2506 113),(R (R (R Z5650 u60 60) u124 124) u126 126),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3545,Z6524,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3616,(R Z6614 u104 104),(R u65 Z24 65)⟩,⟨(R Z774 u80 80),(R (R Z4726 u60 60) u124 124),(R Z7831 u64 64),(R Z774 u80 80)⟩,⟨(R u93 Z1489 93),Z5156,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2531 49),(R (R (R Z5705 u60 60) u124 124) u126 126),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z184,Z3854,(R Z6873 u64 64),Z184⟩,⟨Z1003,(R (R Z4819 u8 8) u106 106),Z1003,Z1003⟩,⟨Z1726,(R (R Z5274 u60 60) u124 124),Z1726,Z1726⟩,⟨(R u102 Z2763 102),Z5958,(R u102 Z2763 102),(R u102 Z2763 102)⟩⟩,⟨⟨Z380,Z4126,Z7380,Z380⟩,⟨Z1192,Z4936,Z1192,Z1192⟩,⟨Z2152,Z5426,Z2152,Z2152⟩,⟨(R (R (R Z2995 u106 106) u124 124) u126 126),Z6156,(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R (R Z2995 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z556,Z4422,Z7495,Z556⟩,⟨Z1364,(R (R Z5055 u60 60) u124 124),Z1364,Z1364⟩,⟨(R u45 Z2336 45),(R Z5571 u106 106),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3339,(R (R Z6344 u16 16) u80 80),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3696,Z6660,(R u1 Z44 1)⟩,⟨Z905,(R (R Z4749 u8 8) u126 126),Z905,Z905⟩,⟨(R u29 Z1505 29),(R Z5192 u126 126),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2579 49),(R (R Z5740 u60 60) u124 124),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3885,Z6956,(R u65 Z232 65)⟩,⟨Z1035,(R (R Z4842 u8 8) u106 106),Z1035,Z1035⟩,⟨(R u99 (R Z1815 u97 97) 99),(R (R (R Z5310 u60 60) u124 124) u126 126),(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨Z2817,Z6006,Z2817,Z2817⟩⟩,⟨⟨Z455,Z4210,(R (R (R Z7410 u16 16) u64 64) u80 80),Z455⟩,⟨(R u24 Z1216 24),Z4967,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2222,Z5449,Z2222,Z2222⟩,⟨(R Z3046 u124 124),Z6206,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z579,Z4475,Z7578,Z579⟩,⟨Z1406,Z5077,Z1406,Z1406⟩,⟨(R u109 (R u103 Z2419 103) 109),Z5598,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3390,Z6388,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3758,(R (R Z6783 u16 16) u80 80),(R u1 Z90 1)⟩,⟨Z941,(R Z4771 u8 8),Z941,Z941⟩,⟨(R u29 Z1557 29),Z5218,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2647,(R (R Z5787 u60 60) u124 124),Z2647,Z2647⟩⟩,⟨⟨Z285,(R Z4034 u8 8),(R (R Z7173 u16 16) u80 80),Z285⟩,⟨(R u93 Z1088 93),(R (R (R Z4865 u8 8) u60 60) u124 124),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u99 Z1853 99),Z5346,(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨Z2843,Z6050,Z2843,Z2843⟩⟩,⟨⟨Z499,Z4258,(R (R Z7442 u16 16) u80 80),Z499⟩,⟨Z1304,(R (R Z4988 u60 60) u124 124),Z1304,Z1304⟩,⟨Z2255,(R Z5490 u106 106),Z2255,Z2255⟩,⟨(R Z3234 u64 64),Z6270,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4542 u60 60) u124 124),(R Z7705 u104 104),(R Z613 u80 80)⟩,⟨Z1427,Z5105,Z1427,Z1427⟩,⟨(R (R Z2485 u80 80) u104 104),(R (R Z5636 u106 106) u126 126),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3467,Z6440,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3800,Z6815,(R Z162 u8 8)⟩,⟨Z986,(R (R (R Z4796 u8 8) u60 60) u124 124),Z986,Z986⟩,⟨(R u93 Z1595 93),(R Z5245 u126 126),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R Z2679 u124 124),(R (R Z5854 u60 60) u124 124),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z329,Z4071,(R (R Z7293 u16 16) u80 80),Z329⟩,⟨Z1140,(R (R Z4903 u8 8) u126 126),Z1140,Z1140⟩,⟨(R u103 (R u99 Z2020 99) 103),(R Z5399 u106 106),(R u103 (R u99 Z2020 99) 103),(R u103 (R u99 Z2020 99) 103)⟩,⟨(R (R Z2892 u88 88) u104 104),(R (R Z6110 u16 16) u80 80),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨Z530,(R Z4341 u106 106),(R (R Z7470 u16 16) u80 80),Z530⟩,⟨Z1345,(R Z5037 u106 106),Z1345,Z1345⟩,⟨(R u45 Z2312 45),Z5526,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R (R Z3313 u124 124) u126 126),(R (R Z6311 u16 16) u80 80),(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩,⟨⟨Z714,(R (R Z4667 u106 106) u126 126),(R Z7797 u104 104),Z714⟩,⟨(R Z1462 u124 124),Z5126,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u113 Z2511 113),Z5658,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3559,Z6542,Z3559,Z3559⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37293 ok37293)
