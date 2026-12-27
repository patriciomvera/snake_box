import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s30467 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473717) (lf 9076770951952484466724) (lf 57349)) (node (lf 10846928735012479320070) (lf 1008918473160097859) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1646665) (lf 1008900885806055468) (lf 1646665) (lf 1646665)) (node (lf 15503777959) (lf 9932333076) (lf 15503777959) (lf 15503777959))) (node (node (lf 92918464454789) (lf 3285391) (lf 129754720993336) (lf 92918464454789)) (node (lf 8707709974640019669132) (lf 1080950781652107294) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16309199059) (lf 7896125292435443646508) (lf 16309199059) (lf 16309199059)) (node (lf 140203773485231) (lf 16845832248) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 79724190736521) (lf 900805692213452828) (lf 9445795942803289505896) (lf 79724190736521)) (node (lf 9002857885867424759956) (lf 1144052853481914492) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 761931) (lf 1144014369366474806) (lf 761931) (lf 761931)) (node (lf 140204310421687) (lf 81372987424776) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 14563844233) (lf 1080971124496269356) (lf 14563844233) (lf 14563844233)) (node (lf 2056347) (lf 92369580458014) (lf 2056347) (lf 2056347)) (node (lf 6510288977) (lf 139652204838996) (lf 6510288977) (lf 6510288977)) (node (lf 1157564759124345056) (lf 828743700665794580) (lf 1157564759124345056) (lf 1157564759124345056)))) (node (node (node (lf 1089541) (lf 3522881) (lf 1107976775717748774) (lf 1089541)) (node (lf 101716168335525) (lf 14362632278) (lf 101716168335525) (lf 101716168335525)) (node (lf 118760746303624) (lf 112161460944960) (lf 118760746303624) (lf 118760746303624)) (node (lf 8855486620552901755048) (lf 1130533258909286422) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 13624270987) (lf 3539325) (lf 134153707094086) (lf 13624270987)) (node (lf 105015105872015) (lf 918828891647868972) (lf 105015105872015) (lf 105015105872015)) (node (lf 134704738771093) (lf 98967723868206) (lf 134704738771093) (lf 134704738771093)) (node (lf 62129722695729) (lf 14496522328) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 29139004465171) (lf 783715955963707422) (lf 29139004465171) (lf 29139004465171)) (node (lf 93696104730989123407757334) (lf 7527046286976412385308) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1728715) (lf 13422362688) (lf 1728715) (lf 1728715)) (node (lf 2089211) (lf 129751499767816) (lf 2089211) (lf 2089211))) (node (node (lf 1286173) (lf 11677491246) (lf 1286173) (lf 1286173)) (node (lf 12684992669) (lf 95668115193886) (lf 12684992669) (lf 12684992669)) (node (lf 106994141370981130044981282) (lf 139654889193596) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3424519) (lf 8560027923010472411158) (lf 3424519) (lf 3424519)))) (node (node (node (lf 2617319431) (lf 3424597) (lf 15570108464) (lf 2617319431)) (node (lf 1400875) (lf 16107724912) (lf 1400875) (lf 1400875)) (node (lf 12249052440094493458444) (lf 1008923975550238806) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 132507057873069) (lf 1130537657895387172) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 95118293049477) (lf 98965710725172) (lf 129757942218856) (lf 95118293049477)) (node (lf 3691421747) (lf 100065222328374) (lf 3691421747) (lf 3691421747)) (node (lf 119311441748167) (lf 116559910174766) (lf 119311441748167) (lf 119311441748167)) (node (lf 132507124990184) (lf 17181925504) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 117108525670533) (lf 1080950779504255006) (lf 117108525670533) (lf 117108525670533)) (node (lf 35737953558581) (lf 918820090991345692) (lf 35737953558581) (lf 35737953558581)) (node (lf 8389369885) (lf 1080987063388209216) (lf 8389369885) (lf 8389369885)) (node (lf 9445872513900345000124) (lf 9395896332) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 999903581552459918) (lf 12214362166) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12819292319) (lf 1144001175226941470) (lf 12819292319) (lf 12819292319)) (node (lf 1876069) (lf 698136016963354636) (lf 1876069) (lf 1876069)) (node (lf 3440925) (lf 972859988790345750) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11208417415) (lf 3408225) (lf 1062977062656868400) (lf 11208417415)) (node (lf 90671650296583557193433100) (lf 92369446895644) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 130856783528134) (lf 8264952087519248678956) (lf 130856783528134) (lf 130856783528134)) (node (lf 9298240007367613317292) (lf 1130537658029604902) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 96216999387275) (lf 1179715) (lf 1062977062656868432) (lf 96216999387275)) (node (lf 64325255864341) (lf 1008916277358231624) (lf 64325255864341) (lf 64325255864341)) (node (lf 48934106603593) (lf 109963242962996) (lf 48934106603593) (lf 48934106603593)) (node (lf 139104664576213) (lf 138004682096720) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14429642887) (lf 1597608) (lf 14429642887) (lf 14429642887)) (node (lf 417835) (lf 9371900838335818137628) (lf 417835) (lf 417835)) (node (lf 8523604055) (lf 131954818023496) (lf 8523604055) (lf 8523604055)) (node (lf 9408965512754617893054) (lf 9076536752677232869390) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10773348923200854310916) (lf 524323) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 680003) (lf 9371909846634584522782) (lf 680003) (lf 680003)) (node (lf 7047274567) (lf 747682759824424974) (lf 7047274567) (lf 7047274567)) (node (lf 3227943) (lf 1153011673150652452) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1204357) (lf 3178809) (lf 9445831934216913190948) (lf 1204357)) (node (lf 88859811120685952352403462) (lf 13690830915) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57730333745223) (lf 1008901985317683246) (lf 57730333745223) (lf 57730333745223)) (node (lf 1621357445551800420) (lf 1130537656821645332) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 110512261111941) (lf 3482023) (lf 1062950674377605176) (lf 110512261111941)) (node (lf 61026184060971) (lf 94569275457580) (lf 61026184060971) (lf 61026184060971)) (node (lf 16309182611) (lf 8265105209906579554348) (lf 16309182611) (lf 16309182611)) (node (lf 16040911023) (lf 1071957876786708536) (lf 16040911023) (lf 16040911023))) (node (node (lf 9731948684) (lf 1008895937198424092) (lf 9445831974898843418734) (lf 9731948684)) (node (lf 1499191) (lf 7526983236581629083676) (lf 1499191) (lf 1499191)) (node (lf 778267) (lf 8265105215404137693238) (lf 778267) (lf 778267)) (node (lf 140204310192311) (lf 90169080578056) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 118757323341960) (lf 1144008871808360492) (lf 118757323341960) (lf 118757323341960)) (node (lf 4362575917) (lf 1134999475678314526) (lf 4362575917) (lf 4362575917)) (node (lf 141302345490649) (lf 131955757547606) (lf 141302345490649) (lf 141302345490649)) (node (lf 141304291786976) (lf 129752305074196) (lf 141304291786976) (lf 141304291786976)))) (node (node (node (lf 1409392645) (lf 3260743) (lf 9445831935316424818726) (lf 1409392645)) (node (lf 128105521160359) (lf 1080987066810892384) (lf 128105521160359) (lf 128105521160359)) (node (lf 1663051) (lf 1376320) (lf 1663051) (lf 1663051)) (node (lf 7449976939) (lf 747687708499165220) (lf 7449976939) (lf 7449976939))) (node (node (lf 9887797112474035109892) (lf 3441023) (lf 15570108496) (lf 9887797112474035109892)) (node (lf 1071952929991475342) (lf 1135001673762045996) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1098997070630109332) (lf 8264961095818015064110) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 70926084153425) (lf 15838961772) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 10537312403) (lf 86865915412510) (lf 10537312403) (lf 10537312403)) (node (lf 101717107859607) (lf 94568469331996) (lf 101717107859607) (lf 101717107859607)) (node (lf 1663131) (lf 1080976068271767616) (lf 1663131) (lf 1663131)) (node (lf 70926889558125) (lf 140746616209416) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 121506572181645) (lf 98960543318068) (lf 121506572181645) (lf 121506572181645)) (node (lf 1564735) (lf 98966650126366) (lf 1564735) (lf 1564735)) (node (lf 1876163) (lf 1130485978969063432) (lf 1876163) (lf 1876163)) (node (lf 3260681) (lf 10066722838) (lf 3260681) (lf 3260681)))) (node (node (node (lf 4764852231) (lf 3408215) (lf 16509747248) (lf 4764852231)) (node (lf 15772000427) (lf 1144046257687216240) (lf 15772000427) (lf 15772000427)) (node (lf 12249124504285802504204) (lf 15033761888) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 132507057823917) (lf 1130504672680280102) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 6346382602072256233604) (lf 109960827043907) (lf 134156257230956) (lf 6346382602072256233604)) (node (lf 12282388627) (lf 1135007171320184886) (lf 12282388627) (lf 12282388627)) (node (lf 119311441649815) (lf 123156980039726) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986913395) (lf 1044943975603830854) (lf 7986913395) (lf 7986913395))) (node (node (lf 30238650327059) (lf 13087522846) (lf 30238650327059) (lf 30238650327059)) (node (lf 171528109367348) (lf 1080949679992602652) (lf 171528109367348) (lf 171528109367348)) (node (lf 15101304989) (lf 16107044928) (lf 15101304989) (lf 15101304989)) (node (lf 70927023792239) (lf 134149814779916) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 6510092319) (lf 109955995164736) (lf 6510092319) (lf 6510092319)) (node (lf 17114325151) (lf 109961766567966) (lf 17114325151) (lf 17114325151)) (node (lf 7852630117) (lf 10403020812) (lf 7852630117) (lf 7852630117)) (node (lf 3359007) (lf 9445831926520331796502) (lf 3359007) (lf 3359007)))) (node (node (node (lf 145136138895364) (lf 3539297) (lf 1071986461069115440) (lf 145136138895364)) (node (lf 90673421238059478307602444) (lf 918820095554846748) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 130856783495310) (lf 8264961094718503436332) (lf 130856783495310) (lf 130856783495310)) (node (lf 13503584177088541573222) (lf 2056240) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 9731956871) (lf 139648916652158) (lf 1153049056546455632) (lf 9731956871)) (node (lf 101716973740197) (lf 13691387980) (lf 101716973740197) (lf 101716973740197)) (node (lf 123709622509781) (lf 123157382692916) (lf 123709622509781) (lf 123709622509781)) (node (lf 139104664330421) (lf 1130538760896692312) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 100615985488007) (lf 819749701120606252) (lf 100615985488007) (lf 100615985488007)) (node (lf 1548459) (lf 123155772080156) (lf 1548459) (lf 1548459)) (node (lf 1843423) (lf 9298113888429124780108) (lf 1843423) (lf 1843423)) (node (lf 70927023841345) (lf 101164599672846) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 125905692598437) (lf 138549404860480) (lf 125905692598437) (lf 125905692598437)) (node (lf 1630279) (lf 9371954882630858309662) (lf 1630279) (lf 1630279)) (node (lf 7986798663) (lf 16845488142) (lf 7986798663) (lf 7986798663)) (node (lf 3375405) (lf 8560118002699601379364) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1204359) (lf 3391803) (lf 9002839861568947552294) (lf 1204359)) (node (lf 100616656707719) (lf 1135019269370642508) (lf 100616656707719) (lf 100616656707719)) (node (lf 48933703852041) (lf 900818892795478068) (lf 48933703852041) (lf 48933703852041)) (node (lf 1621357445551784008) (lf 1130504671606538262) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 13490266249) (lf 3187075) (lf 9445795916415010439224) (lf 13490266249)) (node (lf 61026184060943) (lf 109962438246472) (lf 61026184060943) (lf 61026184060943)) (node (lf 12544308438262711230546) (lf 9298167914032467279916) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 62129856946281) (lf 13288824902) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1543675923) (lf 1080971123422527516) (lf 1543675923) (lf 1543675923)) (node (lf 31339772698647) (lf 9297870667660967264284) (lf 31339772698647) (lf 31339772698647)) (node (lf 1810643) (lf 8855446061760190873654) (lf 1810643) (lf 1810643)) (node (lf 1144050111280234678) (lf 9127198728) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 118759605043336) (lf 107214061174830) (lf 118759605043336) (lf 118759605043336)) (node (lf 4094074909) (lf 7822194193255813709854) (lf 4094074909) (lf 4094074909)) (node (lf 1153045214564942040) (lf 9298240000213807661152) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3195139) (lf 9003074038853966594068) (lf 3195139) (lf 3195139)))) (node (node (node (lf 10000343173) (lf 3391821) (lf 1044936275599491120) (lf 10000343173)) (node (lf 128104447385737) (lf 15033983072) (lf 128104447385737) (lf 128104447385737)) (node (lf 1925323) (lf 1008916278968844360) (lf 1925323) (lf 1925323)) (node (lf 1941613) (lf 11007123492) (lf 1941613) (lf 1941613))) (node (node (lf 95118293049483) (lf 89620667826204) (lf 16509747280) (lf 95118293049483)) (node (lf 35737416622125) (lf 954858788178526254) (lf 35737416622125) (lf 35737416622125)) (node (lf 65426915254343) (lf 963865983540789294) (lf 65426915254343) (lf 65426915254343)) (node (lf 111225898279995991999184944) (lf 16375513115) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 117108525670547) (lf 918821190502998046) (lf 117108525670547) (lf 117108525670547)) (node (lf 135801968320663) (lf 8855220867485170778140) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510321741) (lf 14227767360) (lf 6510321741) (lf 6510321741)) (node (lf 114852675792889672121417788) (lf 9445795890026731372552) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 990895282651873420) (lf 1080962874132160564) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 8523358271) (lf 100066161770526) (lf 8523358271) (lf 8523358271)) (node (lf 1892547) (lf 16845438984) (lf 1892547) (lf 1892547)) (node (lf 3162383) (lf 1098960780235505686) (lf 3162383) (lf 3162383)))) (node (node (node (lf 79187223900077411688054791) (lf 3277145) (lf 1153030364848504880) (lf 79187223900077411688054791)) (node (lf 8633859947400709554314) (lf 16913031292) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1062970472097464460) (lf 1135039058768003184) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 139104127590605) (lf 1130512369261789222) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 7527046286980775231620) (lf 116557896908867) (lf 135255903092846) (lf 7527046286980775231620)) (node (lf 1482805) (lf 116557896908864) (lf 1482805) (lf 1482805)) (node (lf 9076798002144061571270) (lf 138550143057966) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577880275) (lf 1130534361642156102) (lf 16577880275) (lf 16577880275))) (node (node (lf 10256777044239291965446) (lf 94569275613228) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 101717040857256) (lf 109961632350236) (lf 101717040857256) (lf 101717040857256)) (node (lf 16980353229) (lf 17046683712) (lf 16980353229) (lf 16980353229)) (node (lf 115457101795695841518534718) (lf 6125057700878335901710) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 319523) (lf 112163272884288) (lf 319523) (lf 319523)) (node (lf 4362575929) (lf 8855355976573503766558) (lf 4362575929) (lf 4362575929)) (node (lf 16443580645) (lf 972862741059141644) (lf 16443580645) (lf 16443580645)) (node (lf 3277089) (lf 7969741127546529169444) (lf 3277089) (lf 3277089)))) (node (node (node (lf 145140366778372) (lf 3178857) (lf 1153052355081388080) (lf 145140366778372)) (node (lf 103915460010125) (lf 1134992877669023772) (lf 103915460010125) (lf 103915460010125)) (node (lf 62128917192781) (lf 963864884029161516) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192090799) (lf 16844980272) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 96217938911371) (lf 92369916755996) (lf 1099009158747635792) (lf 96217938911371)) (node (lf 103916265447589) (lf 1080981567977685078) (lf 103916265447589) (lf 103916265447589)) (node (lf 15101272279) (lf 138550545711156) (lf 15101272279) (lf 15101272279)) (node (lf 1135041812513849524) (lf 1130534364192292972) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 7896026205551422750854) (lf 900814494413422636) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1564843) (lf 9298239962830412316700) (lf 1564843) (lf 1564843)) (node (lf 17114587351) (lf 131955086458956) (lf 17114587351) (lf 17114587351)) (node (lf 70926889525345) (lf 129751902421006) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 125906229502117) (lf 139651063988288) (lf 125906229502117) (lf 125906229502117)) (node (lf 12027736550504384708614) (lf 139648580960286) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16577798375) (lf 1071941932995690510) (lf 16577798375) (lf 16577798375)) (node (lf 3359023) (lf 11006509092) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1335435) (lf 3522875) (lf 134151559610406) (lf 1335435)) (node (lf 8486322024707362447522) (lf 14228414548) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 119310502125705) (lf 1008906383364194358) (lf 119310502125705) (lf 119310502125705)) (node (lf 128108474212521) (lf 85222218137622) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 9597722763) (lf 3416479) (lf 118760544075846) (lf 9597722763)) (node (lf 91276186993368266130636814) (lf 1376400) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 12544308438262509879316) (lf 139649520484396) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 62129856913457) (lf 1269840) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 14161207443) (lf 1135014318951071772) (lf 14161207443) (lf 14161207443)) (node (lf 65424633159703) (lf 11275567132) (lf 65424633159703) (lf 65424633159703)) (node (lf 1827027) (lf 131953610063926) (lf 1827027) (lf 1827027)) (node (lf 2056315) (lf 108860778528776) (lf 2056315) (lf 2056315))) (node (node (lf 1286299) (lf 1080959575597105187) (lf 1286299) (lf 1286299)) (node (lf 8389107741) (lf 9297933719155262193694) (lf 8389107741) (lf 8389107741)) (node (lf 843877) (lf 9372081019704308629600) (lf 843877) (lf 843877)) (node (lf 3449251) (lf 6789140491931134230550) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11074183301) (lf 3178833) (lf 1153022668266995760) (lf 11074183301)) (node (lf 1044928033423917192) (lf 1144037459110920259) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 44535388921869) (lf 1135019267558703180) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129722466349) (lf 1044925283906158628) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 112709673787525) (lf 107212988088350) (lf 130856380121176) (lf 112709673787525)) (node (lf 1369155862660497452) (lf 1144009972528431150) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 103367511432038939215151174) (lf 7822320302841473335342) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 141303419363565) (lf 16510050422) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 12147925125) (lf 1008895937332641822) (lf 12147925125) (lf 12147925125)) (node (lf 9076626847213796245654) (lf 98966515908636) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8389369941) (lf 1080981565829988416) (lf 8389369941) (lf 8389369941)) (node (lf 141304224653533) (lf 91268860657676) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 86441664369572064459407374) (lf 954863182198366262) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4228243487) (lf 963857187447767070) (lf 4228243487) (lf 4228243487)) (node (lf 1925283) (lf 1130522262853320712) (lf 1925283) (lf 1925283)) (node (lf 3162391) (lf 127553416003606) (lf 3162391) (lf 3162391)))) (node (node (node (lf 13355786375) (lf 3473755) (lf 134148203872304) (lf 13355786375)) (node (lf 26941055082509) (lf 1144052854756982908) (lf 26941055082509) (lf 26941055082509)) (node (lf 13624729743) (lf 7379481350381815316524) (lf 13624729743) (lf 13624729743)) (node (lf 9298240007368016167084) (lf 1044926383417786406) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1215988393071165446) (lf 123156242235488) (lf 972886377069412422) (lf 1215988393071165446)) (node (lf 29140480991253) (lf 138548129792064) (lf 29140480991253) (lf 29140480991253)) (node (lf 9076798002144061472918) (lf 954862082686713908) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2007157) (lf 127553751547984) (lf 2007157) (lf 2007157))) (node (node (lf 10671546503) (lf 13087604800) (lf 10671546503) (lf 10671546503)) (node (lf 1007677) (lf 112160655638556) (lf 1007677) (lf 1007677)) (node (lf 1826911) (lf 8265105225299742343240) (lf 1826911) (lf 1826911)) (node (lf 141304358887615) (lf 7305649321597894688782) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1466531) (lf 123151745310784) (lf 1466531) (lf 1466531)) (node (lf 8657575985) (lf 8855392005370522796062) (lf 8657575985) (lf 8657575985)) (node (lf 16443547813) (lf 1153006726154289164) (lf 16443547813) (lf 16443547813)) (node (lf 3260709) (lf 11006246948) (lf 3260709) (lf 3260709)))) (node (node (node (lf 11342520455) (lf 3309929) (lf 108863999754296) (lf 11342520455)) (node (lf 846771849111306380) (lf 900806796556959774) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1513271053890756684) (lf 7527172396562072010796) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 17114734831) (lf 138004547862576) (lf 17114734831) (lf 17114734831))) (node (node (lf 10671480967) (lf 878297595318222876) (lf 9003074076237361938520) (lf 10671480967)) (node (lf 134702859460757) (lf 16107307120) (lf 134702859460757) (lf 134702859460757)) (node (lf 15101272265) (lf 963870381587300406) (lf 15101272265) (lf 15101272265)) (node (lf 65428660084791) (lf 1130538762373087342) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 12416376969) (lf 954857684640227372) (lf 12416376969) (lf 12416376969)) (node (lf 1466523) (lf 9372080982320913285148) (lf 1466523) (lf 1466523)) (node (lf 17114587295) (lf 123159530176596) (lf 17114587295) (lf 17114587295)) (node (lf 141304359002353) (lf 1071934784022380558) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 8412526037914533249156) (lf 13423370312) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15503909063) (lf 819749701456150572) (lf 15503909063) (lf 15503909063)) (node (lf 16040911047) (lf 1130538755930636302) (lf 16040911047) (lf 16040911047)) (node (lf 3244337) (lf 7969885242734605287460) (lf 3244337) (lf 3244337)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3522869) (lf 8781695104366632828964) (lf 77978150488493595035746308)) (node (lf 10847144912193109418018) (lf 1080976071694614604) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 48933703852103) (lf 1080958479844114476) (lf 48933703852103) (lf 48933703852103)) (node (lf 9076870068535266164902) (lf 10403086356) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 110510650499205) (lf 3342703) (lf 134152767569976) (lf 110510650499205)) (node (lf 1062952877763625100) (lf 10604380190) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14295916691) (lf 8265060173910305767468) (lf 14295916691) (lf 14295916691)) (node (lf 16040943791) (lf 1130512370469748792) (lf 16040943791) (lf 16040943791))) (node (node (lf 79724123619464) (lf 918841536836894748) (lf 9003083094431732973676) (lf 79724123619464)) (node (lf 9002839869819446395028) (lf 756691609286066204) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 761883) (lf 109963377180726) (lf 761883) (lf 761883)) (node (lf 135805995245751) (lf 6124994647185017716744) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 14564139157) (lf 11544059948) (lf 14564139157) (lf 14564139157)) (node (lf 9224227824150015983770) (lf 900812295054622750) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8657838169) (lf 8855446079352376918102) (lf 8657838169) (lf 8657838169)) (node (lf 141304291885296) (lf 108861583835156) (lf 141304291885296) (lf 141304291885296)))) (node (node (node (lf 872488965) (lf 3547567) (lf 1153012772662542374) (lf 872488965)) (node (lf 92919941079177) (lf 14362001475) (lf 92919941079177) (lf 92919941079177)) (node (lf 127556839325832) (lf 117659019165760) (lf 127556839325832) (lf 127556839325832)) (node (lf 1049465172316979368) (lf 1071941933532561430) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 7453250302387237781643) (lf 3359103) (lf 135253218738246) (lf 7453250302387237781643)) (node (lf 131403384938639) (lf 954857688666898476) (lf 131403384938639) (lf 131403384938639)) (node (lf 1098999269854716114) (lf 819750793988456494) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 70926084186193) (lf 16846094424) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 46731190509587) (lf 878297595452440606) (lf 46731190509587) (lf 46731190509587)) (node (lf 93696104730988573316399126) (lf 7822194192156302082076) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 2056403) (lf 1144024264971190336) (lf 2056403) (lf 2056403)) (node (lf 2056435) (lf 130851011411976) (lf 2056435) (lf 2056435))) (node (node (lf 1946329101) (lf 1144009973803499566) (lf 1946329101) (lf 1946329101)) (node (lf 16980091053) (lf 810734798640676894) (lf 16980091053) (lf 16980091053)) (node (lf 1892581) (lf 137999849668635) (lf 1892581) (lf 1892581)) (node (lf 3178761) (lf 9076536757075279380502) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4764803079) (lf 3473749) (lf 15838576688) (lf 4764803079)) (node (lf 3154485291) (lf 1135039058432458864) (lf 3154485291) (lf 3154485291)) (node (lf 12249124497688531386380) (lf 14362673238) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 139104127639757) (lf 1130538757407031332) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 112710479093893) (lf 10939924544) (lf 134155988795496) (lf 112710479093893)) (node (lf 12282405043) (lf 900819990696493110) (lf 12282405043) (lf 12282405043)) (node (lf 119311441748119) (lf 8265105211006091182126) (lf 119311441748119) (lf 119311441748119)) (node (lf 140753663541484) (lf 108862053679174) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 117110136348821) (lf 1080971123556745246) (lf 117110136348821) (lf 117110136348821)) (node (lf 1405158271937331252) (lf 954848888547180572) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 15101305045) (lf 15033172032) (lf 15101305045) (lf 15101305045)) (node (lf 9445872513899808129212) (lf 118756651761676) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 8191210140077751713934) (lf 13087719478) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17114325175) (lf 7527172388865490616350) (lf 17114325175) (lf 17114325175)) (node (lf 7315726437) (lf 738675560435449868) (lf 7315726437) (lf 7315726437)) (node (lf 3473693) (lf 1107967979624726550) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13355901063) (lf 3473761) (lf 1071984262045827120) (lf 13355901063)) (node (lf 90673421238059478307651620) (lf 774704907478728732) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 122059348295822) (lf 98967589650476) (lf 122059348295822) (lf 122059348295822)) (node (lf 1957999) (lf 1130538757541249062) (lf 1957999) (lf 1957999))) (node (node (lf 9731956875) (lf 1597584) (lf 1071984262045827152) (lf 9731956875)) (node (lf 64324987297813) (lf 1080973871396290632) (lf 64324987297813) (lf 64324987297813)) (node (lf 53332287348809) (lf 112162266251316) (lf 53332287348809) (lf 53332287348809)) (node (lf 139104664576181) (lf 135250333057104) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 14429905047) (lf 783720904101576748) (lf 14429905047) (lf 14429905047)) (node (lf 94905178124558540946620442) (lf 8265105201110486532124) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6376054815) (lf 138551887888456) (lf 6376054815) (lf 6376054815)) (node (lf 2105473) (lf 747675608838094862) (lf 2105473) (lf 2105473))) (node (node (lf 10773348927598900822020) (lf 1335360) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1630403) (lf 8855446048566051340318) (lf 1630403) (lf 1630403)) (node (lf 7047274535) (lf 1130504671069667342) (lf 7047274535) (lf 7047274535)) (node (lf 3260711) (lf 101166076067876) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1335429) (lf 3227961) (lf 91264834207782) (lf 1335429)) (node (lf 100617059377319) (lf 13691805772) (lf 100617059377319) (lf 100617059377319)) (node (lf 48933166964745) (lf 1080959579355742254) (lf 48933166964745) (lf 48933166964745)) (node (lf 13282160193960349040712) (lf 1130493676490096662) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 11342585993) (lf 3252619) (lf 1098979471933440056) (lf 11342585993)) (node (lf 34637904994343) (lf 95668787085358) (lf 34637904994343) (lf 34637904994343)) (node (lf 8929188018558074372242) (lf 117659287601196) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 17114718383) (lf 1130534360702631992) (lf 17114718383) (lf 17114718383))) (node (node (lf 9731948680) (lf 1008913529384468508) (lf 9445840985396633059444) (lf 9731948680)) (node (lf 31339772796967) (lf 7822131141761518780444) (lf 31339772796967) (lf 31339772796967)) (node (lf 680011) (lf 8855401025763917086774) (lf 680011) (lf 680011)) (node (lf 135805189939383) (lf 91268592222216) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 118759605059732) (lf 1144021519279570988) (lf 118759605059732) (lf 118759605059732)) (node (lf 4362575901) (lf 6420241643651337650206) (lf 4362575901) (lf 4362575901)) (node (lf 141302345474265) (lf 138552827412566) (lf 141302345474265) (lf 141302345474265)) (node (lf 141304157569248) (lf 134150351650836) (lf 141304157569248) (lf 141304157569248)))) (node (node (node (lf 2483134469) (lf 3293511) (lf 12348489776) (lf 2483134469)) (node (lf 128104447402121) (lf 1080987068958376032) (lf 128104447402121) (lf 128104447402121)) (node (lf 5167996939) (lf 138549740404800) (lf 5167996939) (lf 5167996939)) (node (lf 16040960235) (lf 1130494776941264932) (lf 16040960235) (lf 16040960235))) (node (node (lf 86321394720907) (lf 3473791) (lf 15838576720) (lf 86321394720907)) (node (lf 1071961176664260750) (lf 1144008873016803372) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1098999269653364884) (lf 8855256906177794457646) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 70926084153393) (lf 16846258284) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 12147925139) (lf 107212987432990) (lf 12147925139) (lf 12147925139)) (node (lf 135802102669479) (lf 9297933718055750565916) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224371956932425629850) (lf 13690830912) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 114852675792889672658419804) (lf 1098953083654373384) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 846763051944411276) (lf 918833285130903604) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4362592311) (lf 819741997895434270) (lf 4362592311) (lf 4362592311)) (node (lf 1876131) (lf 1130494775062216712) (lf 1876131) (lf 1876131)) (node (lf 3293449) (lf 82468741185558) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2617434119) (lf 3424599) (lf 17180917808) (lf 2617434119)) (node (lf 11745452171) (lf 1144046259834699888) (lf 11745452171) (lf 11745452171)) (node (lf 129757137707210) (lf 1135030262674980960) (lf 129757137707210) (lf 129757137707210)) (node (lf 139104396091597) (lf 11141341222) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 7526974222789667537028) (lf 109964250185800) (lf 135255768875116) (lf 7526974222789667537028)) (node (lf 16308953267) (lf 1144014370574942262) (lf 16308953267) (lf 16308953267)) (node (lf 135804250415255) (lf 9298167915131978907694) (lf 135804250415255) (lf 135804250415255)) (node (lf 16577896691) (lf 1130531063107223622) (lf 16577896691) (lf 16577896691))) (node (node (lf 47832447049751) (lf 1134996726899245086) (lf 47832447049751) (lf 47832447049751)) (node (lf 12416639157) (lf 10469507100) (lf 12416639157) (lf 12416639157)) (node (lf 14832804045) (lf 1135039055815114816) (lf 14832804045) (lf 14832804045)) (node (lf 115457138711704186634747966) (lf 135249326424076) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 6510092317) (lf 109964249595968) (lf 6510092317) (lf 6510092317)) (node (lf 1144019320927797406) (lf 7822338308443889827870) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 7315693605) (lf 16845471756) (lf 7315693605) (lf 7315693605)) (node (lf 3408159) (lf 6789149506826970382372) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1188989884648439812) (lf 3162467) (lf 1099008059235991600) (lf 1188989884648439812)) (node (lf 95119232770189) (lf 954848892573876252) (lf 95119232770189) (lf 95119232770189)) (node (lf 1071978770662473870) (lf 100067101294636) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 13503521126143666995246) (lf 108862053597232) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 96217938927759) (lf 139647641436227) (lf 1071986461069115472) (lf 96217938927759)) (node (lf 99517816152213) (lf 1135019265948090444) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311441764553) (lf 9298167918430513791028) (lf 119311441764553) (lf 119311441764553)) (node (lf 134705544077493) (lf 1130533264412213352) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 118208171532423) (lf 94568939257900) (lf 118208171532423) (lf 118208171532423)) (node (lf 1548443) (lf 9298167905236374257692) (lf 1548443) (lf 1548443)) (node (lf 17114603743) (lf 8855446073854818779212) (lf 17114603743) (lf 17114603743)) (node (lf 70927023743073) (lf 108861181181966) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 99517145063557) (lf 138546787147840) (lf 99517145063557) (lf 99517145063557)) (node (lf 56630687899719) (lf 131951999451166) (lf 56630687899719) (lf 56630687899719)) (node (lf 7986798631) (lf 85221681266702) (lf 7986798631) (lf 7986798631)) (node (lf 3391789) (lf 8781478931584518651940) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1335431) (lf 3440955) (lf 108862791794726) (lf 1335431)) (node (lf 100617059360903) (lf 1144026463994478659) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729796874249) (lf 1008905283852566580) (lf 57729796874249) (lf 57729796874249)) (node (lf 132506789404873) (lf 10403102742) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 7379454313395251101828) (lf 3219847) (lf 9003083065844430651448) (lf 7379454313395251101828)) (node (lf 25841409253391) (lf 112161461502028) (lf 25841409253391) (lf 25841409253391)) (node (lf 12544200349672429731860) (lf 9371954890327439704108) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 62129856946257) (lf 13288562758) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10134659219) (lf 10940022812) (lf 10134659219) (lf 10134659219)) (node (lf 65424767508519) (lf 819747501627588636) (lf 65424767508519) (lf 65424767508519)) (node (lf 1810635) (lf 123157516910646) (lf 1810635) (lf 1810635)) (node (lf 1112522164304265398) (lf 1044909887320358920) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1269787) (lf 918829992434565166) (lf 1269787) (lf 1269787)) (node (lf 8389107765) (lf 8264916051025648255006) (lf 8389107765) (lf 8389107765)) (node (lf 140752589668572) (lf 9372026976508780085344) (lf 140752589668572) (lf 140752589668572)) (node (lf 3219847) (lf 9445831925420820168724) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11074084997) (lf 3440973) (lf 1062950674377408560) (lf 11074084997)) (node (lf 128105521160329) (lf 1135030262339436640) (lf 128105521160329) (lf 128105521160329)) (node (lf 1663115) (lf 1080973873006903368) (lf 1663115) (lf 1663115)) (node (lf 68726792478797) (lf 16845668388) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 112710479093899) (lf 107212853870620) (lf 17180917840) (lf 112710479093899)) (node (lf 62125695688749) (lf 1008901983707070510) (lf 62125695688749) (lf 62125695688749)) (node (lf 48934106488855) (lf 1008901980485582894) (lf 48934106488855) (lf 48934106488855)) (node (lf 111225898279995991998988336) (lf 16375832692) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 10537312389) (lf 918841536971112478) (lf 10537312389) (lf 10537312389)) (node (lf 7010591510958326464662) (lf 95667980976156) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8389402717) (lf 1135023662652096576) (lf 8389402717) (lf 8389402717)) (node (lf 114852565098911132447113276) (lf 9445831918823750402056) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 8117414155484147122316) (lf 12080930868) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4228309039) (lf 9297978755151535980574) (lf 4228309039) (lf 4228309039)) (node (lf 1892515) (lf 1130512367248523272) (lf 1892515) (lf 1892515)) (node (lf 3211535) (lf 1153003976569258006) (lf 3211535) (lf 3211535)))) (node (node (node (lf 9597689991) (lf 3359067) (lf 127550328799280) (lf 9597689991)) (node (lf 1417261) (lf 17046986878) (lf 1417261) (lf 1417261)) (node (lf 1062970472097464460) (lf 16912810108) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 139104127590573) (lf 91269867634726) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 7527046286980976582788) (lf 116561319952468) (lf 135256305746036) (lf 7527046286980976582788)) (node (lf 31339638579237) (lf 123154966773824) (lf 31339638579237) (lf 31339638579237)) (node (lf 8191327264458147414166) (lf 139649654702126) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577880243) (lf 1130538759688732742) (lf 16577880243) (lf 16577880243))) (node (node (lf 10671546515) (lf 107213927809068) (lf 10671546515) (lf 10671546515)) (node (lf 499763) (lf 7822338307344378200092) (lf 499763) (lf 499763)) (node (lf 14832738461) (lf 1144052852273938496) (lf 14832738461) (lf 14832738461)) (node (lf 141304358953199) (lf 738668407435853838) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1351843) (lf 116553870237760) (lf 1351843) (lf 1351843)) (node (lf 4362543153) (lf 112160789856286) (lf 4362543153) (lf 4362543153)) (node (lf 15638241445) (lf 1044920335097200652) (lf 15638241445) (lf 15638241445)) (node (lf 3178789) (lf 8560036937906308562980) (lf 3178789) (lf 3178789)))) (node (node (node (lf 9731907719) (lf 3211625) (lf 1108019656671526960) (lf 9731907719)) (node (lf 130304812884133) (lf 1144000076923781148) (lf 130304812884133) (lf 130304812884133)) (node (lf 62128917192777) (lf 1008900880973955116) (lf 62128917192777) (lf 62128917192777)) (node (lf 140203907735783) (lf 138003205521456) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10671480971) (lf 107213659275292) (lf 1108019656671526992) (lf 10671480971)) (node (lf 101716973625493) (lf 14362476630) (lf 101716973625493) (lf 101716973625493)) (node (lf 14564384969) (lf 139650057355316) (lf 14564384969) (lf 14564384969)) (node (lf 1103514964915290292) (lf 1130537662727225452) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 10134659209) (lf 900814488306475052) (lf 10134659209) (lf 10134659209)) (node (lf 1564827) (lf 9372026939125384740892) (lf 1564827) (lf 1564827)) (node (lf 14967038111) (lf 138552156323916) (lf 14967038111) (lf 14967038111)) (node (lf 70926889525313) (lf 134149948997646) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 6641602578041397330052) (lf 954873077803057219) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14430052551) (lf 9372080983420424912926) (lf 14430052551) (lf 14430052551)) (node (lf 15638257863) (lf 1130534357884059662) (lf 15638257863) (lf 15638257863)) (node (lf 3457327) (lf 118758262374436) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1597579) (lf 3350935) (lf 135251071254566) (lf 1597579)) (node (lf 8486285992611741450374) (lf 14227767363) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 128106595147913) (lf 1080963977402253366) (lf 128106595147913) (lf 128106595147913)) (node (lf 132506789159081) (lf 137998776270870) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 11476770955) (lf 3441021) (lf 127556637229126) (lf 11476770955)) (node (lf 91277957943850287122169894) (lf 139649252196478) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12544308438262711230484) (lf 7379508373079091216430) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 70926084202545) (lf 2056272) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 14161436819) (lf 1144021518205829148) (lf 14161436819) (lf 14161436819)) (node (lf 93696104730989123407855654) (lf 1134999475544096796) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1827019) (lf 138550679928886) (lf 1827019) (lf 1827019)) (node (lf 1024123) (lf 9127460872) (lf 1024123) (lf 1024123))) (node (node (lf 1302683) (lf 1080959579020197934) (lf 1302683) (lf 1302683)) (node (lf 12685058221) (lf 6715398556030482104350) (lf 12685058221) (lf 12685058221)) (node (lf 876645) (lf 138554572243056) (lf 876645) (lf 876645)) (node (lf 3482023) (lf 90170020102166) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1105927) (lf 3244369) (lf 13288128560) (lf 1105927)) (node (lf 8560118005452542083208) (lf 1144037463741677664) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 59928551710733) (lf 1144026466813460556) (lf 59928551710733) (lf 59928551710733)) (node (lf 68726792233005) (lf 1062939682415673380) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 95118293082253) (lf 94568939913260) (lf 134154915053656) (lf 95118293082253)) (node (lf 1369155863667154990) (lf 98965710700596) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 103366625961301253300994070) (lf 109962840309806) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 141303419363561) (lf 16846340214) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 14295408773) (lf 1008893184392585246) (lf 14295408773) (lf 14295408773)) (node (lf 9076653869361651826838) (lf 819740898383806492) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6241820701) (lf 14362001472) (lf 6241820701) (lf 6241820701)) (node (lf 141304224653501) (lf 76971183046668) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 855771350710796430) (lf 1008906378532118582) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8523341871) (lf 1008893184392560670) (lf 8523341871) (lf 8523341871)) (node (lf 1990851) (lf 1130531058946473992) (lf 1990851) (lf 1990851)) (node (lf 3277079) (lf 129752439291926) (lf 3277079) (lf 3277079)))) (node (node (node (lf 10134610055) (lf 3490139) (lf 135247849717808) (lf 10134610055)) (node (lf 59926672416805) (lf 1144052852273938499) (lf 59926672416805) (lf 59926672416805)) (node (lf 16040681615) (lf 7895990184446622285868) (lf 16040681615) (lf 16040681615)) (node (lf 8855504637150434525356) (lf 1130533259983028262) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1215997189164187654) (lf 131952335257712) (lf 1098987168514834502) (lf 1215997189164187654)) (node (lf 64324987412517) (lf 139647641436224) (lf 64324987412517) (lf 64324987412517)) (node (lf 9076798001593970114710) (lf 963869282075672628) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727329415253) (lf 138004279394384) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 12282224791) (lf 109964250382408) (lf 12282224791) (lf 12282224791)) (node (lf 516147) (lf 9298077833243826683932) (lf 516147) (lf 516147)) (node (lf 6510338135) (lf 117661166649416) (lf 6510338135) (lf 6510338135)) (node (lf 9445881521099734106334) (lf 7969732108252646506510) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1351717) (lf 123158389325888) (lf 1351717) (lf 1351717)) (node (lf 96718788228421268288241712) (lf 116558836432926) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1892455) (lf 698140415144149006) (lf 1892455) (lf 1892455)) (node (lf 3309861) (lf 891802890870849572) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13490004103) (lf 3342697) (lf 12348686392) (lf 13490004103)) (node (lf 1062952877763674276) (lf 918821195066474526) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1513271053890756680) (lf 8855337969871575646252) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 140203907735727) (lf 138004682096688) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 11745222791) (lf 89620667170844) (lf 9445795934007196483672) (lf 11745222791)) (node (lf 134702322458773) (lf 1135039057157390448) (lf 134702322458773) (lf 134702322458773)) (node (lf 1008925627905638600) (lf 1008906378532094006) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 69826975031351) (lf 1153052356893474926) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 14563860617) (lf 1008900885470511148) (lf 14563860617) (lf 14563860617)) (node (lf 2056371) (lf 774711505488019486) (lf 2056371) (lf 2056371)) (node (lf 1843297) (lf 9371954912317672259668) (lf 1843297) (lf 1843297)) (node (lf 141304359002337) (lf 90169885884436) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 8412526040113556504708) (lf 954875276826345539) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14430036103) (lf 900814494748966956) (lf 14430036103) (lf 14430036103)) (node (lf 16040911015) (lf 1130493676355878932) (lf 16040911015) (lf 16040911015)) (node (lf 3375413) (lf 8560181053094384680996) (lf 3375413) (lf 3375413)))))) (node (node (node (node (node (lf 1106053) (lf 3424567) (lf 9003074047650059616292) (lf 1106053)) (node (lf 10847144907794593103878) (lf 1080976073842098252) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57729796874311) (lf 1135001675372658732) (lf 57729796874311) (lf 57729796874311)) (node (lf 1908841) (lf 16845537300) (lf 1908841) (lf 1908841))) (node (node (lf 11342520453) (lf 3408241) (lf 135252279214136) (lf 11342520453)) (node (lf 1433647) (lf 1134993977180651550) (lf 1433647) (lf 1433647)) (node (lf 16309215443) (lf 8855355984270085161004) (lf 16309215443) (lf 16309215443)) (node (lf 17114718439) (lf 138001057972280) (lf 17114718439) (lf 17114718439))) (node (node (lf 79724123619464) (lf 954848888547205148) (lf 9445804952201567518828) (lf 79724123619464)) (node (lf 9002857884217955877012) (lf 6346391615862070296604) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 778323) (lf 112162400469046) (lf 778323) (lf 778323)) (node (lf 140204310323415) (lf 82472499068936) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 14564139145) (lf 11543273516) (lf 14564139145) (lf 14564139145)) (node (lf 1548349) (lf 1008898686111711262) (lf 1548349) (lf 1548349)) (node (lf 8657838161) (lf 123159664394326) (lf 8657838161) (lf 8657838161)) (node (lf 141304291885280) (lf 9932767252) (lf 141304291885280) (lf 141304291885280)))) (node (node (node (lf 1409359877) (lf 3162439) (lf 9003074048749571244070) (lf 1409359877)) (node (lf 128104447402149) (lf 1135024762163740739) (lf 128104447402149) (lf 128104447402149)) (node (lf 1044953874296258696) (lf 123156577386560) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1080992019110232232) (lf 1130534358420930582) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 1155085) (lf 3383707) (lf 140750776959046) (lf 1155085)) (node (lf 855780147877691534) (lf 1080958478233501740) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 990910679573217428) (lf 7379517380278345973806) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 70926084186161) (lf 15570526312) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 46731190509573) (lf 810734798842003486) (lf 46731190509573) (lf 46731190509573)) (node (lf 135802102669491) (lf 8264916049926136627228) (lf 135802102669491) (lf 135802102669491)) (node (lf 1728667) (lf 963882476215304256) (lf 1728667) (lf 1728667)) (node (lf 2056427) (lf 134149546344456) (lf 2056427) (lf 2056427))) (node (node (lf 85837127663780156267462668) (lf 1144021519413788718) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 16980091037) (lf 7527082316872943042590) (lf 16980091037) (lf 16980091037)) (node (lf 1925349) (lf 10402881584) (lf 1925349) (lf 1925349)) (node (lf 3211529) (lf 91269531746326) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1543626759) (lf 3539285) (lf 15972810800) (lf 1543626759)) (node (lf 11745468587) (lf 1135039055815114819) (lf 11745468587) (lf 11745468587)) (node (lf 100344827939109294114947084) (lf 1135024765116842070) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104396091621) (lf 91269867372582) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 112711552835717) (lf 9664225344) (lf 135255500439656) (lf 112711552835717)) (node (lf 12148170899) (lf 954863186225037366) (lf 12148170899) (lf 12148170899)) (node (lf 122610110881991) (lf 117659421818926) (lf 122610110881991) (lf 122610110881991)) (node (lf 140753663541480) (lf 138001997496390) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 7822230220957683957892) (lf 10940039198) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 171527639580724) (lf 963856087936139292) (lf 171527639580724) (lf 171527639580724)) (node (lf 15101305037) (lf 1135030259721961536) (lf 15101305037) (lf 15101305037)) (node (lf 9335178535360133824700) (lf 127552744914956) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 4362330141) (lf 1135007172595253302) (lf 4362330141) (lf 4362330141)) (node (lf 12819226783) (lf 8265042151815214858270) (lf 12819226783) (lf 12819226783)) (node (lf 7852597349) (lf 747682759690207244) (lf 7852597349) (lf 7852597349)) (node (lf 3490077) (lf 9445795897723312766998) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13356032135) (lf 3490145) (lf 1099005860212703280) (lf 13356032135)) (node (lf 90673421184014633310388236) (lf 85771571167260) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 130855441318030) (lf 9297969755648862617644) (lf 130855441318030) (lf 130855441318030)) (node (lf 62129856929839) (lf 138001057775664) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 87420906365063) (lf 138548129792067) (lf 1099005860212703312) (lf 87420906365063)) (node (lf 93091568025198314593337380) (lf 13422952520) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 53332287332425) (lf 117659824472116) (lf 53332287332425) (lf 53332287332425)) (node (lf 139104664461525) (lf 138005219033168) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 118208171532435) (lf 810742495423397932) (lf 118208171532435) (lf 118208171532435)) (node (lf 1564861) (lf 117658213859356) (lf 1564861) (lf 1564861)) (node (lf 8523603999) (lf 139651399532616) (lf 8523603999) (lf 8523603999)) (node (lf 70927023841393) (lf 9529851918) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 99517413531813) (lf 548928) (lf 99517413531813) (lf 99517413531813)) (node (lf 1663171) (lf 123155906297886) (lf 1663171) (lf 1663171)) (node (lf 7449927751) (lf 10403037198) (lf 7449927751) (lf 7449927751)) (node (lf 3309863) (lf 7305739405685070168100) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1597573) (lf 3277113) (lf 1098969576328527910) (lf 1597573)) (node (lf 96218610196615) (lf 1135019267223158860) (lf 96218610196615) (lf 96218610196615)) (node (lf 57729259986953) (lf 11678318638) (lf 57729259986953) (lf 57729259986953)) (node (lf 1621353597059760200) (lf 1130494776001740822) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 13490069641) (lf 3277175) (lf 1107986671322398776) (lf 13490069641)) (node (lf 26941189316623) (lf 98967321968692) (lf 26941189316623) (lf 26941189316623)) (node (lf 1744981) (lf 8855446056262632734764) (lf 1744981) (lf 1744981)) (node (lf 9372026984762366017710) (lf 1130537659237564472) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 9731932296) (lf 1080953531236483100) (lf 9731932296) (lf 9731932296)) (node (lf 31339772796951) (lf 8855148809891132719132) (lf 31339772796951) (lf 31339772796951)) (node (lf 104576584825608356753915930) (lf 117659958689846) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1144050111280365782) (lf 7305658325498614562824) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 972878684649324680) (lf 819750800632234030) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 8389140541) (lf 774706001621647390) (lf 8389140541) (lf 8389140541)) (node (lf 1153045214564942040) (lf 139652339056726) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3162371) (lf 1098959680724140052) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2483200005) (lf 3342663) (lf 891813885987192880) (lf 2483200005)) (node (lf 101716168319113) (lf 15033720928) (lf 101716168319113) (lf 101716168319113)) (node (lf 1679563) (lf 918844286421270600) (lf 1679563) (lf 1679563)) (node (lf 15906726059) (lf 137999715532836) (lf 15906726059) (lf 15906726059))) (node (node (lf 95117487743115) (lf 3506559) (lf 15972810832) (lf 95117487743115)) (node (lf 1071961176664227982) (lf 819750799357165614) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1098999269854716052) (lf 100067235512366) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 62129454063665) (lf 15973179502) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14295408787) (lf 900806791725080606) (lf 14295408787) (lf 14295408787)) (node (lf 135801968418983) (lf 7822203199355556839452) (lf 135801968418983) (lf 135801968418983)) (node (lf 1810525) (lf 963886874261880896) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672658419772) (lf 1152996279988125704) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 990878240020267148) (lf 963869282075697204) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4362592303) (lf 7527091324072197799966) (lf 4362592303) (lf 4362592303)) (node (lf 1925351) (lf 137997836484616) (lf 1925351) (lf 1925351)) (node (lf 3326217) (lf 972859988790083606) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4764917767) (lf 3490135) (lf 972886377069330480) (lf 4764917767)) (node (lf 15772016811) (lf 16912769148) (lf 15772016811) (lf 15772016811)) (node (lf 120960038027404) (lf 1144037461929738336) (lf 120960038027404) (lf 120960038027404)) (node (lf 139104396091565) (lf 16845684774) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 7527046280383705464964) (lf 112159850332227) (lf 140753327095916) (lf 7527046280383705464964)) (node (lf 16308920467) (lf 109960827043904) (lf 16308920467) (lf 16308920467)) (node (lf 135804116164807) (lf 9371954891426951331886) (lf 135804116164807) (lf 135804116164807)) (node (lf 16443662547) (lf 1130533262130511942) (lf 16443662547) (lf 16443662547))) (node (node (lf 10256632915856606773254) (lf 1134993975838007326) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12416639145) (lf 1134992876326354972) (lf 12416639145) (lf 12416639145)) (node (lf 16980353237) (lf 1144046255204073536) (lf 16980353237) (lf 16980353237)) (node (lf 115457138711704186634616894) (lf 9003074034455920082956) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 158336117096476) (lf 112161125400640) (lf 158336117096476) (lf 158336117096476)) (node (lf 4362592313) (lf 7896125284738862252062) (lf 4362592313) (lf 4362592313)) (node (lf 7852564517) (lf 891797947766325260) (lf 7852564517) (lf 7852564517)) (node (lf 3522847) (lf 91270471270436) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1188989884648439812) (lf 3309923) (lf 1153051255569743920) (lf 1188989884648439812)) (node (lf 130303739125925) (lf 1008892088102420508) (lf 130303739125925) (lf 130303739125925)) (node (lf 53331750395977) (lf 918828887084367916) (lf 53331750395977) (lf 53331750395977)) (node (lf 140203907735787) (lf 138001997414448) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10671497359) (lf 139651064135806) (lf 1099008059235991632) (lf 10671497359)) (node (lf 134702322573477) (lf 1144026465202847820) (lf 134702322573477) (lf 134702322573477)) (node (lf 14564384981) (lf 9371954894725486215220) (lf 14564384981) (lf 14564384981)) (node (lf 1135041812513980628) (lf 1071984265065775208) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 118209782210711) (lf 94562496806956) (lf 118209782210711) (lf 118209782210711)) (node (lf 2056381) (lf 9371954881531346681884) (lf 2056381) (lf 2056381)) (node (lf 15101321375) (lf 123158993305676) (lf 15101321375) (lf 15101321375)) (node (lf 70927023743041) (lf 9530114062) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 125906229469349) (lf 138551552344128) (lf 125906229469349) (lf 125906229469349)) (node (lf 12027736542807803314182) (lf 9298239963929923944478) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 6912794663) (lf 137998239399950) (lf 6912794663) (lf 6912794663)) (node (lf 3457325) (lf 9076626836764408348708) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1597575) (lf 3473723) (lf 11140726822) (lf 1597575)) (node (lf 127005875364007) (lf 1008922871206674499) (lf 127005875364007) (lf 127005875364007)) (node (lf 57730333745161) (lf 12080971828) (lf 57730333745161) (lf 57730333745161)) (node (lf 132506789404841) (lf 16845553686) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1138699) (lf 3375485) (lf 9445831945212029468728) (lf 1138699)) (node (lf 34637770711055) (lf 116559508013140) (lf 34637770711055) (lf 34637770711055)) (node (lf 102762974726248130400632852) (lf 131952938975276) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129856946225) (lf 16845946950) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 12013707411) (lf 10469531676) (lf 12013707411) (lf 12013707411)) (node (lf 65424767508503) (lf 963862689703706652) (lf 65424767508503) (lf 65424767508503)) (node (lf 2056413) (lf 9298167919530025418806) (lf 2056413) (lf 2056413)) (node (lf 1144050110474928310) (lf 1152996279987863560) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 237595) (lf 1008901984982138926) (lf 237595) (lf 237595)) (node (lf 4094009373) (lf 8855211861385427648542) (lf 4094009373) (lf 4094009373)) (node (lf 140752589668568) (lf 138553498501216) (lf 140752589668568) (lf 140752589668568)) (node (lf 3293443) (lf 6125057705276382412822) (lf 3293443) (lf 3293443)))) (node (node (node (lf 10000375941) (lf 3457357) (lf 1071957873766367280) (lf 10000375941)) (node (lf 828755251310133384) (lf 1135030259721961539) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 15772246155) (lf 13423149128) (lf 15772246155) (lf 15772246155)) (node (lf 68727060930637) (lf 891802896575283236) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 86321394720901) (lf 89620802043934) (lf 127557845188696) (lf 86321394720901)) (node (lf 62126769446959) (lf 1080959577745129518) (lf 62126769446959) (lf 62126769446959)) (node (lf 65426915254295) (lf 11677466670) (lf 65426915254295) (lf 65426915254295)) (node (lf 111225898279994892218925104) (lf 16846323828) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 12147990677) (lf 954849988058832926) (lf 12147990677) (lf 12147990677)) (node (lf 9076653869361651925158) (lf 810733699129049116) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510321693) (lf 1144030862041055296) (lf 6510321693) (lf 6510321693)) (node (lf 141304224719085) (lf 90169349013516) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1302559) (lf 12080144436) (lf 1302559) (lf 1302559)) (node (lf 4228309023) (lf 918821190502973470) (lf 4228309023) (lf 4228309023)) (node (lf 1990891) (lf 85221278613512) (lf 1990891) (lf 1990891)) (node (lf 3244303) (lf 108861718052886) (lf 3244303) (lf 3244303)))) (node (node (node (lf 10134560903) (lf 3391835) (lf 129749620490288) (lf 10134560903)) (node (lf 26941055131685) (lf 17046683715) (lf 26941055131685) (lf 26941055131685)) (node (lf 129757137707148) (lf 17047027838) (lf 129757137707148) (lf 129757137707148)) (node (lf 139104127393965) (lf 137999850012710) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1171471) (lf 117657408553027) (lf 140753863966836) (lf 1171471)) (node (lf 31339638579221) (lf 131951059927104) (lf 31339638579221) (lf 31339638579221)) (node (lf 9076798002144061571222) (lf 100067638165556) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16309182643) (lf 118757658394704) (lf 16309182643) (lf 16309182643))) (node (node (lf 12282159251) (lf 95668787241006) (lf 12282159251) (lf 12282159251)) (node (lf 499755) (lf 8265060165114212745244) (lf 499755) (lf 499755)) (node (lf 16980353181) (lf 112163608428616) (lf 16980353181) (lf 16980353181)) (node (lf 141304358953151) (lf 6789140487533087719438) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 1368227) (lf 117653516083264) (lf 1368227) (lf 1368227)) (node (lf 70922862534705) (lf 9298077834343338311710) (lf 70922862534705) (lf 70922862534705)) (node (lf 16443613413) (lf 1062934733606715404) (lf 16443613413) (lf 16443613413)) (node (lf 3195173) (lf 9076545771971115532324) (lf 3195173) (lf 3195173)))) (node (node (node (lf 92918464454791) (lf 3228009) (lf 1153055653616320560) (lf 92918464454791)) (node (lf 130303739076749) (lf 819742003264143390) (lf 130303739076749) (lf 130303739076749)) (node (lf 1513262256791060552) (lf 1080958476085624876) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 16175194343) (lf 127553751547952) (lf 16175194343) (lf 16175194343))) (node (node (lf 11745222795) (lf 878296495806578716) (lf 1153055653616320592) (lf 11745222795)) (node (lf 134702591025317) (lf 1144031962760986710) (lf 134702591025317) (lf 134702591025317)) (node (lf 15101272277) (lf 918834384642506806) (lf 15101272277) (lf 15101272277)) (node (lf 1135041811574325428) (lf 1153051255569743899) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 12416376981) (lf 918828892922937388) (lf 12416376981) (lf 12416376981)) (node (lf 2056383) (lf 138548935098396) (lf 2056383) (lf 2056383)) (node (lf 2089183) (lf 139651667968076) (lf 2089183) (lf 2089183)) (node (lf 70926889394241) (lf 135249460641806) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 8412526040113757855906) (lf 13423108168) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 13490512007) (lf 783720904437121068) (lf 13490512007) (lf 13490512007)) (node (lf 15638257831) (lf 1098963530759962638) (lf 15638257831) (lf 15638257831)) (node (lf 3178801) (lf 127554355527716) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1335443) (lf 3375425) (lf 1071947978161913894) (lf 1335443)) (node (lf 8486322021408760414342) (lf 1135023662652096579) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 128107668906121) (lf 12215189558) (lf 128107668906121) (lf 128107668906121)) (node (lf 1080992019110461640) (lf 1130522263792844822) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 13624254603) (lf 3473789) (lf 129755660517446) (lf 13624254603)) (node (lf 91277957943850287122169870) (lf 783720902826508332) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 134704738771155) (lf 8264952088618760306734) (lf 134704738771155) (lf 134704738771155)) (node (lf 62129856716849) (lf 14496235547) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 7748434236364146507923) (lf 92369916772382) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93696104730989123407855638) (lf 1144006674798854172) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2056415) (lf 139650191573046) (lf 2056415) (lf 2056415)) (node (lf 1040507) (lf 118756383326216) (lf 1040507) (lf 1040507))) (node (node (lf 1269907) (lf 1080959575597277230) (lf 1269907) (lf 1269907)) (node (lf 12685058205) (lf 8264925058224903012382) (lf 12685058205) (lf 12685058205)) (node (lf 843843) (lf 139654083887216) (lf 843843) (lf 843843)) (node (lf 3514795) (lf 7305649325995941199894) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1006706695) (lf 3375445) (lf 655408) (lf 1006706695)) (node (lf 1044936279962468488) (lf 16107462768) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 59928820162573) (lf 1008922876038611028) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104396091627) (lf 1071946881670430756) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 112710479126669) (lf 94567664214060) (lf 135254426697816) (lf 112710479126669)) (node (lf 1369155863667154988) (lf 12080775220) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 103367511432038939215151126) (lf 9298059828740921819182) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 141303419347177) (lf 17180917787) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 14295670933) (lf 1008913529518686238) (lf 14295670933) (lf 14295670933)) (node (lf 9076653868811560468630) (lf 7822239228152575868956) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8389369933) (lf 1135024762163740736) (lf 8389369933) (lf 8389369933)) (node (lf 9445872513900345131228) (lf 101164465455116) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 999886538786652302) (lf 1080963977066709046) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 8523341855) (lf 1080950779504230430) (lf 8523341855) (lf 8523341855)) (node (lf 1990819) (lf 1130534357481406472) (lf 1990819) (lf 1990819)) (node (lf 3375389) (lf 134150485868566) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11208351879) (lf 3318163) (lf 140746078945328) (lf 11208351879)) (node (lf 59926672416781) (lf 1144052856904466556) (lf 59926672416781) (lf 59926672416781)) (node (lf 14966907023) (lf 8264925065921484406828) (lf 14966907023) (lf 14966907023)) (node (lf 9298240007368015970476) (lf 1071947981182058534) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1215997190170861574) (lf 131954482741360) (lf 1107994367903793222) (lf 1215997190170861574)) (node (lf 31339638464533) (lf 954873081829687368) (lf 31339638464533) (lf 31339638464533)) (node (lf 1777753) (lf 1008905279020466228) (lf 1777753) (lf 1777753)) (node (lf 68727329300565) (lf 138004547862608) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 14429708439) (lf 131952670957680) (lf 14429708439) (lf 14429708439)) (node (lf 516139) (lf 7896161312436369653788) (lf 516139) (lf 516139)) (node (lf 8523620447) (lf 8855446071655795523656) (lf 8523620447) (lf 8523620447)) (node (lf 9445881521099733975230) (lf 8560027918612425900046) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10773132750418740527108) (lf 131952334995520) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 581699) (lf 117658348077086) (lf 581699) (lf 581699)) (node (lf 7449944167) (lf 1130485979371716622) (lf 7449944167) (lf 7449944167)) (node (lf 3326245) (lf 972867685371478052) (lf 3326245) (lf 3326245)))) (node (node (node (lf 110512261111943) (lf 3162479) (lf 118759604551736) (lf 110512261111943)) (node (lf 1062944631225090188) (lf 963857191340261406) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5839167571) (lf 109962706092076) (lf 5839167571) (lf 5839167571)) (node (lf 16175194287) (lf 138005219033136) (lf 16175194287) (lf 16175194287))) (node (node (lf 11745353871) (lf 85766403784732) (lf 9445831962804215513176) (lf 11745353871)) (node (lf 6936804533563976614036) (lf 16912613500) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 778333) (lf 12214337590) (lf 778333) (lf 778333)) (node (lf 13798700558169410289718) (lf 1153059509691744372) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 14564139159) (lf 1008900880973979692) (lf 14564139159) (lf 14564139159)) (node (lf 1400987) (lf 783718704742776862) (lf 1400987) (lf 1400987)) (node (lf 6510338137) (lf 131955623329876) (lf 6510338137) (lf 6510338137)) (node (lf 141304358904033) (lf 7969732111551181389844) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 1368103) (lf 954875284275494988) (lf 1368103) (lf 1368103)) (node (lf 15503777927) (lf 918828893258481708) (lf 15503777927) (lf 15503777927)) (node (lf 16577781959) (lf 137998641790996) (lf 16577781959) (lf 16577781959)) (node (lf 3391797) (lf 8560262117887677497380) (lf 3391797) (lf 3391797)))))) (node (node (node (node (node (lf 1138821) (lf 3522871) (lf 9445795905419894161444) (lf 1138821)) (node (lf 10847144912192639614982) (lf 13691543628) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 44535120453641) (lf 819750800967778350) (lf 44535120453641) (lf 44535120453641)) (node (lf 13282160193960349040712) (lf 1071941933398343700) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 13490004101) (lf 3457393) (lf 140749837434936) (lf 13490004101)) (node (lf 26941189349415) (lf 1144001176435408926) (lf 26941189349415) (lf 26941189349415)) (node (lf 14430134419) (lf 112161729380396) (lf 14430134419) (lf 14430134419)) (node (lf 140203773452463) (lf 1130522266074546232) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 79724123619464) (lf 963856087936163868) (lf 9445831973799331790956) (lf 79724123619464)) (node (lf 9002857885867424645268) (lf 6641539521041959993372) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 778315) (lf 116560447045686) (lf 778315) (lf 778315)) (node (lf 140204310323383) (lf 7305586267904576503816) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 101165137297544) (lf 1135001675037114412) (lf 101165137297544) (lf 101165137297544)) (node (lf 4362575925) (lf 11275583518) (lf 4362575925) (lf 4362575925)) (node (lf 106390194929471084095537232) (lf 9298167937122211463254) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 1157564759124345056) (lf 127553281785876) (lf 1157564759124345056) (lf 1157564759124345056)))) (node (node (node (lf 2483101701) (lf 3227975) (lf 9445795906519405789222) (lf 2483101701)) (node (lf 101716168335497) (lf 1144031961552699459) (lf 101716168335497) (lf 101716168335497)) (node (lf 127557845983368) (lf 131952670539840) (lf 127557845983368) (lf 127557845983368)) (node (lf 1080992018976014504) (lf 1130538756467507222) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 42334217805837) (lf 3408255) (lf 14496235600) (lf 42334217805837)) (node (lf 1071961176664260774) (lf 11543904300) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9003002018649834406036) (lf 7896026214343152943150) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 62129722499121) (lf 16846225512) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 46732801187861) (lf 89620801388574) (lf 46732801187861) (lf 46732801187861)) (node (lf 135802505339063) (lf 8855211860285916020764) (lf 135802505339063) (lf 135802505339063)) (node (lf 2056395) (lf 1008918473160097856) (lf 2056395) (lf 2056395)) (node (lf 2072701) (lf 135249057988616) (lf 2072701) (lf 2072701))) (node (node (lf 103914386137229) (lf 98966985769012) (lf 103914386137229) (lf 103914386137229)) (node (lf 1135011022027194524) (lf 8855247890182446678046) (lf 1135011022027194524) (lf 1135011022027194524)) (node (lf 1990885) (lf 698134917183275016) (lf 1990885) (lf 1990885)) (node (lf 3227913) (lf 7305658333195195957270) (lf 3227913) (lf 3227913)))) (node (node (node (lf 2617368583) (lf 3359063) (lf 16375513136) (lf 2617368583)) (node (lf 11611234443) (lf 1135039060579942512) (lf 11611234443) (lf 11611234443)) (node (lf 12249124504285601153036) (lf 1080987067146436704) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 132507057823949) (lf 137999849750566) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 112711552966797) (lf 13087408192) (lf 140753058660456) (lf 112711552966797)) (node (lf 16308936883) (lf 12214992950) (lf 16308936883) (lf 16308936883)) (node (lf 135804250415303) (lf 8855446057362144362542) (lf 135804250415303) (lf 135804250415303)) (node (lf 140753663525096) (lf 1130522267014070342) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 1237015) (lf 10603749406) (lf 1237015) (lf 1237015)) (node (lf 171528109367350) (lf 1008892084880932892) (lf 171528109367350) (lf 171528109367350)) (node (lf 16980386013) (lf 1144037459110920256) (lf 16980386013) (lf 16980386013)) (node (lf 2089087) (lf 129751768203276) (lf 2089087) (lf 2089087))) (node (node (lf 6509813789) (lf 1135007169977540662) (lf 6509813789) (lf 6509813789)) (node (lf 17114325167) (lf 8855337962174994251806) (lf 17114325167) (lf 17114325167)) (node (lf 7047258149) (lf 828747552983023628) (lf 7047258149) (lf 7047258149)) (node (lf 3522845) (lf 9076897045045469675542) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1122313) (lf 3514795) (lf 1153049056546455600) (lf 1122313)) (node (lf 90673421238059478307651596) (lf 900805697045331996) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 130856783528078) (lf 819749694476828716) (lf 130856783528078) (lf 130856783528078)) (node (lf 69826572574767) (lf 1269808) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 96216999387271) (lf 138551552508028) (lf 1108013059601662032) (lf 96216999387271)) (node (lf 93091568025198314593337364) (lf 1080976070419546188) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1549291054346977352) (lf 8855446060660679245876) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 139104664461493) (lf 140747891277904) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 118209782145171) (lf 878300894926897196) (lf 118209782145171) (lf 118209782145171)) (node (lf 1548467) (lf 8855446047466539712540) (lf 1548467) (lf 1548467)) (node (lf 15101321431) (lf 116561923440716) (lf 15101321431) (lf 15101321431)) (node (lf 70927023841377) (lf 78070694674446) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 95119098552453) (lf 1597504) (lf 95119098552453) (lf 95119098552453)) (node (lf 1728707) (lf 9298167906335885885470) (lf 1728707) (lf 1728707)) (node (lf 7449927719) (lf 9530466318) (lf 7449927719) (lf 7449927719)) (node (lf 3326247) (lf 7969822192339821985828) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1138823) (lf 3359035) (lf 1153012772662280230) (lf 1138823)) (node (lf 127005338443943) (lf 1135019264605519939) (lf 127005338443943) (lf 127005338443943)) (node (lf 57730333810761) (lf 98967321313332) (lf 57730333810761) (lf 57730333810761)) (node (lf 1621357445551800392) (lf 137998776008726) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 110512261177481) (lf 3449251) (lf 1153022668267192376) (lf 110512261177481)) (node (lf 61026184060967) (lf 100066833596470) (lf 61026184060967) (lf 61026184060967)) (node (lf 64327403610133) (lf 123156845821996) (lf 64327403610133) (lf 64327403610133)) (node (lf 1974385) (lf 1130538758749208632) (lf 1974385) (lf 1974385))) (node (node (lf 1204243) (lf 1080949679992627228) (lf 1204243) (lf 1204243)) (node (lf 65424767508531) (lf 86871887822876) (lf 65424767508531) (lf 65424767508531)) (node (lf 1827037) (lf 9371909859828724056118) (lf 1827037) (lf 1827037)) (node (lf 1144050111280365750) (lf 828737101985349640) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 118759605059720) (lf 95668450885678) (lf 118759605059720) (lf 118759605059720)) (node (lf 4094074925) (lf 7527046288075924013086) (lf 4094074925) (lf 4094074925)) (node (lf 123709958095064) (lf 131956428636256) (lf 123709958095064) (lf 123709958095064)) (node (lf 3187075) (lf 1153002877057892372) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9463472261) (lf 3375437) (lf 101160438923312) (lf 9463472261)) (node (lf 128105521160357) (lf 15033172035) (lf 128105521160357) (lf 128105521160357)) (node (lf 13758980235) (lf 954873083440300104) (lf 13758980235) (lf 13758980235)) (node (lf 9224444023324234301610) (lf 1130504672546062372) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 112709673787531) (lf 3539327) (lf 16375513168) (lf 112709673787531)) (node (lf 8781505959233624260750) (lf 95667175817262) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1761367) (lf 954858784151830574) (lf 1761367) (lf 1761367)) (node (lf 70926083956785) (lf 16846274670) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 99516339626131) (lf 900827138461597726) (lf 99516339626131) (lf 99516339626131)) (node (lf 135802505322663) (lf 8264925057125391384604) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510321749) (lf 1080980466318344256) (lf 6510321749) (lf 6510321749)) (node (lf 114852675792889672658288700) (lf 9003074032256896827400) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 990895282651873428) (lf 1008905279020490804) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4362592287) (lf 8264961087021922041886) (lf 4362592287) (lf 4362592287)) (node (lf 1990887) (lf 10402988040) (lf 1990887) (lf 1990887)) (node (lf 3195149) (lf 1044917583901753366) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4765048839) (lf 3539287) (lf 1044943972181000240) (lf 4765048839)) (node (lf 15771984011) (lf 16912449603) (lf 15771984011) (lf 15771984011)) (node (lf 129756131049612) (lf 16107503728) (lf 129756131049612) (lf 129756131049612)) (node (lf 132507057627309) (lf 891803996086911014) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 7527046286980976582794) (lf 112163273441356) (lf 134156391448686) (lf 7527046286980976582794)) (node (lf 8929043885775664726162) (lf 112159850332224) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 135804116066455) (lf 131953073193006) (lf 135804116066455) (lf 135804116066455)) (node (lf 16443662515) (lf 1071965573368102982) (lf 16443662515) (lf 16443662515))) (node (node (lf 10256777044238822162438) (lf 1144003926154002462) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12416622761) (lf 1144000075715313692) (lf 12416622761) (lf 12416622761)) (node (lf 14832803997) (lf 16912449600) (lf 14832803997) (lf 14832803997)) (node (lf 115457138711704186097745982) (lf 6051207674188580175886) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 303139) (lf 112155286855744) (lf 303139) (lf 303139)) (node (lf 35738222010417) (lf 8265060166213724373022) (lf 35738222010417) (lf 35738222010417)) (node (lf 15906709733) (lf 85221547048972) (lf 15906709733) (lf 15906709733)) (node (lf 3244321) (lf 7305658340891777351716) (lf 3244321) (lf 3244321)))) (node (node (node (lf 145140366778374) (lf 3342691) (lf 1099009158747635760) (lf 145140366778374)) (node (lf 130303739125901) (lf 10470162460) (lf 130303739125901) (lf 130303739125901)) (node (lf 62127843418185) (lf 954857684640202796) (lf 62127843418185) (lf 62127843418185)) (node (lf 16175194347) (lf 10402529328) (lf 16175194347) (lf 16175194347))) (node (node (lf 11745239183) (lf 878288799225069596) (lf 1153051255569743952) (lf 11745239183)) (node (lf 134702322573461) (lf 14228258900) (lf 134702322573461) (lf 134702322573461)) (node (lf 123709622509769) (lf 131953475846196) (lf 123709622509769) (lf 123709622509769)) (node (lf 1135041812513980596) (lf 1130534363923857512) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 118209782145159) (lf 107213926957100) (lf 118209782145159) (lf 118209782145159)) (node (lf 1564851) (lf 131951865233436) (lf 1564851) (lf 1564851)) (node (lf 1827031) (lf 9298167931624653324364) (lf 1827031) (lf 1827031)) (node (lf 70927023611969) (lf 127552879132686) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 99517413499013) (lf 139648916504640) (lf 99517413499013) (lf 99517413499013)) (node (lf 98531217821732469624815622) (lf 138549069316126) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040927463) (lf 1044920335231418382) (lf 16040927463) (lf 16040927463)) (node (lf 3506477) (lf 108862657576996) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 1204363) (lf 3506491) (lf 118758396592166) (lf 1204363)) (node (lf 6715398561535624495238) (lf 1080980466318344259) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 128107668906183) (lf 100066832941110) (lf 128107668906183) (lf 128107668906183)) (node (lf 132506789388457) (lf 1130512368188047382) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1006739467) (lf 3391869) (lf 13288210502) (lf 1006739467)) (node (lf 61026049777679) (lf 131952670802032) (lf 61026049777679) (lf 61026049777679)) (node (lf 12544308436063486623764) (lf 138550008840236) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 62129856913489) (lf 655387) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14161191059) (lf 13087506460) (lf 14161191059) (lf 14161191059)) (node (lf 65424633258023) (lf 1008898685977493532) (lf 65424633258023) (lf 65424633258023)) (node (lf 1810587) (lf 9371954895824997842998) (lf 1810587) (lf 1810587)) (node (lf 9372058511608756486326) (lf 101164197019656) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 253979) (lf 1008901980485607470) (lf 253979) (lf 253979)) (node (lf 8389107757) (lf 94568603549726) (lf 8389107757) (lf 8389107757)) (node (lf 140752589652184) (lf 139653010145376) (lf 140752589652184) (lf 140752589652184)) (node (lf 3350935) (lf 738672805482364950) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074117765) (lf 3490125) (lf 1098979471933243440) (lf 11074117765)) (node (lf 1044936279962468516) (lf 1135030264486920288) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1679437) (lf 1135017068535447624) (lf 1679437) (lf 1679437)) (node (lf 68727060930605) (lf 1130512369127571492) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 95117487743109) (lf 86871082819614) (lf 129756868477016) (lf 95117487743109)) (node (lf 62126769446957) (lf 11678122030) (lf 62126769446957) (lf 62126769446957)) (node (lf 65426780905495) (lf 1144009971319963694) (lf 65426780905495) (lf 65426780905495)) (node (lf 132507192107241) (lf 16509747227) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14295474325) (lf 963857187447791646) (lf 14295474325) (lf 14295474325)) (node (lf 9076653869361651925142) (lf 7822230220953321111580) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6241820749) (lf 1008923970718318656) (lf 6241820749) (lf 6241820749)) (node (lf 141304224719037) (lf 7969732107153134878732) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 2080563215) (lf 1144013269854871604) (lf 2080563215) (lf 2080563215)) (node (lf 8523341879) (lf 954849988058808350) (lf 8523341879) (lf 8523341879)) (node (lf 1925315) (lf 137997836746760) (lf 1925315) (lf 1925315)) (node (lf 3260687) (lf 10066984982) (lf 3260687) (lf 3260687)))) (node (node (node (lf 11208302727) (lf 3440987) (lf 130849266335792) (lf 11208302727)) (node (lf 24741897609229) (lf 17047249022) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040681671) (lf 1144052855092527228) (lf 16040681671) (lf 16040681671)) (node (lf 9298240007368016167116) (lf 1130522264866586662) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 9961448981879698046982) (lf 117660831580246) (lf 140753998184566) (lf 9961448981879698046982)) (node (lf 64325255864371) (lf 1179712) (lf 64325255864371) (lf 64325255864371)) (node (lf 9076770979996205891734) (lf 918833285130879028) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 9224480056519836713138) (lf 138003205521488) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14429642899) (lf 11275624512) (lf 14429642899) (lf 14429642899)) (node (lf 499739) (lf 8855355975473992138780) (lf 499739) (lf 499739)) (node (lf 9298167940976408625308) (lf 116561655005256) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 141304358887647) (lf 90169483231246) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1400995) (lf 123156241842240) (lf 1400995) (lf 1400995)) (node (lf 8657575993) (lf 9371864810638310735902) (lf 8657575993) (lf 8657575993)) (node (lf 15906676901) (lf 1071941932861472780) (lf 15906676901) (lf 15906676901)) (node (lf 3227941) (lf 828752495148138532) (lf 3227941) (lf 3227941)))) (node (node (node (lf 110510650499207) (lf 3260777) (lf 1153056753127964720) (lf 110510650499207)) (node (lf 130304812884109) (lf 86871082795038) (lf 130304812884109) (lf 130304812884109)) (node (lf 1513271052884082760) (lf 11543248940) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 132507192058031) (lf 138004279394352) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 96217938911367) (lf 783715955829489692) (lf 1153056753127964752) (lf 96217938911367)) (node (lf 134702591025301) (lf 15033565280) (lf 134702591025301) (lf 134702591025301)) (node (lf 14564368585) (lf 954863182198341686) (lf 14564368585) (lf 14564368585)) (node (lf 2023543) (lf 1153051255569866860) (lf 2023543) (lf 2023543))) (node (node (lf 14563860629) (lf 918841537910636588) (lf 14563860629) (lf 14563860629)) (node (lf 1466539) (lf 139648446742556) (lf 1466539) (lf 1466539)) (node (lf 1826975) (lf 117661971955796) (lf 1826975) (lf 1826975)) (node (lf 70926084087873) (lf 891790796914212878) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 8412490009117514285188) (lf 13422362691) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 118210990497927) (lf 810742502201393196) (lf 118210990497927) (lf 118210990497927)) (node (lf 16577847527) (lf 1107970730014720014) (lf 16577847527) (lf 16577847527)) (node (lf 3211569) (lf 134151425392676) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 7158066364012550996100) (lf 3408193) (lf 1098969576328790054) (lf 7158066364012550996100)) (node (lf 8486322024707295297670) (lf 1144030862041055299) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 127557845983430) (lf 109962437656640) (lf 127557845983430) (lf 127557845983430)) (node (lf 1080992019110461608) (lf 1044920335768289302) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 11476787339) (lf 3506557) (lf 130855172161606) (lf 11476787339)) (node (lf 96218744414351) (lf 94567664189484) (lf 96218744414351) (lf 96218744414351)) (node (lf 119311307530389) (lf 8855247898978539700270) (lf 119311307530389) (lf 119311307530389)) (node (lf 62129722695761) (lf 14496784472) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1220629) (lf 774706001822973982) (lf 1220629) (lf 1220629)) (node (lf 93696104703966975552176150) (lf 774704902110019612) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1826971) (lf 963880277192015936) (lf 1826971) (lf 1826971)) (node (lf 2072827) (lf 127552476479496) (lf 2072827) (lf 2072827))) (node (node (lf 1269899) (lf 11678277678) (lf 1269899) (lf 1269899)) (node (lf 16980091061) (lf 8855220868584682405918) (lf 16980091061) (lf 16980091061)) (node (lf 843811) (lf 9372081028500401651824) (lf 843811) (lf 843811)) (node (lf 3547567) (lf 7969732112650693017622) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1543577607) (lf 3391829) (lf 14496235568) (lf 1543577607)) (node (lf 1044936279962452104) (lf 16107044931) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 12249124504285802504266) (lf 14228455508) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 132507057873101) (lf 1130534359360454692) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 112711552868493) (lf 95668451541038) (lf 140751984918616) (lf 112711552868493)) (node (lf 1466419) (lf 1144013271063314484) (lf 1466419) (lf 1466419)) (node (lf 103367511432038389123694614) (lf 112161863598126) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1153054011731837160) (lf 17181139072) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 99516339626117) (lf 1080953531370700830) (lf 99516339626117) (lf 99516339626117)) (node (lf 1515577) (lf 100066027552796) (lf 1515577) (lf 1515577)) (node (lf 6241755165) (lf 1144031961552699456) (lf 6241755165) (lf 6241755165)) (node (lf 9445872513900345131196) (lf 108861046964236) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 999903581552459926) (lf 12215148598) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12819292335) (lf 10603724830) (lf 12819292335) (lf 12819292335)) (node (lf 8929278100447367282850) (lf 1130538755527983112) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3391773) (lf 891795194960723990) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13355835527) (lf 3375457) (lf 1108004263508508720) (lf 13355835527)) (node (lf 59926403915789) (lf 711654512695427100) (lf 59926403915789) (lf 59926403915789)) (node (lf 16040648847) (lf 95669054717996) (lf 16040648847) (lf 16040648847)) (node (lf 9298226494919463764140) (lf 1130534359494672422) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 87420906365067) (lf 1335440) (lf 1108004263508508752) (lf 87420906365067)) (node (lf 64325255864357) (lf 963880281084444744) (lf 64325255864357) (lf 64325255864357)) (node (lf 53332287348821) (lf 12080119860) (lf 53332287348821) (lf 53332287348821)) (node (lf 68727329169461) (lf 130852286480464) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12282159239) (lf 1376419) (lf 12282159239) (lf 12282159239)) (node (lf 516123) (lf 116558702215196) (lf 516123) (lf 516123)) (node (lf 6510338079) (lf 123158724870216) (lf 6510338079) (lf 6510338079)) (node (lf 9445881521099197104318) (lf 8781388847497343172622) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 10773348927599370608674) (lf 131954482479168) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 614467) (lf 9298122870339612098590) (lf 614467) (lf 614467)) (node (lf 7986815079) (lf 738675560569667598) (lf 7986815079) (lf 7986815079)) (node (lf 3162407) (lf 1044925280483147812) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9731907717) (lf 3244399) (lf 127555697705016) (lf 9731907717)) (node (lf 1062952877763674252) (lf 1008893187614048286) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 14430150867) (lf 9298059827641410191404) (lf 14430150867) (lf 14430150867)) (node (lf 17114718443) (lf 12349300792) (lf 17114718443) (lf 17114718443))) (node (node (lf 6420178585566483398790) (lf 107212853215260) (lf 8781713156148537688168) (lf 6420178585566483398790)) (node (lf 9002857885867424759972) (lf 17046831230) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 761939) (lf 1135007169977516086) (lf 761939) (lf 761939)) (node (lf 140204310421719) (lf 76974940848136) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 12416360585) (lf 1080958479508570156) (lf 12416360585) (lf 12416360585)) (node (lf 2056363) (lf 819747501761806366) (lf 2056363) (lf 2056363)) (node (lf 70925010280529) (lf 138552693194836) (lf 70925010280529) (lf 70925010280529)) (node (lf 141304224686305) (lf 1153002877057630228) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 30239724199943) (lf 963882476215304259) (lf 30239724199943) (lf 30239724199943)) (node (lf 8486466154191170060422) (lf 963864889532268588) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577781927) (lf 1130504671472320532) (lf 16577781927) (lf 16577781927)) (node (lf 3424565) (lf 8781623046772594769956) (lf 3424565) (lf 3424565)))))))
set_option maxRecDepth 524288 in
private def p30467 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x48862f983e3082e488292dc5b10b66007a91fd23f1055462e1f185f1082e462a92cc5e507d9495e0b1818e865f1b3c1c1432d865a0cbc1c151e38b32479210ec1d5043901c600b80d080df17ac8f1400180de0004038432b865608721a3c3d3068d49562f691e4a4a7136432b52518d961cd4376524f81de042a926c45f0215492e0d381448cd31a54334524987a60d0a923c1d10bda081a8c8c5f52321474e0e8831123a601ba922c28d040947c63a985ed03a20f748f887110b6a12bc34683ef050a20ac91f8204a487206c41691dea4830f24183c579037d05360e88311029a0c1c103523f90ba1f9291cc82b2472181a91ec51b089548ee2da868ca473217443c5237851e081291ac65909b316d437644d789ae146426c5233847e30d2918c4ed08fe13523f1c3190fc548be42e87aa867717f402c83fe86730ce41b7833aa45b00bc0809200a457174431151a3839e468a914c6ed058e19723f1c1d10fc5489e0e88313040e471c30752258fc21ed644587b4a44716ec2d7922189920ffa3f1c5e30096081a183c7e311021eea181c30706ce0c0a90fc5430ace163a8afc06522bd487609b854f094d486e2b48592a2d715d433c875a98cb0f1c8b546f5871a0e1c1c48c648de310b423146618dbe2d7a32ec6f50b4e1bc22d2c6610b4a197290cc5470efe164a90bc89d0fdb22243f6521588d2118405080fea427178430652118c561a32907c0990191483636586ee864f03cc00f4325864e0c941c1520b8cc61182904c3bf0665481e2de801ea3ff14742315123853a1c74891487b903621ea3f5d1ff0fd5481604c80fea40715bc29552018132033238ac7210e3e1e12388c7110b5e1c52829d05520ae1a4482951ff9132229a8a0c19b228214aa8fec1d5043f17fc10f51fb8a8a46922cbc50f0a2611822cac5970a1e16528fcc549234947de457881986c6208c40c51f5863a47ce4548805911e20128f8c5f70ea61c3a8f7c6790f0907061e281c0836306640d851ed8ada163a8f5c099019547a60cf81990195479e0eb8247003d20961f6882500dd479602191c4a3c70c4c10351e181d2042a8efc5ed07db0f741f651dd87ba013c1f751db85860e0a8ecc36b06fa09e28ebc1d50bf616fa8eac1d1063201a48e9c20723a344943d144c38232130c24551cf8ad2118a8cfc053233d473603587d58faa224c3d251cb90ea1fe644587f8a39308148e3d12510e11fd644887f4907346c441c51c587ba0fb48e1c06b104b209444887a29d1b104c2028db29c133a3416e8e08a383014c23151bf892246f644d8841911e21028ddc68b01fe118a8dcc5bf0e461b4429551b78bde187a8dac3ad07b546ce1c6872ca363224441251af8a2e14a422641e1839e0782396c71b0e5946b602991ab80b2118a395c71b0e5546a638d83930e59469e2f7861c8d9b1c8c36651a58ad2163a366c6cd0a55468e16e85c7005a078a8d0c3450fbe2244404519f848a027c07f40d38dd21d02067c57907921d7a003c0cf000e034a893c3c1224d46762a5844ca3371c842b887090eb91b8637286e10b7d11261cb863b0e6106fe0cd81be8887110c2808448a33314bc27285868d6714f431a86b2a32f465c6a38d410eca35128cbd1971b261da46c851978eda1dcc6cc47438aa21d0a8cac4310e4a15d433f875f06e218ba3c9c71f0e821d0c36585d50b7d1e4600187930f21464e1e38760a323075419482290439463e34c85dd0c1d46362e381e0a317131c1ff51898ba2187a8c3c2cb07051d863908760901b22044064df38a9614aa43ec89110f937c66f98df10a554616439918391261f523eec6cb0e251e5e3cb87dc8147067c0514851910221428c0c54522ff10b4226517d83ce007a8bdc01702e145e6390821f0bf617fc3b051778bfe08728bac1d5043d44562a4911482830e840d74131828204c400f5173825a04ec00f5171848a0aaa0d7c54f035d45be2a584a4a2db1a2c23341c18aee066c07e81c0a2d71c842ba868b0ebd45a60ea8601043d459e2a781370959459636586ec90071514226479f8f3e200a8b1c547073e458638f8742a2bf180410e4847914a211a8aec8990fd5213642388a51129212e433884c8f331e6442551598332456288bc553222d456e0ae818ea2b315541d281b0a2af18ac32c51558ffe223c44d5153848a0a9a8a8c5f10c39221e2e886ef0b5e1872313c5a30e1d189631285a30c4d1e6e3cd8886a2730e5489c514f91462252157c377055d453606181b0a297075c0ec8382a293091413f514781aa0aba894c71b225144b61d5912c8f7f22643df5145a2660f6a8a1c1e5073609e263fc38d071231fa8a0c119037d1ff644c87fca27f0f941f3852aa27b11f425e511da23a1ad289dc63704cd44e62a086370e6144de1619135848a0e6c1c15133912e207a898c39d225f04d4887512d85820c72895c34d031d44a62a0872ea24f066c0ad81bea24b22443ef486b915e0f6c410c79f10411e3e3c7886b0b41448e3a788ab0fe722243f947f1914a1fc2890c113003d447e0cd81c08d671acc398911d910a225e44c88968f9322943e448a3914a228a88dc39b04f544662d08871112221aa88bc199018e44561d081b08f3b1e743e25113954e029c57441af833204dc0d751118b6a16b40cd81bf02ba056c389510f833206ba886c43108c1) (ReplayFast.packedGroup 6 0x1547f8887f114a3f5c0bd817911323f9c7f28581080635642588fed0662400c7e54fd780aa21fc45287b51fe208ac1198fcb1eaa3f5c7f280472342100c0bd8fe6a50710cc233487f82f621fa922c04725153fae2f182049fd317e41ff487f8f6a3fc47f5887f02f23d547f38fe91fca3f5c0248581244f178435683ed107320e423d52258b022b827f5c7b500aa3fc41ff91370bf205e47f540dd808e0a34102922501b93fae7f58f551fce3fa47e5840f008e222c7eb51f1a44a08028eac4051fe93f769588f5b1fba46847e8482d905a477a800c5c50c213ff628c852108c53fee055801e9ff30a349324fd38ada447a618c549035921fe7fd8ff9080a3ff23dac0551fe221fc0bd8fd303aa0cc489b8465113217ec10d821d050a05548a68c311eb63fe480080490bd20fb441387b501b602544ad801e9fa73fc47e98899229a30c47ad8fd11ff23f748e4c0492343477c2f6828d105b20b43f3820498631604618518d8d761892801d1df104e20ec23d868f0c493f4e7f883ff250222942ed85f91fa6166c2c0840f18623f7e8d285690cd53f4e7ef8f5d1fa6400c1e9828d008e1a7493251798bf6086a8a6cff308063fba89dc543243544e62b486f0a25b15dc1e4911e911f1a5c447459b9eb63ff47e89001008e166c0374fff8aee447a43fc05502f6022c7f98ff1067e160443f9139046d21fe7f885812259166e2f180470fca20ac2cd8ff9080a0fb22cdd12510e21f8443f85e307fe17e42cd8ffea27344dc44c8ae11ff7103c2018ffaa26f18041ff512d914a226457b48a58be60ffa44cd1a50ad244da2cdc697052e166a449c5f723e11b3689f86cc912300fc8ea414d8bc60532447c5e3244d1ace38d86b2911b170c941488b8bc64722444c1d522f122061cb913a90df00f4945486d80824682433c041248921960e7918c88931c6c22440d38e3e034a42ec55322991cce38d873283bf073c0ef41dd839e07720f1c1cf03c506960ca81a490b70d0489641b9832e06e2104c1d1041108060e8820087df0f741f7420583a20812101c1d104051d2e38e874a8ea31c743a8474d8e3a1d32411c71b22711cbe38d872e87e30f741f847318e361cc23a7c71d0e9d201e41188068f9b208c3e647c790461f1a409c867102521664338864906f219c41b479590ba1e52415c85d105520d6444883480a3223c02847ff911e1ffa408c89910211e3644c878c906322644184815914a205242bc88111191f4644087d09077222c41d47cf91161f3a3d7c8930f5d000e44880028b4321bc2d0485590da1682286c8570a19214e42c850c902b214c286481390b61432408c8550a190d8e40983628f4320541b1478d90220d8a028c7a100a1000e3c680028f2b1e5400152358e6a175491a52b58b6a1962935c19924d549660249258a56715248f6521f89d2487a911c0632445491e027924686770f8c19d44c387ce130a8b5c72122d5477e02791de8e871c7c3a151158332445208ec19d02391b5e39186d684a3075c128475b8e421d6a3aec7210eb91d7e390875e8437075410d421983aa08620d5c199035506b60cc81ac836706640d941fb83a607ea0fcc1d303f107d60e981f483ef074c0fb421783aa085a317c7250c5d1d0638f87408e7f1c7c39f473d8e3e1cf21ffc3e307fd0b3e0ec82ce89170f9c24541f383a607ca0dec19b0379070e0cd81c28377066c0dd47458e3e1d12894c39922510cc60308330a50b15d494252818bfa4a028c8c0612321466e1e1919a819f1c84067516980ca45a2958c049009e3d42957c37706e20cd2956c1a314dd4aae0a9801e8f77089c8af428385de0e0a13ec27d06d20a0a335c51308cd05460a887bb11021edc06c459b8cd6166c30452a9836e2f22953c0ef02114a9620c83e3098e0cea951c62b0cad4a8628791378a26118a40bc3bf226d1f163e2836310ce205a40dc057044e0caa3f3c81b0fcd47260e8918f051e472294fc42d08a14a4e2fb9292a38f471c305529d8c5644328bbc1a316310cc60ea833122ed309e3508c26a537148426d5299885a1182195c1d5065520fe44c883ea51b0f7494647ab90ba1eac00046cd8d9a14ac08c848aa52f045c29552958b8a1832103c1d1040d49860e885e324c14a4e3a9870c843f01840ea8331043d49462ea9250a52317841f6515f83aa457a036c02500d94a3e07a801ea51b12cc1f7523783a248da8afc32922bd4a2e2f19244a5130274295432b8bfe0caa43dc7291b351eb63d6887b0c154a1e43d87aca50b1a2c8c952838d42182a910c0632441117622e852aa5030f8c03184cf07fd468617091a088d310b4295446588ca146c23451a18626468403747b191221ec243fc88b10fd1f7e3ef88910f4601a293fc7f5057149f62f6804f03a20a3c93e526583a2499293ec629040a220e33587e71036220a404c77d0ad6164a1a3c7df112220241a3527b87a60aea93cc7291a9d203e452880f06c549de3dd88810f5149160e89244a4eb15a42c652738d961c32938c5cf0c561adc32d5243809e490c92344ad83aa457a254c4a90a2212b2921d2430fcd46de2e886bb236d49be1f6926d81b61ed4413526b8a9e06b2934c5210a361342933c1b71505499610282bb0feb1fd43ef5263811a2a623dcc8910f7149861888206a4bf10b4233406f83a201ba92ec111029d)) (q (ReplayFast.packedGroup 6 0x183214ac5b50de50a4e2e380270bc600f43d287a32306449443281e310de3fac10382c1071e0a4c14a9263901e1fa41335261806e07da925c2dd03b948e62e682e300d248de3ea81e29faf00e47eb5225844a07e2367c6cf059d480e1ea8348a3ab00d492548178436205c10e51cb80c20ca410e51c58072176417d81f895e31ab43074ae395c60fcc57851a1909212e28c2c5c700553d5e035922f1ead400e3fc82b89feb17842068027098b171c2624fed8d1e183a3d6c023007a01aa110c22122bd13163d6806a89831314260852a8f571eac43c43ed8bba0fb27f2c83510a53f8e12c82b888bb116422e4fdd8bce48da7edc129003d3f5e11785d31fab0bcc0fc4fcf85be3f3a7e8c5d10c393f3e2e681e29f9b0b0c19b4fcba3a208127d0c5f3082e188a7cfc60104353e762f28043004647127cdc83b08ed00ae015825903c13e660258311040d3e5e420850c9f2b17640fc4f7ba30a183a7b0c2b91ebf472c3074f5d8a1e13527adc39b22913d660ab811c950f460c5434f5790f2183a7aac47f24053d4e28c858e9ea3022c61a4f358bde3cd21a3c04b24c20c441a34f4f806609f26aec37104fd115609a839d0aa6443a227c44f0a2611526acc60101de086a60fc2a30bf645d25e3c2a322f12f1624486d302392f0e026928c97070e0c137c26f0c5a026a570c7ed0f412b7e0249259052249b242bc2c305f91bf62ff821a8c0f181c37e885710ed2b7612685be958714642908466950f21cc3034a798a3e14a42314a758b5a195a04dc09b04a1209e2f785cf0d6e187a014c029104e498a533c5cf0c3d24be2388af891270f0c1c1488f8a8e1cf2414c3690361209e04880288f6f1b4494943ed87da1a5c91c47b5a362477a3d9c207247e0fba2cdc365067911ee28d8592866317c431140298f6a20a40c280290662022c7aa8adf1ea50cc63da8ae4805320a40c287b70f6a00a4017833108f61ecc0458073104e29d453381b70b35209e60f8fe48f671ecc447818514ce3e747f28fcf036e0c4453c8a87158511ee0c28181005e11ec02b88270116224c7f881b7125d2b360dd83c1078a085a497c4651ffa29f42fd892f0436184433e80af08662f1c5e1846308e215a45e248939fe23e847cb84650d5a17ec619867d0435209e413888f836e3f52413cf991f2e0f4c566447b830a356423d808b15ba166e53e8b8288f711ec4478fd488f701247f88f9523be11949508a7d104e490c53c883b0612166c6ae8ae108f615a42c9868f112535760e48acc9ab33e747f281b71faa022c60fcfdb15bf0f4c60f48298f6e20a47ac83311e9e3d6c25987b51ab120a641487b70f6a0cc47ab808b00e62b7c53ac5f5043629d42324a678092299c7ca48298f6e1ed41988ff110523d3c7ae8fed1eb520a641483310f6a1edc02b8f5701163fc4232889914fa17ec10d867d1aba06dc5c14d5d9f3e3e847cb85810d5a3572414c7b70f6a0cc47f88adf1e9e3d747a88f5b1eb2178c02784b310512b7e3db87b506623fbc7f8889914fa3f2c56f90031fb93d5e7f888991fa12b7656e888f15bf011c7ce8a67a3423e5a447ca6715ba0c444474a87878206ea447ca8715ba178c02382070fca20ac8ef81b71f39166e533859b15b91ede3da83311fe2016419d88a5226e3fa43db818514fa2b7c7a78f551ec23d747a88f5f0096223a56fcadf14f20ce45338add0b362b0a540c467085a21fe04e80ca8fa30b1408e47b786621ed43db8a7d25523e6a3dbcfd71eb51ed67f883310f6a06040c287b710fe11942f787d10456015c10d8a758cfa18923e8cff106621ed40c081850f6e21fc23285ef1ffa4a843e8808b245612ac27d86250ad21aec2c947d19fe221fc23285ef14fa3ff49508f9b1eae06dc3e884ab150229d438684fb0ad2164c2d38f358d761872540c4650aea19e43788a8108de29ea3e8c5ef0ba2187433c87af14e91ede02c88a5226e3f347ab47b38456015c04947af8be249ca308c1d50bf6087400f80d985920472014c0291ead02a62a981ac80530cc430881811fe200a47cd81b714fa042453c40299eae3e6c0228f351ef6025c01481a3036e03643d987b70f5e1f44054846d03993f367e68f9b008e3dec7fa8fe3022206dc0a646118c223d5a8a6c54b094a14842264ff38a36163a308cff11fe61ed43084ff39fe21ed419880591fd23fc47ef8a7d1f363fcc801c1b70b022f123dad14d00b222943da8ff29ab33fc42c088991ab13fb67ac804d09661784414c3ef105221442c084e69faf3d3c19d8f61096a356a308c33111323f5a307c6110b32183a7f3c56d03793f5e0848fd195c23f447eaca7d14f13f460db85811f3d3f2e7ca8fcf1fa216042598d589f47356c0a58d0295bf022c56f8b829efb01644524f378af2070a71ace351c6e14aa56fc33914ce2b742cd8c1c950f06dc7d04a7d8aee06f253ac33914fa29d454386fb1fda166c7ea4add836e3e52533c1b71f31166e18883131f450cc656e80550b3622941988031005e299a56ec0550b3622947f8817b2299166e2cd8ff1066200bc7e5803114cf05ec03f8adf25423ff444c81ad094a2b845338add09be3cdc0d18f7c8b3701547f4913725023fc41988fcb02f601fc2cd8fdf24493f2e02a87b510fe4a0489b859b80aa05e40bd859b1fcd21fe8ea8fee8f6b103c7fa43318f6a) (ReplayFast.packedGroup 6 0x5740df4169878205a40dd426584d20d541324a7789da4afa532ca65038e29da9dfc3c90f114ef610582a8a777168c2d6865f0d814ea638d877327514bce1d28740863b2f2418e92f2a69f15549a753918aaa4e429dcc13506054ede287851326894e3e1c482b1271d4ed6045810ca76717640fd53958aaa4e529d8c34d042208d2285c50b09250ab634582a9855a0dc415453af826e49aa9b5c39d26d54eb6077867d05554eae02f83fe889314c496f8448a71f090c133538d814a0412981c64b08950c7618e8d20a5f7122c36883389aaf1df463fc67b27390c765728bc926060c746b292fb17920c746ab8549075e15ac9c988090b1e13d46b18c7f271a35826abc54925ce4e6c1e983d707a235942b593931012163c26e84f519c231f46ad8d631ac2355c31b853908fa1b7c398889b113a21043f68495023e0b749c781aca7534c5c39853758e124dd29d3cce10682340a9bcc65d20e94afe09b84a4a55f082c95782a6863b0c746ad8f5189e247e218ecbc915ca0c7495f8d57026e13d47a852bf895e4e6c6708565075e065c23e92bf0dee1bec68193791aaa02f48ac8f071862358c1b383650ed214e499a8337112a051c0b987c903724e8606a8104a6f327d44fc939b19c215248fc84dd26f2358c8ac9391015602d40948177003e0ce41088c34a6f314dc2b2871d0a92065c3b486df266a225444d88a3102a21049b98429092a198c08f856908c2443c233836706ca017c9bc52bf93ea27e49cd8ce10a924afc6b19159272247e405e80ab016a04a46aa801f09ba14dc23e871d27421d349d2c76324354e8645388a910221e6421484b907d24e8295fc7690a724afc99a53a38ba607ea7a8c31d1ea206429d0c56901d2118a9cfc3c30e254e761e3875e863b2f2418e930327371524898539991521d329cac13527210c765e4939506394e5e05e9158a72b151c981931327214e4e2a3856b0ef6164a9c8c3a5221d4cfe2a3933e863b0c741a68c34a71f029405e82690c76355237ac4f526310c765e492fb2606348418e8549234a1bd419f84f51ac60ebc9c6cc7d0ee60adc31b83db103e225c39885391aad0c765e4831d1ac13f1e08f8c309f4702f40d6431d863a1524981431da5ce0c7427a817d0cba355c6708d631a063e8c6ad86df1012359438886fb1f8d0c7619f88090b2a163c3b185591a4233846818fa31ab635941d782c106394e2e2b38590a71317fc10c53878dbe0b9a9c2c48702394e0e1fd86f0a70300c4049537f80ba085a9bec2b3048618e40538266a6f712b42325379a26e0cd299ed33d11354dde3339372a6eb058c19b5373877a15943a753718ad616429b7c2d3101d4db60458104a06740cc39a9036a6d704d40d553698bae07da3e3c395258e1b7c3e388a126a10a562ea82950cb548ee2d7923aa6cf14f439853658486498a9b1c6d109154d8640787e904c54d7e2a4921aa6bb15144044445888a141c2c3535b823e06aa9acc20b054d4d5e44e87ed26a54d562ec85d70e894d4e12182b304cd4d4631d853d0e654d3e1d29160a69b14f4224534b885a112a9a4c3a5035d4d1e1b0825505c9455636f9154a68b19f40778466a687047c249534181160d3c0c8533f8efe486a99ec84109294c7e219931ea677084c90446418c9219042df533980fe043299bc0ef05494cd61c986df0e5d4bee97d8bc8a667079416282fca6630e8405d81ab025204cc039808b23ce4bc2997c6790d854be61d192f8a65b018c0c7532b8a8a163a990c0b726414ca612280ef0d160f1c155532783ca0bf2992c5f50c394c8e333874ea64302b400f531f81c6028a98ec1e504694c6e28d8450a63316542c7856b0f054c5e409889ea62b4514397531383064692988c635261f0f6c8998730a61b151c3a0530ba57210fa18ec6fb063a47ce8f9874ca61302fc0864fdb8a923f6a983c77d0b2944562b5877b0b213f6e88a910f006a02c47ed51558726455439752f98a8e4be2982c549221d4bee97d8ae4a5eb0e8497a52fd91461d3a97dd2fd1a420e8497d5303a5f63482980c67d054d4bf697992fd1a414bfe241811ca5fb4bd497dc1c516a14be63bf92e0a5ef1dfc2ca52f58a924ada979cd5f03923482978c0bb035609fc13c81330bae07e2977c1e505fd4bb623f84d2a5d702ec8ac52e98a8e486a973c4f123494b962a192e389ea469218dc28706354b863269160a5bf227c42c8586a5bb15b489352dba42e098a96cc7f305354b0e1e292c2a5af1bec6c45155a2aa0b9a96ac30525a70ddc13d52d1814a06920a1c143221d2dc631d8b708ea34aec3a852cf8e923afa966c84109214af605392bca5971bec3a644a38a32128a964c2c1101d4af696392bd08854b1e1c78537014e4b1609381a4a58703ac7e952c189ea150c2c852bfa29e1d3295ec8350f854aee42588aca57320dc44f52b7817606c2958c2790492195a7d3c03903e53c3610582a483eb174c0fa4f078a9206c2781cfa71e0e013c0268f029e0f3e9c786804b1e0d3e9e01f804100863e9a954c5d3251b00cc0fb4f7d88363df28e6c03d00d106a601a8145033206a4295512180b6448260fc5ed040900ae8e6802a8f43017460f429d8bc601047f5820705820ecc14e87f30f414a2e2f185c70d5a182a939c8790c1549b601b810c8f6712bc18487b2978f01745e3460d8bc6))) (q (q (ReplayFast.packedGroup 6 0x399c6e4837306fa0a94041836b11e609e4090819d033e2cc400f8d29153a02045fa4089a4e2119a041c5290a3e0fa42318c0b07d20dac1be88f304f23a640908e670a52145c6e493f11b6a113404184051d49020e0cc819b0e920c74044808314c22a4c0538a888e9306740cf801f1b4e371c12c8749011e22ea6e3c19f033638e4356808d01fe19f446d4db588a60dac1be88f304f24f8a605c36b06fa23cc13c84530a52145c2268e991816399a694c2591c61302e2db85a90cb60fa4294851f08c249c435c8e4b1d4a3afc02784050b0a489a479c1210a52067428f819f03a600cc00f83e308c63a640908e6708a623cc6e44959811a0c72479c19f033a074c019801f07c6175c294851f033623cc07f84610cfa23743568ea50462209a479c0330332256411681f905e6380c0d188f292b339fc1e9808b12b12cc61f18e9092a7074c019801e8e9306740cf895112a6007a310c3e927e104863a48db502423b0c021926f1cce373c5988ea50a52147c2308463181649547298d290c423fc2605cb311d4a114c2008a968e93114c59881211d4a173c294837d06d6147c3a484371b5e49bc23084630d6e49c413c8c0b1a523a446a0d2551c951d263a48dae9a5308945e34b4981de041a571c34f04692a5e2e78ae28e93114c59881211d4a173c3a48401080e2a5c7678ae38d6e469a54bc5290a3e482a3a4cdc91662048475284530a520df41b585170e92076c13c844d1d2249c454b47499662048475284530a520df41b5851f0a2e149457182791c6a3e743a44ae382423a44011804323862b8a57acead15ea3792571cb311d4a2d241128ae2969314a428b844d02422a4c08385290a3e477c2308af5978e392a571d1df1c952a5e7ce8eac8e934f8c71e469b9c7a3a247eb8e068c43478c015412196623a94310845306fa0dac2e781210c561adc413822504f24fa22bfc229104d048622985cf0c421804733837d0a3e0dcc29281210452457c7cf8fa106560aac3b084d5114a35642bf8edf1daa386477184b515ea1d2430f86bd1dcd15fe200851f0a4a13541b987611d5a3a7c75c8e130d3a12d45718af50d7a4b3a090c4530b9e1884300812108024fbc31081211cce36bc1b9851f0ebe14a423386011d5a0aec8c593f722ea03bc73f8ebf1d720f543a48ada85773a7c2088e988243188473384531b4e36bc090868f0d7a186c7cf82851cfe00043d387f916920aea090ce671b5e369c20b85290a2e1134090857f1cfe00040cc87a70ff234a476f8ee70d360f5454b4d299a521a743578efa9a531e9c3fc8199152e2d261ea8ebe952f2d2469480a7057915fe28b851f0b1a373c6eb8dc71ba2376434e83d50afe3502090cdc91d32399c6d785290a2e11340cf819d07c618840ea801f0042114c7568e7f0d3a00043d2918327f608940908d59152d4fee1be836b04f238c42d28fcf0e6a3aca9fcc16303194fde1b983792316488419b53ef8d7a1872310c6211b5d266603591d11fb918866e493ef0be60f8c9fb84010a520df428f83730a2e067c0cd844d0c420a9c4cc84669fc73a64718869d1fc51f7e02087df1fb9188622985cf06fa06741b5819f0c561adc32d862104f2079c0e9801ea7ef399c9f784530b9e0f8c294837d033a0dac28b819f089a4fdc31586b70cb609e40e9801f03ce209a9fbce4b0046010403587a3224a3f7475653ef96623a9256fcdc51cba393c56f8de0a4df008c6e44e3b98e62c7c0e38b8c956b2ad471d8a9f05662b5271dc2b1056a2a9255aca9d156a0adc5574c9f8b9e196c2d6861c85f700e417d48d7812e49ba469c8d709be234a605c401234e3a92598d3ef133b38ec6d74999821a03fa090c0391c06008c756837d03320dcc1558de5012e00f4148899d18162cc44cc81eb193e04843c887a500d14fd6211831ca7e716d432f4ff580863fd29f8c5290a3e118256fc09715bd4fbe6d78e670f56183c3568e98a7db010c1f753eb8c56475a903c19d033e16ec90353e9a35e196a49cc939038a275a92dc19d033e496a9f3c5ad0cbd4f8e2e785290a2e1adc315844d0cb54f86678876919e54f5e2e793d18d6e18726e1c19d06e60de40cd817102fa0cd2229c4531ccd1f563ea80689b4f066c18e445388a63aa2531c03f00d1114e1b5837d04fe4f5c9e8845304ba14a428b8a6308a236d421e93e294c7114c12e81990062380c0d1807f14c5114e29485171b4e00cc2298dc327c14f469e88dc8a7cb104c22f8ec8a7a314a428b845104ba019c1b5837d04fe4f449f1c10d15414f869e88c868fef460c3fb53df8ff20f4c15e53dd80823f7292ec03f24b91fd62fa821a8bcf0a3c2f3804105721fd41024e3b88263a626eac4c7066d370e71d8dc31ba938ee12c825d1c754f6e9ed8291051a39729edc5290a3e145c2928de1051e37c29ebd3d71ccd4f66725828d1bc94f5e754836b06fa09fc294851708a2372412e93d1033a067c4ba8977003d4f56021806aa7a34f446e453d3a30621cc30453d1887a3a626e1c25b1b85034e2a6839f01a5191e105834d047918fe31f86470b7d4f3e0eb81d505494f368ac8035272105ae0b2816b003d0bee17d93b2a797092c15553c987ca112a9e3c6450c7a16fa9e2c6e30dce16fa0b6c3c10ae605b40df53c38b5e168c37953c18782056c0dd43558ae605740de42698ae6) (ReplayFast.packedGroup 6 0x10c03587a9101a1e8c8d891250f4a020c1ee8e6700423aa400185cf0a520df428f83730a2e14940a782ab032617d403091e50b32167c2f28dd71be2388c01580970f5a1e44112922502220864168869b06120d0c1ea861f0d7a3bea0a7c08300ba053a0c9c3e915be4f6c60f414fa4aa47942f28e5c818b14a428f868d01f6118a010c0211ccd01b61428106804301b49f88003004217d4036800501063aa4294851f018a0a8c23140218042392a083c5ed1059008603681070042495474841079d22101c74c406d800a020c01080031d5217cc083806d082e4f5c3ef8eac80db17cc01b80350042002c0068ea90b9e01b2062c00b001a173c1b585170c561adc2df868d1b9e195c062865880db0aec0208ea91c0638c403687df24721e8c7568eb3224a18ac2df86cb1d7217ac4338998820f000c0838e4b029e064c14980010f4a1ea48c1880d1cfe00140418035006e149428b84a5004238c475482dd24963f3c1298eb3053a480c75f429d8d7a48d2149c5250a2e00140418035094a3aa41be819906e608a42bf84ad153a0aac6ac8a9514c2049c1a58a8c8327001404180351c05053e20b8da6820f392c0028083006e38c401a8e030006100401082bb114a12bc2f9918b24423ae4709803f14c6044491c87a31d661ee4915814f04520c5473f400380ce000c4ce8ea4807b074c01b801e80073a9474c8107000623cc43780370326399c356803d08be38c42e38ead0bba1eac305403d8d5a00dc01a83e31d5238c47018de50b8e00f403587a5245e460c43c81e30c160b8c2ef85dd1d663ae4756862b0d9617548eb41938002000c437803711e602947188e4b0082171c3d2918303c621941c7922f10f21e8c8928193251613147f58da50d2e090c149829c90df23cc08383e3033a067c3d88bb51b8a01ac3d191251cce38c472581d310de007c02f8de49b8b06740cf803b0082007c0e98e28976b23cc08383e30f6237145da806a9b8b48bc43c8e672516392a5dac0411c9523ce08383e30006019c7548021004e00943d888f29333117c6f248f39c62380c2eb893d04ea07ec179823c820f019c0cd93f48007020c001810700ba2ed447989991b8a393c7ce8e5c9333020c083805d176a000c479899924de178c041803b00d61e8c8928feb1ba60a3c8f28e6a9ba7178c8f28ece9333020c01d8e751ba63964776802313312ed6041810700ba000c5da8dd91d92374c72c802324a937660018107176a37642f0926f23c937660018083007639ac76186ad1bb12ed65da8ed9081a3b0a6eccec91b9a3b0c01184131ead373e6e089530f25370628f837306f2149436b87350eb9254e31587530d721a32479c8f3081a101c76c48f39d92104c76147ad9bbe496471e410794f2000e041806700ca017c0018239020e2a62001c08300ca017c031803b1cce1eb40018def082637aa001c8f3082638646e78e530046025c146800291e7374c70f8e5911e6008c04b800380061e8c53147ad80be018c032803b12a6374c70f8def1cb223cc3d6495380760194031805f12a614a428f8dc108cd254e6f58e191b9e394c0008023012e0a344a94dc180263aa431585d7002a17e42df805f00c6019401d86ad1bb237846ed8dc10bc6008c03587a3245e449443c87e30c1637dc2e286cb1be9376603280010f4644949228e4a8837163c20d4dd19ca60a346f54adf95be391249ec03712791d262e787489b9306dc70f49db82c6062a49ec5d704ea07da485c93d11ff23fc0e281c9121523fe47f81c713b524f60cc819b125724ac47781cb1279371e08080829b6b00140178082824306740cf81209a5314a428f91ad01051eb601187ad012e254e00187a2912317ac4484201851a0c448e691d104011ec60ce819f03aa019400f459d830a0c020a4c5f30c3d035e0ce819f12a5000e0e887b1224a081410080d70b3a052400144c58826178c2624bb5880e4f9258bc1c7176929b66128b17038a2e1220dc199033629b40cc819b0835302e57f876f15ad2bd62a083990e612a760328f9e950f444c5374a7f8a52147c8d54a6d94fe297c0e48a6c94ff072c0e28a7e932714a428f846688a70a3c93f8fdc8837299456941218b5216ac00f40839d32048404181d51cce06740cf8dc9083608ac111845307c61fde042801e88a73a9435688d71d2238c42f091850b8e2a1a20dc4530fee106c46bc4051d21106e3fb84530106106c2fd821b050a372433181fd1d222bd42f0804911ad1fde7338453010604840ea841b0bf6086c1be819d06d6067c1f1801f006609e4356867d1326300a229c4530836209c752441b9b92399c090808308362a74294851f08c2088c0ea8529033a147c0cf819b07c6007c040846701fe0a143fb4b31a0061f5a54ec12101060754294819d0a3e067c598803315392cc6733808308364fc47cf82851b921fde7528e311d5a3f8c3fb9184953b007c549c3e308c1106e29481210106114c28f85cf045617d420d8460932734a46e447498d7a187a041c12106fa0dcc0cf819b0e922a4c04182a727e203fc1f189928837106c3114993833a067c03f801f01162552041c7490106264a549c7490106399c4c98e4b051e3ab24c9c45f1d211d2673393d90e9123ce6f7828d1cb11d266e4837306fa0a941b588f304f206643a4896311ee029c8d789928e93)) (q (ReplayFast.packedGroup 6 0x38a690280052401388e2bc91269c3f1bb41804e19825e04fc00f4e13833215d42168553099a1182703c6ed0605380e1d683af17392b761bb836906fa2b726fbc37706d20bfa078c0f1003d37d6095801e9be30b1c36b4a2b945228ac2df4c838c6e320a6f7c4310c5d37ae162801e9bcb10b41514da78e0e369a6f0c52108c1377e1538ddb05551b462fe8712899b1c848c9852b0bfa1b4426687129bb3443c6ec81b095bb452c56e8382975f0ebc1d58bae9ba30eb46e84ddb80ba08726ecc0350199375e0d8910f006a48026e9c1e5047137461d58ca89b9f0b1c1c14dcd8b4e168c3894a9387ca2a4a444c0611111372636885be9b8f15d43ad4dc580ae085a6e1c09f04a1370627b84a885d30ba41c14db58ee6363a6d7c57907921d82343c6870b7d369e38085be9b4b13dc95f4d598fda4e3a6a0c39b03ca0d5c1824d298a42112a60fc63526cd0bae1758280976b20dc3f7466f8cde19d42df4adf873a443a54bc56f08cd2a561cd81f1151b091413d46718ce219dc2df4a7f8c424cc253bc02d2471031620280c48a0314042854a6388164f52530c38f268d0536025814c933b0eec99144778ab611da06bc5cd01ad01b60368ea493330f0c9ba499380f24ec24a9c47f14ed00960128a6292730e6c97747a98aca1ea23c8c3b70f21242e2b4925e921314e499a48f3872e4d4246bc3a1256d050e2a7814290df151c88a48678ba6489242ed1452351214e0cc885c85df15dc0e142938bae0a4a08ac2ef022920b62aa92f2904f08c495447e180ca44da3dcc3c70d0e083c8a947b18ada13d42c847ad83624f3406647a9877a1d323d1c20b24111e462b092ca83870f1407e81c28e97118429586cf8bfa13341ff469b87423f6a310c0bb26d517a63c58c648a1302f49d7431791461d3c3a58509062e203a2cfc37106ca09ea2ccc4670a2616322bfc39d035d14a607681048a3f10b42a8865508a113162bb80ed223d11de26f913c88370efc78643ed8af20f243ae435b8cf2033a1acd11f06390d5e1bb836703ca09ea190c39b25a60bfa18fc05d23f90a8e15184668577154c0d842a3a40a017c230429d87923cda149c03704ea07ea10cc32106b60c7a100c35906ae214a038c035034e01c48ea4115822a1b3a0c9c5d704e607da090c54b085a3d5201ec19d033e00f2088c5d524a500ae03192810055035e17181e2818b013c1f6409780c600ae2648dc28047471c1024021838a349a001c0031b5e008c01080531b8d0086010802b14fe36d41be819d0a3e0dcc28b819f0b1e03141f187b1003e0a9404b8e671d3e37947258581051a265204bc37306fa0a940cc819b012e265449081c711ed03167488e9f08063a62015c023011a369a011c0210a3e145c20d40219d52008c1f1802b1b6a016420c87b10242496c04180d7018a008430e807c818b00ac011805908320f8c6da87b1033e067400f80d701063aa492d83ff09920314294851f0202119c54b8def1b9204420a7c0bf0cad04460cd808b123903160418db506fa0dcc0cd860500fa04041528e671bca392c709828d036e248203ec093030a08da015c0031b5d008e011802b03360c74036c8d71d31008e0118ea48057008c294851f080201f40158db5018a39d4764814f00da396423185290a3e371c088846080db053c0cf819b009e47246f78dc700da03fa0a7c05700a639648e48dee818b34a420085290a3e031473391c1033e06740a7801f1d321ab446e414f8336075453c9205050a3a447258107809e041a062c5290a3e031203ec02b029e020c03b807d1531053e75485290a3e00bc01080c58202118a04bcdd11cdd00ae21180238006008c20e8dae80473aa454b93f0804306640cf80c90c9e032a001cea90006008c2008a9727e20f8c01087b11cce0df40ce8373033e00ac02f845f1c963ab400f82a7051e267a015c02308023aa400185f30b9e4f444c94023804600ac74840238042000c0ce81990a3e145c0cf819b07c6008c00f8e99063a105c74f858f0b02022649c89088047008c0018ea907c600843d88e67007602242f985cf0d6e0fd430e40899d5a3a640cc819f0d3a022412980d1086e392c7ee8f9b0fc102262298e4a80473aa400185290a3e020c8d7802300be025c8ec80888047399c0158083235e00ec00980151d52000c2e78dcd004601ac3d1912514f201747278fdd1d9e18ac35b85ef0cae03142df40978042399c041803b002a000c3d8806300be49bc0a78e4b1cfe025c709414f9d5208bc4138992812f08046f2402b805649bc01580271c623aa4001802b004a010c1f48067033624f404b822f1c06392c73f85ed23a6384c18e8177084100ae0158620812f089449e402b80560fa475480030b9e147c31586b7012e195c32c80bf0de23504088c19f03360a8c02e80fe812f00840158ea900061adc2f78111029e010c03587a710761e948c183e9012e399c2e78199033e1a2c92a91e50b3217a49c9819301a210dc74c8eb908ee254c3578ebe83273aa4315819904a609d40f08e291216475a0a7cea90c560fa4294851f0d1a03bc23141118332067c06586550191025e2f786b70c5616ec2de80c5240d00ae1f48ea90006173c0418015002600ac31586b70bde16fc04b80c5818a18ac1b585171b821d4c3c940979d52000c01585cf0c561adc8d786568057) (ReplayFast.packedGroup 6 0xe7409a834b24a92df65be82b116f5495618086cb1c3f495470f4a8ba8862a2aa22c55b0971510e1588a8890a7388c89680f3073a1c841e488530aea06fc0e086791b5e06648a59431288647440ae8ed50b7616c43895443879206fc6d7839d0e4206648a58dd902ba4dac8888dcd019a09440068dcf0b7e17f42cb54418a9e235aa1fc0ed06a950f60088005028950ee2b1814b037150e62dd85a90de51fae9a987eb133950de045810aa32b15342ba91950e7a458437083650d0a1d7aa1ac3ad0aca1db438e82b7070e090c4ce88a7115e45746b5882126620b4c1ed543387821312a18c0ed2259099631c80a704c901d603a91e0a29f26748a78c1ea85f453c398542d858235aaa15c15f04260ce2764c1991d9150a60d786f29d93155476454278bb21bba4a9c54f12a5509634f905ca0630f240cc8721074a452c81854238182508609981aaa83f05e40df4dc9a27e3724295541d88be107aa0dc237046a024430e541986ca1d029cec5712739505e1a781eb010a08d2a0ac6d3059d504e07d82a8a58b0e4429d92c49b8b085c6e28061030d502e2a98133281547d60aa91f490d721ac3c85411871a0d0448487c3a26646d2396c14b10310b560ca87c305aa069212bc38f04ae0b7c169872ca81f07045c9540d814a4562173c38705cd502e06181aca8130e3439852038b9a07828dcc3272406007a773c5fd237135ae121838f0f191cce1c9873285b745743c682db04c5320e6418d6f192218e46c84c839ad618d46414d6b9ad63232429c5770332452c2a98853085a450477351ad87460e0a81ac617235940ce33c8dae8d2340cc3489034a80f006400980fea80b152c255540387664b22a00c70924614f666a193d91a254ffe165833485cb0b04172466b8a1e19aa9fec20b077e454a36bc4890dad4fee244811ca79f0f1407e93cea7ef1c8c1668382a7eb005c00480caa7e30fcc21253ef8726307a9f4c1e7010a08fa9f2c1d303aa08da9f1c02f01954f6e2d1868ca7b30d0467453d787560ec468b418d805e06329eac5f30b7d2b863bc835a85ab0b7416a8ae104c11f0e1c787c2a7a30b6413051f585921e8a3e1c7bd0f86203c3f6836186c20b4c1304819876e1bec8fa87908e5b2064450872ca70f09e42eb9386a7630b241c15389806e174c0fc5387806607e29bdc5d304f94dd60b1856f24614d9e09393869bb717d46ed53518a82049c8aa51d9848a47643459152a68f17443774f9584fe09ec01b8f94a67700dc01a82fca66b344c6cb86fb1b0911ae345846aa6630e2413146878d021a1a991c38904cd4c6e2a8929e9d5b07ac75652f3873a4bba0fbc1f700660bf2977c13524b24daa95cc44325724d326b5c63b1ad54b4e2bc80fd22db10b48b652cf8ba617441814f9b8ade3e6a965d37b05514afe2da85ad0e254ade2ff8712a557075c0ea82a6a553485c396528f8ae21d820fbc2fd24aa07da344c5d70cb1083e10782a88d071a0c34485be899b16b432c421d843a0184152446b899a11aa6e7c7231b9d4a2e01a80370605087610e82aaa4ff36d46a14de58aea3794151851308663762938c5510c964a7a937d26f1b2940c62aa8199269e40c431580ce8e9736bc2bc87210e9549be6cb87691a85498636586270dd9496e243852a9d870e7409f8ec29dcf15dc89f8ee6a4b3495493082fca4ab0bf42ec83009bcb15d433c8de4a4a70e5c13392170e65492e2a8864b0e89455e3b1835a8fe3175c8ab429b87761fc414d4ebf82723afa91cc24304c1487690e8d42a46b152c22552278aee449a912cdc307051afe2ea85d10d7d48767718d96a41715e489f51ab8bde46aa904c55527220bdc3a2520382b229f210ec689043a0a92900c15f26750bb61bb82ed04f540c638f83ed019e15e42fb8ec88d231a448185113873607bc8894da78aea1d7c3ae867f1b4d479628d80b10145478e1938a7c9bdf19046f785bea3b31a2c94285ff1bbd47561618332a3a706fc02d911ea3a30e6c09f80c10355472644a91c791461e428e1c3270375457e1cd915ea3831bb417f51ad8c2a16fa8d5c5f10ec146a61f991a78ade11828c9c6ed060937862b78de0a2bf07c42e882fea27b229c3c851378be21c3a88ac48b0a553b562bb81bf1daa447a10cc8050431444e0178278864307c4190500385560a942fd8feb80ae08727f1c56113392a563248a949fb719e43624fa186b62f927cfc56f07861c2477d4f9d8a7a10f43984f9b9ffa134a7abd38922d2085c03084d69b6b36d46ca4f37858a044c17e4f0d871a1cba77dc6790ec13bb61c5838916493b9e193911e9dc71db46c74edf82ba062a76cc1e504f93b560a983269bc337842694ecf87e61082764d13f0f253b0e0f582fc9d7f07ac1814eb98cf2392a14cc0d505313ace2ba925e9d5b04e417e47438c961d0a752c5750cf20a8a74fc05300b6062274cc17d037d3a460b083f709ad384e33d8e129d1315dc33e80fd24bd39fe0ec8dea9ceb19ec0674e6f842a454a177c15d05dd39ae287931a862f193c8f5429b862e0a6a733c1592555397602980929cb318dc12182629ca700dc0664e4f82a64bfa193c0f9064d392e2ba875e80ab06440c5805501253916276847f24391d2e92f842d01f21d2a71ec8970e6138e607d928e81ef13740c740f181ee03c271ac1ef02720c0a718c7ed0f85)))) (q (q (q (ReplayFast.packedGroup 6 0x3a0c0278e4880a3088c11681471cd2019c38c83e91de63fb406a817b08be2acc0ff83b31c92368c73180511cbe2b4c187828906c60f3c6904ab386ea0dfc153817b156632ec569ce571c92395428e851515a53b962c78714956705ec7728cbb1d0e3a1428e8515011e163c2c08ab29dcb05ec28e851506263ba47728cbb15a7023c2c7858107a62b4a7f6cef3044608b47308e6915e221d43fc91251fda40049228df90626378a800ce491caa1ab493d4fed83fe3932779c37b06ea088c11683350122340a730ce69044608b44388af11cb708c47534af19fda0f8c392872303a6396c2df85f915e1396e2eb85d9111a178c72d8e610d424002446c88d252a3bca7f6caf11fda0a1472681071d293fb674087250e42463c2fb8fed0d19463e7268ebb0626490c74a4af1a31e2bc477045c58b8a3ad2a67c057044e024a011c04f0045078612d81e0a99b011c146802295f7015c019822301252b9ea668afb0c762b9aa66c6390c6e2baaa65c5ef0bf608e2026c04d096e0fc2011c5e3004553262a2921aa98f06fc18e4df3885a37caa62c69d08a5530e85290bf080642caa60c0bd089d52fe72e846480d7009c03554bd808201aa8eec5ed23b952ee16f90aea9733fc48458f8185c63e02a5bd08907ae43baa1ed43d270152d67f890f505be423a602c639180921761c382b70c6e2172a59c53514dd465615b83da8c8710b42bc819b0e3e465406783ed0ca2190c3428dc8a963192c3bc873ca95f0d041ed543b8c2a1b0299ec6850aea1182372c6510dca1d128fbc71d048647dc4ce51f592121b7c99e47f580ba1fd2771d041081a40ea6d2c54f1b493afe3b78ee294c7009c53143b5876a50ea727c34d23e91ec61a78ebe8daf04b472740d78a861ec2016c02d01ad0df616686d686d70df4001863106d609faa56c0271fe14ea61c693a8a5e30e849784ca3876e328a9fbc19d27ed52ae076810a8643174419054a98776248aa53c4c9291d52961808bc186ca0cda5d5cbab0f222f0271ec38d1c79528e007800501a13d660958f58a943072c5df549f922e52760e3894897c315742af855b17c1526e9a68a9ea9331f8423254979682188aa4ac51d0a4e119aa49c6bb08c952462b784d2a91f018c1ff40c9801e0014064548d8c0216fa127c24f0c5d37be2df82491bdd522e40f83daa91351dc78e5487873e1d12a42c36f223d520e1b7836505fd520609a8190a8f3074ca3c547f8aaa1d12945d28b23d551f628e852708c151ee1cd81ef1c6a0bb417e5477a8ee42d2a3cc1d704f551de2069098a8eb175c32f54738c62000a7acc4871eb14dfe9bf86fd1f9912262448e1e8f5b15548ac80990f5913662ea84d90cbd51c62e885d305fd0c8e1db8322a3e71bec69d4323a3e60c8aa37c1cb14dd2d4e29a85310a5e2d4a176c39b05d927f6298852f13f951b61b881bea8d715442255469858a51a29f9c5a727e551a61bd82c72229519e2a9844a843f087c2684b4183a62d0245fc8bf056222eaa32d2bf1b9a197a99dd33b01a1518e046810aa8c302e400f545f8bae4a327acc2c51eb14f9e2d193e6a8bb071c0e48b4aa8b71c1494254598aea36bc1e49281037d515e1cd83009c530d3c714823503a637d2a2ad44d124e071c47d53fb82aa4feaa29c3650ec13866047810a828738640a1943128a137d601a8df49683075411a4b17a8922efa584cb09162e2d02584c1c903962c22581d44f0392072c58152d587364b52a28d44d289f2efc0e38b4aa89b0724a24c1cb161d510e08b845ca7730b141824b7d96fa2e02380c3c30e024ffa595c38b07120e3459552ef80b200cc04942f180663972174c2f105d1224e39082c31125476609c812b064d47061ab834f1271464ea248d3aa26b0ffc2d7848aa25f04ac09c8e389d4b0b14095811c9ca7057427984d29c33050c532ca6f14bf072c56b46d194ca072c0e48a5e82870e740a186d09bd711b422446d18cf215d436884670a2644c26f2d14b1bd60e0a54ac5af0b461bb2429c1d303b2394a368c6d128861de442981990e422a52429c39d10a61b446f2912f0a263a949b54de5a3a20e7433c8575017603a40718a93035604bc70c91e703a609e254ac3c723b244d454a81e524520d3c9dc4c2397ba137c5ed4ae383ca2b8a368d44310a60e743bc86790aea1b441b783c71bca308c15dc0bd0575394e2de85ab2381308e54980e301d20e7409a936b225e48b405a85110a2611848b48e2925de394c00f811d02fa055ca268581207a464ca248c22a89b40fc614919383922df2729c1d30b7a16ac8c94e29869e064411e9221030d379622a86d1078e214c71446d1a8860e740cc86790aea1c848a587611bca0e7407780e901c62a4ca268e1915be06ac2888513016a1b44230801f25021f42709c1c91505379633c85750ec20e7439081992296510c6f28e1301f603d4a2785bb1ca5513e2ba867928860e74390819922961d846f28e1301f603d4a27839d1bb2144c54984611c3217f494081ab0e26033401784c70311513e1ce8dd90a261b445498e53858e1b2c70c83051ca606aa6f2c8531bc938a6714936a9bcb0e7433c8de526d551361ce81990b6a370c6e7544b9a62139469046d1a3521b442304d698a6614c42978d68a893137c6985443873a050c1e187790cf215d4a218760a88f144408e54438586) (ReplayFast.packedGroup 6 0x313c75d8ab303a239344b091d683a346c489283dd03a2491c8ee86f90df61e3c62b86331875313e3098ea70b863a6c392872303a6313c2df85ff0bee39340628eae989f01344b04613812601340e985d30c260fa4392872312b616fc2f7947c8c27174c74d804d0e4a1c8c0e986130d4e39a2617c6bb28f9184e3098c4e95e31c943918c350c27184c5784c218c66446259dc3d31856308431d82bc95e325842df4ad382e6531a559c3e928f9270e8d887250e46256c2df85ff23be3932446cc37185e1b7c608434780723f52049c093068e20966d884071d350d1e1a38e948fcf36cc7688e6d1d9a1c5e02082228b3b01342938515089a24f422541f39d1a36dc2068ec48127024c029851d068e149c231409380660d1c02680930b5216c40fc840106da0dec3f380670b3a48ac7534093809a100401980930e2e005c1a3836d06f6074c3f38181030a2094990925903e52096026803308020d1c293837f01261c5c3f38185030205ec1ba80a301c21f949bf91d506da14548878dcb1c9a39a47028e811c2a068c1e9831116751c5e019837b0a46074c00f8717068e1f9e74a8e9b08063a8a3f2c04d06fe0db40f981f90bae09fa38bc17b030204721a3c4010e2e36c43f2804d06ea0dec1d9817b030a01441a347e58f563a9a38bc7ab0e2d114e34c804708a516760c0859c8413074436483190b421f9c10447ab83a6174c3f1406f8e461c842fe806e80a312b46ea87e0809b014402682250f5636c438bc7171d4d1ed69ef88748f571eac3da8ec50f5639c40e9804d1396175c3d587e5044a3b6c76e86a110491eae3f287b5009a08940e987ab0bb2272c7658e6d10a31ab441247ab8fca013411281d310a222343d589cb0b8239a43538001245e49cc75347ab911a18c442887e50f6a01341128ecb0f5639b2446c9c310a21f9455985d71cf21eae3d5888c95671ed402681d31d2a272e392872307c652324e1c7b5009a0894392872303a63b2c77583e30c02272a428c7e50f6a013411287250e46074c2ed885113863b2c77583e31397175c2df49c3809a08943f28851104a1ed439285270702147428a81d313861ab42ef8e6d1cfa39e41f185d71dcd270e3da804d044a1c8c73b8ecb1dd61a741f185d727d63bba428c82b0d4e1a7c73b482b9d4e20963d5860e8fcb01446d847b580a236c402682251d4e10342f080431049183639187210bfe1c32026c04d1c990a2639187210511132e149810c809b01440268db085eb36dc2078db8851317f4263870c809b0bd489288710512013426585c50e2e178c3058e690d5a3a6a17ac04105120bd4209840d1ce249147ee8ee11d8a117c6f642f5809a1c8c38f82f50512183402082891cd221c47ee92451d5e37a422f87b51d2918362e2860c89971c8c38f82f487df182c94394bc85eb0bd4a134289809a08bc75342238d2a114a026c04d00a208f2026ce81009a18542f8837b06ea0cd47268ebb09ce2144760404d83a6174c3f182231d02013402887250e4616fc74a87230e4239342f682891d761c3438784af09960c241f79247247e4fb2144c7e51c99088e1118e81009a01440e98dbb0ba620ac6d58dad06fe0dd41bd85f10bde0cd46df82a7051236f2415c7e31b6636ac39287230e4216fc4158dbf0f660fbc265870c8f6717b402787230e421c343d9870e905736ac3f2c37506f61bdc189833513851f8e392872307c64f5238bc4131d350c561f18ee6845b17cc11e422380a2181411e406f898e1c5a026c37b06ea0ccc028837f0a3a148c11e822d0fc6176c30a85ef0be60a9c26d804d1d1e398c73e8e271df20c44101404d9e060dd41bd8333044601341bf8375054e39b472882891da101361bf8375054e1c840268e0d1cbe0c5425b8cad1a1e199c685404d80de0c4c3f2882b009a3894656828f1c1d088e1bf8375054e0dec1998e651c9238447418e8b063212dc111485186261c7c3908cfd1a361da468e47e383a60dec1ba833300a208f42e9822d0e4a1c8c2df837b06ea0ccc7268ebb13861c6618983191c21139e38f87210f050fbe7518db108163a52116c7230e4244da111c28f194d01460288e5b045a088c1a3ce151c9a3a041a38e68879f2b5c0e28a6e80a305ec0288e5b07673a8c2078e9a85130c4c101c28f1959019e74d84051d2901461188ea71cc246c4892822d1cd2014403385e3248a080c70a804b1f323f746f18e8b1d0e2f0c22f8e82840749142f182891c2237741d98e270626491c1018e17051e117c71243b3a54a477c70b42898bc63e643f18e8f254a477c741405180a2178c0334051844608b47308e6915e221dc42891250e461c840288067248a081c1848289076617f42678716876746c48928fdd040e0c24391872107661c5c2fb91df1da10ece25784cb07de3b1c27385811d890a2673091251fba08b41448de31d16117c3da8e82851339848928fdd236201bc6fc8ef908be477c769406784463932028c2310446398473491250e4a149c39183810a3a145439081d300a2019c1f185fd254a133c9408ee70e2e023c2eb81e9061239349228203050a37a4a0e86c11569019e111822d1cd200cc0e9806707a60dd4048831d13963b52028c223045a39a4028806706f60dd419a872107a60a247318cfd01220c7469186fb02ba347a144c04f1da607fe1898cfc80cf)) (q (ReplayFast.packedGroup 6 0x22e45184c3b83e63a9a3abc7570d621e2a063c3e50aa6031c2264b3b87c60f942bb80fd08c51f9659d88c6883f107c3f248b98b6e16c434681c11171237661d88dc917322cc0e388b8883f0f8c20f8420989f279c3bb8a40883f16c42d483e3083e024430f4c3b88e2233a00dc9d1039224ca00ac57507c600541f2801b2376118261bc40d1e3530ce3ba8f0c985b44c40d794389677072445c4b1d82863ae22ddc3ed224e16ea566c19b159927b6299853113da03fc4e84b038c964d3a508c5330a622842305c3e307ca15d43054af18a6a14c44814a5d85764bac52e4acd8e42482a559c3a325c103fe2a880fe95270f942a980bd089929b697593970cb5297632d934e83670e940d945bb8b6216ec389870f148f0f241344959811a108a49cc5531f4522161c6931490ef0e4c8a289088f5715cc72946b18e3e06642aa913e86af0d5c49c461387c61eaa07fc3e526050036006895910ee1652006c9590b6216a430e8a470ad225642db85a907c6005400683e500364694210846310a216542a385490a8a198c3b1865701961ac407f868b14ba184c44288e694bb16a4006827d1eb6258611881f8910b25844428895114622e49b988ec910b2bd49a688f48d6300348d285450036291c2a480cb0b6e16a42a386570b2a1d8c1f1842112b216c40e0861f046209f447389610d62221444b8af5122d1ac62ca88510ec6198c52389590c0a237455a86b094971dcc4f34a4792b216c42d483e30c3a187c04784209477005400691e9010526060cc85490c0d25de88b86589117222c520496192c2281431d898092c318d431b897692b317641f1841f13f1170e2e1904c8fcb27e42ecc9e70fca28ec2018959080217644b0907b07a640f251bca37207528ee1f184010bb21f944ac903b12c228de1e9907892c316c42d482330c45256e1eb83d9205507862e581e092b30f8c4ac909b081e425a4acc409080642a23f2c5d907c6256c4b08959045608cc81f907d202e1f9451b94c307aa279a51bc68f12b21aec35e90b924fa42da515c54727151f964b087e512b1282e14792649037179440d49c38a1e443a4b0c3e32131256e1f19099080216c42d4862312b3429c20290b4925751dc2058415213522362048f1e8bb3176444648ff8b6e16c42d485bb11fe28ac51b8765147523fe47f876b0ece291a47fca4b0ee22972446cf1d07c6429c2039098911718d45054883878a447a43bc6bb10a121d62a293c890a315a4549482b8ad214aa40dc04f051e220c7ee47e5880216c42d4861c8bb317641f18f1908063c6a3dac2c307364c9a3d9c54126162bd23d5c08d08411e3e2c58589227d1be61f183e50aee03b4231460f8c1e295a309c08d119d183e1f183e5141611c42ba8a410c1719e423046078e4215ac89f45d987c6104420590968b8b00bc21345c3a0be12dc7d6459d8b4616b432d44ad8b8e182a20ccee31e210fbe1cb86370a661cc21a3cbdd09c22f6a1a2c057020205e45668958865706dc5c342f38a86163a15ccb0314d907c647f892a834718ac9ed86568127147428a8ee4809b07c43d58ea71d36068c34f81f10f560134049882a84bb178c35683ee8347068c0f8804d0f563bac74d809310a239e20d1c1d303e2175c4e587ab009a024c753825d1cd23934020888a809b068c02687ab1d29013602681f183463a52026c04d1d4e07c412ec3e30e4a1c8c0e98eab1d5e175c2fc85be83e33a6c2ce809303a61a5c75585d703e2272c73482531c9a0a3c7b0422182f6531a026c25d1b623a9c049851d06ea3abc15c8e9b012601347268e690d3e170ca66845f1bd101360e987230e4a0f8c2fc85bf0bb23a8c75a8e9b0d3e170c02c8093009a12b418482f304420cac70a8ebb0bbe1b2425a860685e73a6c34f859d0126013430788750ff20d1215cc41908be0d6212ecdb11d36198c318859d012601340e980331d4e39a436085c300b21a4c33183e306fe0db41ba8515043609741558de9153a5334726425d820202648f5801f0252443a10dc63106fe0db413f8dcb087a097464241f18e4a1c7ca3a41d18a4e47fa0d1c59d0126013474d81a31c0a47140f88ea70bc217140e88dcb127a3aac34f860b10e221d48d887f91cd20d141a382f30b463e9c12982b9050a477c9488e4d0076086a1a2ce690e3e2cec740404980924a420e8ce69014a07c402681a31c0a471401c80930fca0bcc0e8825304ba4da475541f18b3a024c02687250e3e074c2e986131d562bc432b41d19d023ad474d8ea70bc21ab43da9294834716741f48093009a1c941b685150e3e074c08f81d11d5624f42eb865f0cae372c0d982531cd22bc4753947d0d1e1c7c35c8ec1068a07c40d18b1a868b1c840d18b1c83e31da47af82bc83a3047c74d859d0126013439287230e3e1c840e986310c263a9c2f085c30d3e182c438834512b630dc6168c330c762fec36081f11386475c75d81d11c9907c6049804d0a2a1c7c29185d903e212ac4468eb4868b184c75385e101263a6c1f4804d08461be42d185d90f1e3aec1a287b31c990d1675a8ea70b861a7c3058877101a206c7f58e8106120b841a2478f8c263a9c2e185e101263a6c34f860b10e216741f4804d0a4e147438f872103a22acc7268bc708c51be63098ea70b8617840498e9b0d3e182c438859d009a1c94391871f0e42) (ReplayFast.packedGroup 6 0x104c03383b3040636c475a80590dda1c543c184e91fd21b02111c00d1d4e01347198eab04b6172c74d86ad0a2a149c225837f06da09ec392872318f231ec4b88bfb087a1b042df94cb1b96475c9168e4d299a37a2101c04d1c66172c0e7871f00ce0ecc1448ebb0bbe1b243048985192e308464341d19d8201341bf836d03a217d411486250e9209ec10187f51cd201347198eab04b6149c28e93451511080e76081d10452189435d949483a33b04392837f06ea1c840e882030be6117c35d82a50d19080e1018e6906fe0dd41538eaf1c9a0a3c60642038406147428a871f0e4208cc4678717044501ae0208fcb00d5088e1198e731ce239ec6d68e7908221a4c4fa88251ac1080e026837f06ea0a24910822304660a9c1018e471c5a39f470788911b59080e1bd837524420cf44658e4d11ce080c77c88d31b7d239e9108e251b52234e01387de8407080c6de8891804e2242101c3190405232e1bd8375067a013471f8ff11c56390c705828f0d3a0c644c68cab104b185c3f1422385120dec1ba9221067a17cc026837f06da1d246ef827b1cd238cc1bd8375067a393441288cb00960c648658ef904b6088a465ce2511963882412cc0717f20a3c4694717809a39347558db11c663abc12d871683a33b0446e8c2f0466074439285270a3a1c8423085ef0d1a2094471c1c106392376617862491a7013471f825b1de1233e35e87e78b1e1e020e8ce510e4a1c7c76288cf046636cc736804103a2173c35e8f350cb23b4412994c483a33b14736804d1c6e1c941bf836d0e4209ec76686a704b61f9c35d85ef0d1a2a9407781d0919f39440268e3706fe0db41ba86251cda1aec35e82a71da209ec76688cb851e096c5fa48c78be21c3245cc237183922ce2d1870c9117045c8a08365221d1d2e33c874a9107003413f827b013245f23d1c24508360efc1c187a30006016c318803d04f521d61bb836905f91be637c8e3b164a07145c94851801a02bca3047e5801a02d47fd47ab801a175c9f5403d801a00f4041478f9aea1dbc6954757a16e3d0c21e90a680432c245e7802116a91ce6592863916cd1be637c81c703922c7a37ccb0503962e32358c4b7212d00360068a310d62279c0e489488d631be44714613a6864e42305c0eb2781181e42088328bb315249d245bb8ad61d6a2dbc5150a3a164a2d8c399034916a62ae899c883f02ec13c43e78ece4d321f2c3bb23ed0f8e07782a883e30234086401b880a104c78c400d801a214200ac9770cad003600a801b1462003427c89f8802b0f940f8801b146215240cc800d002a0f8c35d878f06da30ec0c0910e87cb006c518935f03e307c44f341f98ec64ba20f8c8e30df2245c0e2894880db01b41eb83d320b901b684783d9205d006e00a86630c1601b40f8801b07ca15741f183e7119e07e4463853107621d3c3f281cb115a22cc42c858709ba17644658da50f56234a1f2c1f100da0f943b7841f14222bc49a489fc87cb00541f289ed083f1be400a867d003607c42ae86630b6222b442c8587083e16a22d8d37329521d3a2d4c587063a13742ec401b91c61be44a4858503e2198c9b988a7112e071c0e4801b08da0c74471801507c6023421186bb0d6e04342d4934f293d16a6528891701764d344b7401b80da006a20fc4dd0c250f9630589e70ede295a0fcc8c70ede23b207fc1f904f501b61f2806d28ce238c37c949e818f03ac441406d818e005407f806d03e300543058a56818f031c0f880150c9e18c407f860b0cc6107c549855311da239c2d488a7112e14cc3988393072e44c44b345a98aba005433193730e9e0eec33e8922883f246c48c88f511de14cc1cb841da85e4dca063c6f9002a03fc30580c7002a03fc318864f083a239c299841f0e6110761f2801501fe18c432781f1083a154c22680a50c16225444e88a30fda16a44c589f1271e3a244d245a9802a198c2ae874f07620eec33e8990883f0e341cb896e883b005430586631236246447a855d0ece14cc1cb867d0e6223e444a83bb25f907c644586f92939031e52b806d8ece294200ac06d083a1c8420f80150ad6031c0cd878f0b75031e9c980c710ea260427c831d03e211bc4818933038a27420f8c91113be07144a140c78b6e16a431886570a8a000c303401580da10742db85a9018e1ac42d8801514da07c22d8cacd0e7216c2358ca3107ca51ac46e857528621ac4a4f40c78f16031a307c1850219031e51885b70b521d5c3078659018e195a3abc41d0b6207c2307c06d083a1d1c1f294670c1d01b620e806d13021d5c5188c4f216516c62bc85ba80db238c37c81f111c6290420e841f0df21c849c985b10b520f8c27c88b90c3a0c74036878f216522e65258a509117072c463441d883a16c42db868d11c62cec1f183e501de4a84231844d0ad202f40f8441d8b6216dc34683e307ca10742b4846301de238a20ec5b10b6e1a3420f8a05111628c459d87e5167603bc18e841d0215222e5028a310b6216dc3468b3b111623741f189590639222e45c88ff0b6e16a432b878121de222c5284a05917223fc5188a050f0242ca502c47308da281245cc5b70b6222e42b4850f0d1a2cec51d81f10b6e16a41d292eb0cb630b43a24a3b8b6216dc34688b90ad228c459d87e491731c7c2d885b70d1a0f8c1f284630d6203bc51d913f0a8e))) (q (q (ReplayFast.packedGroup 6 0x23fe2dc85ab222e0e8432b947891f3022c5a048f58eda290a477c3af0762253a476c7690ee62922473cf011f06101c7c248b19186071445848dd83321c7c1d2914a919f1da452648cb86ca0cca45cc9e30ebf1dd4526462f8c7a22e43af850f0a3645841b4862e91730d941b891610a2618ba382c7050d19224604281e70469223633d876090f3016c03192a090e72b9c5508aa50c6a2aa2438c88d1e3121960078005019520e62b783f30de11c6600780050e312096161834b06011fde38d85391021142e28584408fcf15b42f147ab878a3f4a3c9c0ed14f91d461e280eb03751d2615891b48e3315b422980e503791c5e2e891648e2b037c00646e58e0a1bfc033463f8aa21b9438f819b0aee37cc240842d08ce1bc431f92348dfb0fcca4846e1848a45c415291490f5609e234dc0ef286d1a362b8875a8d0f0e7c3a0406f8ad6151c3ae806f0ebd1a0e2a493708cff1a1433f806680f7021c03d801e8ce3026401a800c8cdf447c321c365036119062a3856d074a443c78393cd1fa606fc04c800c80df17dc8b0862b00dd18fe31585f900cd18461d885610ea212fa304c721079245022fdc47d0ab612ea2f1c5450b2517860aa815f10a1177e2ba84310cfe119a2eec71311261c32006c00d2241172e00686428b8f00346f745bf801a39fa293c00d1c51148e00691d88a3b003489744e9801a3792273c00d1be912b600691b888a70034733444b801a478a1d9c00d0d050dee006868686b300343374345801a470a193c00d1da90c460068da685ff003471c42f5801a0c9a078c00d01e10a260068adc844f003434d4223801a1902110c00d0ce105ae006816a843700348b94217801a4f1a0f9c00d0c7d074600693c4826300340984113801a4c8207ec00d14fd031600691e680fb0034370406f801a1e4a033c00d0b7d007e006801e8093101441c804880a300cc4b040238046088c03e8051018a019c0bd80fc80cf019c1ba837b066601bc75d8e4d0e320dd41bd83330c0a013445c40c580a2088c3028023009a08dc61a40519d82008c111807d00a203140f980c504461814011804d24650316760802300fa088c28e83750442181402880c481eb11f4032c53923e90146089800d0c021f84032837b06ea529c02884c7066e45a430281d5009a0dfc291823f055603d40c0811d0fed044e1bd87e1098e0dd430094a7066e45a433e84e681bb1bf419b821680fb3a8c006821b00fa075411180230a3a0dd406e82f50b8e3a0474a85e1242621cc4388879230646c491791a31786298c7028e151b6200c40308113003e39a48c281d11b9503760268e3300463a0403e81d51396086c0118227009a0dfc1b68eb51cd2175406e825b04f631f2113c04d06da0dec36c82df05fe338210dc3b3044503762ea8eaa80fb088c03e80dd04461814011804d00fa08ec61a407d804601341118605046e089c144807d02e61a3c10d831107a638b47238dfd0b8e178c9e991a2843701341bd836d05fa086c607407d86ea013430282370a3a0dec19981bf06b201f4188c3451d0d01f603e83111c3a103c70d43598a3a145460b8b7f0392163c60c428986ea008c02682230c0a08dc28e8ad3004601341b6837b05fa304410dc28904350d162078e848513145438f852304bb129432e42279d82147428a871f0e421f9a111cea700463b0439287230e3e088c113934709ce1af412e8e6905120bd474082df1d690bd60268e32851301341bf836d04f62fdc755825b1c6509760068b412069089e006804d0e4a1c8c1b6837b28e2089c3f185bf0bea097411a862484bb185446e42278b66525a111cea71d82024c76084e70a4e1aec28e84610e3e3b04390878509e23df210dc04d043638bc72082e11bf5086e70482df05c637fa101c5f504563faa0e8c09906b103f674d84131b61037617a8413082a3b5a011c0231cd103160338ea680fb39542078e56804707447538e9b01ba074476086ad009a38cc2e3802304a609646e580c51c9a01f46d88413004e097203ece4d009a38cc2e3836d0a2a00bc03e94cd1bd20404907817f221d01f6017804d00ce0ecc02c807d0202139c35c9494818b0134719802304b2372c0628db1005e089ca67818507660d12062c04d1c661ab428e837508263fd474a87e1063a0d640b680fd22d1008e0268e330d5a008c6d88413004e3dec432402386fe0db4026820304f238cc2e386ad0a3a0dd401780231d5e086c72680c51d2a0164111807d02f20ecca6342238202114c6f4421b801a00bc1bd852303aa05fc02b94cf02f204749904023801a0dfc1b6804d04f200bc29186b90436008c2fd8227239605fc02b94cf015a184210dc7250a3a0dd438f87210d1a068c2fc86f1017e014ca0f9204804739340268e330b8e0dfc1ba8285054a117c74a80670045080e35682031b62086c0c283b284370dfc1ba8c7b17f61ae41138eaf1c9a0a9c1478c58840701347198413004e31ec43286b923063abc43985dd095903760e88ec1009a0dfc1b6827b1c663aac12d8c7d0406168c753804d1c663aac12d8e9b0d5a1454293844b06fe0db413d851d06ea104c03383b31b620a24a538ebb037e38542ef80dd1bd2117c91686c1043503760db8b7b01ba089c72642039d4e01347198eab04b63a6c35685150a4e112c1bf836d04f61c8c38f87210446) (ReplayFast.packedGroup 6 0x237c4a485471336280a461c8c3076223bc4d1891911d1230e46189ef077a0eec4938919131d266e2b69218932b27a431d89cc92eb0e7415d497181da19ba4abc3a513cd252e51981c91295248649081c9132925561cb934d0c764b6a467c8cf13c522e633c8eb290a70e74429475f91721d7c4eb41e983d22a32106c20d282518ae362862b0d8d07be0f785be927f270c0df41118e6a044248ec1e104b62cc2240c4811be5244631d92b8921b4e444ba84a110dd23fe1d2947e91f717442e7873c8c8706f40dd850f0c850dae0ce811306d503d609380f491ef30a458c81c5170d1b862788181178a1c32152c3bf048a0a94109871f07461b84089819d27611b861d1871f077e09141b591870dc122362b8888c8e97066c3a548f18c424bc246dc14f11fd17ee26f85fa8c1315e4304488d82c65002307c2b30c1d18be3bc862e8c83237432043ef878e2232144c371051101462e9805085b71dc41f7425f871e0b6a12bc25f04ad0b561ca82d4917f1c7c764429b8e3a0a6a458c19728691c5609c947a8b8f0d642e346fd86f251a21b0c39926cd0d4e1a983608c1f0e5c72c43218b9e0c82174c04d05d10dfe1a78eac86230f0c188428986fe0a222d4c12114f206741fd8851235d0c1e2b886e50eb90a2e23f84eb0df90a1e3bc874283b30c1c38a912c80df1dec0374089930602240a7c95703b10226143898303aa075c0a7808906ca0e84980828a811302240eb81d304f202ec46f4089a8f2193c0eb81d304f2002c00c80cb051624644788088829f0a1c4c188ff0c1e053c2d4828a8c1f23fc0ea81d706ca0a2c15280ef11fe16a69e788b0851723dc4c781cb117e2652143c98303aa075c0e9828511b6237c20f891d121a277447d819512aa07640a789e9070a0e6c38d8541136616a413e80a5017e27344888635112a227c81390070f3a0a1c14581a505b2203a2d4c1d9029e27a40e981d7083e23ec4ee85b90b5618c413b865715ea2254451860f0112275ca1885a913dd183e2a289ed0c1e4c620ecc3a313360762486c2b51396243445f81c503b2066c49f491d83a6075c4c188df083e24744df89e292af0e8c4ef491d9306237c0e981d7083e255a46dc8db11bd22c645a88b1117e249a46dc1d703a6107c46d8089123a255e97c88f0923b2474a3c814f0c62000c0ec491d83a6075c20f83a311e1236e0cd88db03b225440a741d983ae076430f891c91b7236c4a8c3650989236e0e981d7083e236c4ef88f10f09247638f91ac922f0f1c1c14853869e214a20fc3a1083d23c645f89e291db23b448b414f8b7216ac0eb81d304f2053ca3c475992e2278a348c4f923d9196e27c91a48c3f237c48e861f12ae1d6430f895706ca237c2dc85ab25d60aec32d89f113d9187e1b288df0b7216ac30f88f125d60aec4a8865b0d2123c630f88df11e2247446f87598eb20f2450393be8eb3237c3ac808892bb0b04396461f8c3e28323acc54714091a464f889fc8c3f24741b288df0b7216cc2d583c90ef61d644fa80890aaa4bac15d865b0e8a1b644f889ed12ba187c34849f18aaa1d142d585bd13e12836506895e940f151c5034a0d923a28342a38788941b247446f8a078f1228164b791a4940715b44b7858e93eb27d44af496f8b6616ac0ea81d3011613e44b749fd93da237a4fac33f13d925464ae82b712a125564ab895d056a255248ec9f512bd23c64ab895d11e20ad40e28955123224724fac8df06ca279c04589f493f313e42ca49f591be042c07692e9011127c6904942893db16cc2d593e51682023c30e49e791be16e42d58a5c85cf0d0416082e693bf1934a3c429783aa075c14b49d189de46924d1c3b1075a268a46cc4f11dbd22d645a88d90392230a4e5c90d039628a214bc3c7052d271645f89bf922625260e58a2c919f233c52948bf937e22fc27885670b6616f44a492dd02ba1c3c26a851123d925264a48912937f244c45f8a47129122fe48981c5128a22fca1888de937b11bc18e49a58b6616f48b5939f1d71266ea399478932307540eb8963266e22ea4c6c0ed1fbd22fe48988bf25ba25260e2894490a707640e98852917f22fc19f8948917f294c46788bf14421e444df48bf919e244c0e28945115e208445388970762244c1c583db149a22fc47ac543131922fe48988df225223d40e981d715ea18c488d80ed117d263627a91ec917f3f9c3d5800b003222fc085810902f603442a291ec93171df41ad49698ad6355a429c2fd027a214a499c93312d12616277859489470bcc2a184a2930314cc61948db8336236a4bfc55129610a5e33d82a685230a5c148900a923307540eb83c5123125de38e82430cce0a6a4bac77b105925c65268773147925be30e823891b71c841e4914a8ebf1d7c516402d805a3dfa0d9c555036522ee46188bb056e236a4b1c96f12c6263c15b899a92df259c4b582b512fd259e15882b313b925863b2899c8f8b1f1496349598b7a16cc3878a070c76432c52989bf0df628824a7c94f130e25fc31a8974929f253c52186391419253e31d8637140525264af894391f2237a499c9c50c6e26f2491d07504b6402248dca4d11eb23d44d9491981d60a9247ac6df14310226a2a808886bb227445087ed10424c8c1ae83da91db23b447a8a58922f27a44ee876513dd24464d389dd27de2732481c1471031)) (q (ReplayFast.packedGroup 6 0x50cc0e0943f0c2120a63b68a548a53031c237892d2862232227fc3df09fd031e41489470a5212bc470856d018e236c42589e50f2650cc0a3861194aa268433386108a53238446d884b13ca23b429685450a92151c29484ef01da214a294c3df144e27fc4838a250eda18d41c58c1f113a20d4223808d014a14a2476c9d1144523a627789d111bf165446ec5470f05236e41488bb91b6251a425c8bb1096236ea1888e0909720a4425894690a70fcc44c484b91b629544708793028e50cc4f288dd09de293c4e08a230ac2214c4258769115a1e4246ec8e10f26051c076943313ca263444c866307e618461f083dd1382288c37d861091b7266c51f48d3871a14f431a87732616307a467c2c306962662461c3f31bc23e6c35d941c917f4d3431d889d106a111a45dc829128d22d62b685490b25222e4e9934911f9220e7f2844090a70f841ee86fb097d20a641489e490a3071448a4829838a13e48d285491229041604681048f6718d457a44ff8c6a1eca037c3c300dd126e966850c892f125c27f849a8fcb15d477d42e9a4de0ba43ba876f1b410ba693787e51a9d09ae13582e88fcb1d9c6a847e3848a0d9c164827b229200dc00f440da18e103485241318a9e04c425547ad87be0f84408475f877e4aba3acc05f11491c662a387448ddf12b441480a28dcb04a4256467f99d235e436f8d948ce30e248ca46598aee10b42a9821b0cb20dd41b681bf001a443a32cc199111614aa31fc3a50f59187e3188763269d178618188270321172e1609154855f0dbc15745c7817e39aa152c5692531002e00582a486d7002c1b5430780160c1a2d4c00b0b51076600581d88b7b002c33845b9801618fa2d9c00b0e3101ee005807a8b57002c2f04523801619fa28ec00b0dc901be005806e89cf002c44144ad80161f92229c00b10a10036005800c8897002c2e5440180161f8a1d9c00b0b8d0dee0058dc886b3002c291434580161472197c00b09cd0c9e00588be862b002c18a4311801612b217fc00b08a50bd6005844a85b3002c1d9429780160dea12cc00b06b109560058344844f002c193422380160c42110c00b05fd086e00582f481e3002c07842178016088a0f9c00b044105ae005816a83af002c10d41d58016085a0e9c00b03e5074600581d08263002c09841138016044a0d3c00b044d01f6005807c80cf002c033401f8016007a0a7c32f0e8103365678a69038a29ea035c1ab035a0d94016c50f037d00762b580198a92163a009c5491011002e474800b0032007446f802d0af6075c0e9841f123201ac009402d803a15ec00c800b019a16ac00c85bd12be23a400e88df10a61bbc045857b0ebe07540e98fe1201e3c5483a8027008201a448d87a5026e460c01640cd8f0a23bc3c540898776448a035c9e30562267a00ec00b12be23a45168549003a0d94887806b03064aca035c1d503a608d40c092b2803b15b40ea81d3037e47b474c817b046900664af88e9029e187a009c96b130e25ec3ba8088801701ac4af88e90b6616ac0ea85bd03a6069c009877910a61bbc00e854f035e4ebc09b8e4502820d9400588f901160d3411c87130d7609643b0400b852e002c00c94071172033200ec95f11d201ac0d380130efa22d44af88e900d6069c009877910a6246c2d585bd0dde1df414b876303aa074c04582390d761af4a60904703aa074c044801d204a401479788d3220500764ca82b11241004e2d985ab03aa16f40e988db0c3e506c3c58853069a152437782551236004c45d896f2631004e2d585b90cb241ac49992e703aa40342d98013003a16f40b887131f620c6483941a7834e053c4ab41a78b5616f442986ef034e39144d281a7035e0d942d585bd10a61bbc72281370a9e16cc0ea81d328360d34389875d04b3146425541a78b5616f442986ef0b72074c48d81a711b619643ac91072012237483a41a790a6246c2d585bd0dde07540e9935f0ebe22d404582d9047101ae4af88e9034e01ac47c935f116901ae2d5895f11d201ac0d3814f0b7a214c37788cf0b7207540eb81d3069a096445a841f011608e416c891b13063914284865f12b2252c4f442d983aa074c814900920ea3ccc04480270fbe248c88486b7220d09664af88e900d6069c2d5814f0b7a214c37788cf04aa246c86a41a792be250c4af88e900d616ac2de814f069e1e14377854904aa069c989910e84ab152427a81371ea6129a0d3c8df069e053c48d83a106ca16f42d586ef067e1d8c0ea81d301164ed44618239017a1aec0d392ab133e26cc50c8983149a0ac443b41a7924e27bc0cb871d073a269c4f4896b070a16e42d581d30cbe27344ca934d20d6401444a825904aa203c7a682d9034e3e42035c8e90c3e1e0c474895f03aa074c0358239011616ac2dc88db0c3e196447688bb116a41b4a64894e80d7257c2d985ab0c3a024420085ab0b7223a446d861f0cb223b4035906d129e244c4a2c0bd0219244ea6488b480d716ac2dc88e911b6187c32c88ed0b6607542de81d30112259c4b188bb13220d941df82bb0e1e253c8659007204e3cc42f5806a91bb096c044461f8c3e23720a7c3a50aaa053c2d581d50b7a074c00c9349272a1bcc47f882d24961af46ec808b047123be2d985bd0af2291c8938713206523a647489e285e713d417948e9938a244c0e2895f128a) (q (ReplayFast.packedGroup 6 0x20bc48643f582aa057c25643dd921e25320ddc6d712260bfc0dd435f8c12222c24d9391279a04a425d83dd07ea24d44778919143e26e438e89d30df61dbc1af43f5a72245643728073023e02941f083df0926210c41a84b912622144223847108da18c44a0892d01d24d3c1fa9493084512e69c8915901564f3430843dda72204a408f93cd018e0f841ee8a151276124c4778919107a28e44dd88470ac21bec25c44bb818e241450a85371401126e06384bb0a5a13f42818d692262126c51a44bb818e0f841ee84bb023e04cc09485fb129a28d450e89131232124c89689c7107a296c42386fb288917ee25d81290266047c1f083df0e362134249883d1086211442388350f3e17ec05280bb120224c447e891e920302ec05280c7121e243448d8a008bf704d40948133023e031c2fd893b135e246436f89bb05ce27622fdc12902660f742fd8147128e190e4898642909b031c50a89351226246489689b91202287c37d835e8977031c1f083dd120e285450e893513f6156c48781ab00d6274c1d081470eea25e425d884d2699241e0638907146a280449d892312362762491c0c707c24dac0d589af07421b7c4be8921892246f4479491b818e0f7c05280b5015602ec17f897d0ea218ec4cb8447176a4e3a483c91b129a248405a80ab120d24864a881aa9237156c1f083dd121e4dac0d583a11236212425d814700d624a449287750fd1246e1f0883f112e124436f89ab135225943ba934c921f029405a80ab017622fc483c2ff0f2522fe1ef8929123e24c43ba88be9117182448d888b120b14bc29889fa9117182448d8905121e20f448383e12722047c24981c91115243e48d89050ac6065c1f083dd07be211c40a84bb121e4564483490f921e4e44483490f8dca0f74487491b920a158c0cb80c707c20f741ef8a35142a28048ac93910a6e1b9408f8493107a211c40a84bb121f3a4c0db805f1bcd24162b18197018e0f841ef871b120a44c49b586210a5a029440a882f121a07244be88fd140124361ef896d11fa273a482c563032e241424dc0c7142a126c4d74609818e154c4708509017a44c48ac8939281604a4377890d127628d43048a15135e065c24d490d823e243452789290eea243a377c1b106ca244c0dd866f02b21bbc17f491381ca244a48cd3c102d2244e06f801e921f0f8449a8065124924362ad8905120f07244f54905832e07244e9849b135123b61e280f103751fa629c88ec8c13154c06385610ac628e449d912d085a502c304821a89371c6c1f083df0a721b7c24d47ad87c20f7c29787e882d303940b4435f8ab60f841ee94450f5a1e641af9398920328743b38a1e91fb18ec22346ef8a361bba47cc0c7145d23be9209159272216f4896485187c20f7c42847ad87c20f743d648518a6e212e2208607092514a61ef853d26164d32063c0c713c914368d5861c89ff44b422f9458818f031c504854509fe29542b5858f09fe2954470850d122a50c447c450d89fe29542b588e1018e28242a285930ec64e4c52784dd07c224e415d811f073a26d40328509143513fe47080c714120f8427f84dd0a1a24e49cb82bb023e293c1ce8769136a0194294450d89fe137438e83e107ba0f7c48a819509e214a4511853b0ac2143442087990926124425d84b9023e049c36c81470dee1bec4da89c105860d2ca5248299c7a229a27fc0c723f62822063c4ff147e031c42593068b331df42b5867922d616642c685970bfa4eaa063c0c70a86212c8d240c7818e286a2c8c5470b21031e29b8851018e15b48938a5511c250fc41448ed87c2234e48486df237d031e4288a1b11c2031c4fb943f11dd21464698a1b11da2142477c4e1144523b62a480c713ee13849738a2290a321444a348d394aa1c7427f88d3142e25042b288ed038a243a476c53707c20f7c0cb8815107a124c08f84910a922b7c9c889b10dbe2912469c84b11a624d40e291f91209234e29b8a550e3a212c1f083df128e065c2b28815107a2254249811f10a215244698a4f0ed2242456f89b48b231dfc2c848d38a92065c1f083df0efe20b436c84911d4220f440a85590b19212e4258a5511da245446988ef06b623e60e289468f5b1eb48d048ef89fe1df451f48ed8026234a46dc51d22d5234e27f8a3e909713c44254853828e1e4a425c71d09ba0f841ef8a230ac213d450d853710524b744a38197038a205448a883d2736124424989b5023e1b7c9c88a4e9053288c2b087470e3a0f841ee83df0e22270437d84b910923adc40847e99f2e124a27fc82909fe14dc2a391a50a5313d450d44ff89fe065c294856510521c741f083df102a20bc3f48441014a4564428482989fe214429487470d1e1e0c9af45298fd220a452787e90a5229543bd90b28a532954294856b0ec64d3c318882d0db21fa4425854907c20f7c29b843f1066210424884dd0b21212e4868a1a90530f7c46947e989fe06d406389bc8a53214427fc4ff122a14a44a38641078a151c2b680c713420ad49e69391074a1c7c0cd83dd035e04a430882f5001e10cc0ae852b226a40ea308c12906210a6e14d87e88a53293c4a3856d09fe031c1ef86350ee614f41c68c1f113a20d421f844708de029448088c90a9225c227fc94709fe1dcc4149431109513fe3088529286213fc425d39311c918464708793028e) (ReplayFast.packedGroup 6 0x2f2a45bc6df1751222e0e48ad6910311b48cc485582ae007a428c92f15d121364268e1315ad213653287ab108f09a41b7835502ba03cc188861127092116134836f02ba1b5c17a48438596231a41cd3b3052623fa419c20b069a4ffa417c73d0db20b9a3f4c1771fcd19061e286408fc745741c383ad04864f446b540c18182007a3e8c3bf26b10cb619686d3256d03c61e2824507421eac3e888ed01e20bfc8f2911e8fa3054c094893e8433086445447c38b4e4ad23d6c5490f560e840d3910f001e18423d5c3a128451e7e90b88808f2b199c04447318162144418882ff023918be67286df1aed1826304862e87bb0f1c58e40b38aee502c2a983dd14fa02cc33746ef8a964d2a359c6350c6e3202336c723230d18f608e801e84131da46c640a981520822317c0a910a9168605485a08c1302a43ca45fb8eb244322eec5390dbe1cca281c77d1d71097e44b871b281246cc281825e8afb373c2ee455d878a1eac0df815301e114a641191330ce11466053938e8977085c3f1402da3a244c49b581350a2202c417f802d06de047418840b381660bfa25cc38d0ee60ad4359448f895a508214ecdaf08be0a72223c3c30e120e12054c0a911f2072c4f244418a9a01f439e43f7814a18c494f43e78ef2506475c43e1890a37c2063c66d0c5d02a606380a9145d0e162ba844686bf11fc41c842d22de16f48ce40a9922a02a41af838513c90f7e1fb8420870b14a4470849b0bf5030e05980c3003d0db62569158840317442e788fe83b30feca4841bb835e0d9413440a981524d2452740a9837614cc38d835f07c20f7c2be81d906da225440a8197070a080422084df015218243778a4711d50e1629983df07c21c6c1af857d03760db444a8815032e0764246879f12a6142405484e30a310db62c1853307ce06bc09b83850e5e1b64722836d13aa370427189c886db0f9c09b85330b0606bc1c2872f0db2391424681d903921e7c2848dc106d90f9e0ec858313ca07241008455088224241f389b6888324d437788d087cf137c48489ad148e2492100ca13126227ec52384df13fd07662be85830b021eb4299863d0c6a1c6c26e83e107be07640528441105e20d440a82010e5e1b648b38a551d7a0f9c09a8e01091e050c50b43e78976286a0ecc57d0b0616043d6853307ce4ebc9b5873109764ebc4bc83a10356274c09981c9097224d42ae83c903b11eb629983e70e360f841ef8895113a205441a8197088202949d7936b0e621f0c3d689348f871c9c4da86df0cba3ac2398ca1f136e26241d0935b0e611eb61e482690a511cc61f086df121212668de849886db235427188c883770d7c1b681ba8a53288c26f8a1a8377288c29484e309be1d9c2c0873103921e7c1f381bb13e615744bc80bb03e106ee0a081af275e22f448f836706ca02d405581ba8f3f27ec49888cd0ebb25440d7473193a6273c0a083e712d914a651184e309be14a428cc55d119206bca0593af1b4a23141b280b30a32120c0e4801f23a622da294c0bd0dde14a40e493af13a51bbe49c80bd0aa61bba294d3af0a5102a6299871b07c20f7c44a8815032e24dc05480bd11a902a62a980a911aa1bbea0581290ddd18f61f083df087e20d444e82010e61157646a84df11a114a649b84df12690db63b3855d0a661c6c0cc83e107be14a40d78141275e39141b2838506da029436c82690e5e225440a8197024222fa294c35f09ba286c272852902ba09a424d83a90c7a1d741f988c88ebb1d9c2ae84d70dee1d3445388971212230232cc09903123a7c017801e8c7b0d540ae813526d63d640c4809900f627da294c55d0a661c6c1f083df0c7a14a422a936b014a22dc0cb88150b0220bc22088cc8c7b137430985298c121d9c2ae85330e360f841ef88150a51184e09a8f5926d612b40b08073031118260cb89468a53225425dc909136912e60e488d1126a126e3048355026604a448943e78c7614a21eec0f30cb10d7e1af8915097623e41ee8a2311c212e449c85330ece157438e83e107be182424d81970392205444a83e7070a0e84398896d0c76273a1f3c7670c12126c29983df07c2157438e81971022229c9b98663102a217c2c388951272443c0d58513017628241f3846d235225ca24dc9390a661d9c24d81ab014a02ec45f449b92720e7424d89250fd224d2304c15d04d20d54035836f06ca03948879447095912e63b3855d0e8e1c7408f860912a612e2304c727018e18243c28ebc8973274c0e48133025224d4489835487bb279425d88f9122a0d7c0e483dd144a235425c893687bb157438e8613129a22dc9c89349272e047c49a89310f5a3a741ee846d09e60c72309c15d04d20d541b783650c264e44035910f11ca02d4288811d1225184e0998129043518261f083df0a723e5c1f08539092517ee0e4894689fb1de49a7863d0c8a236a25dca5511f222ec0e489e48937153c2999441035a029445f44478eba1d8433c878a82cb4d3415887c2825f121c0b2812f0fa10f7629883df07ba503422043dd87c220cc420861286bf24544708609018e0d7c9a48141035e4ebc1b38365016a02ac0dd83dd088e283c2988a34888f031c299853d14010f7605280c707c20f7c1ee8a35140224ec4be871b032e158c31d8815105e111a1eec0a507c20f7c2ad83dd032e293c38d81c9102a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x364c29e8ccd075a0ad4987833f01fa2db40e28be9286613143c98d1706ca054c0ac8341189a24bc67640fd874203f43d580bb035626c4094801f01d2040a4e5cd8f2652255c25c89cb056a33224e5c1c50f162da4a208621138f19fc9bc41e39376169464181e31b26253c3c38c93056e41b24e0c9c720d9078e4dd85e903c627040f18c8d198e26ec6c88c8312ae25560cb824305620eb429e871b07120594a048955038a225444e8b67101e1fb4169938f106e339a4e4c2b719221dcc4e3c3d32121078e4dd85e903c52716039801e93870b0c97941e39376320c2d281e2906f02949b543db8ce20f6c15a8c5c83c736d43c589b3137e078a25cd43117c9078e77b8ef503c60f366e8883727b20f3425c4837869e42441e88cc91b2a323c5b4853d281220dc9b544b999d631849ec816519390f366648387056a46d440f8897183e3244a168d1483c7022c7988ef71dea0d3484883d307a20f344d2909107a60f0c72582230cc6170425c81ed200e009c0f187db245e000423794b6897333ac6308c9d0972090c23789550002009c91b49a59b2a323c664853d10aa090c4d249b3936641b24e0d43117c5224607380e11122007a4dfd431137926ee4dd94311b2d26ee4dd89bd838a2f924ddc9b916d104ae0958139003d26e68ac93910dca26de03991e0936b15548989349052b4d3c14a882c93670ad460449b1848e4c7a4d7c12b003d181e67481271af110761c9841c892f181c24b44399f3a10e498b48798f2603b443c866b1fd24a824d6c1131e9e0432404c77d10124c1c33c916b0cd6165c36280e92315269e31d89a7269926ae8e4934c935318ec9a680a7134f356444e49a592aa4dbc44a49a38be23734311492b86d2092c6ec487581da0422176c2ed1f291d161d186530ba21d122e1c5c31f5212d48244871a91224ac438426d84da21d24d0c199074223b24cfc53d10a9252e4a58d2a9333198c3af43e7856a2be20eac3a50aaa1de433c83e722c245ac36581d50be21b124cbcb9f056e2e2a156c0ef04160ab24bdc24b12f526561bb8369060126461a98d6a931f47cc67e421d81d608743a8407781d201da4c6c7911761262631c8d4a930f185c32f4767811e043203bc077021519de3b3877516f1083e33b820e93072e5431d8bec8477082c11d497da9362b624bdc3bf23b525e62388bea92e7091420f4927877e06641d0824501764524493866d042e07cc737497181c2039c00f4213809a084a4b7ccf1269a318a3b3cb4d0ece2d3a48dc57b12363afc3bb8d9c92db03bc33e92ca801703bc00544d781de19f49de84d692d711c422449678212042c01780d092cb18e43f74837814a4d5a3f7c471088a1fbc9a944458a62216441b844492c737ac18e49318c722dc2375c08104710eee1dd871d2859184637584a8852318441488f67051e3d8a497c1e502263b64498892e92bf18d431c8b988c23415c80e828d1ef113ae3b2914e86bf13ac1af45298ee614a2247c009091d02a609986108097012c05448558ee6215221ac779086924ce3538932907300dc41c42eb87360baa419c3bf106525661cd933289031c8c2404957923e49fa4a7c76b232d25362a4865a8bd7091420d42578e36095a1aec38906b902a62f580a890bb1dcc42e444b8a9a112a193c3a5064d1d061d683af174107463bc80c7073e1d040e885110e7e19140ea851d1be1252e3ba8d728e830e7c0e8874090ab18d4a0447c599fe4d34633474985622a9a321c2430d1905ae1c4874882cb0e340b2413f82260422097c573025e04fc05a80ab122605ac0de413f8ae604bc09f864302d6244c127468d872a065416087c4886b45ac37f868c827f0e7409f81aa849f447c1b888550cdd06ce21a824e807307ec01c80370365084e1228212843f45a410f9490929317cc2684031806600c443a9112807f00fc53b421fa2d2087a4a3c6a121dd135e36286c308ca173c1f983f90c45121624284d692870c6465544bb8c2e019a165c2df1f01084e10982cb007a0e0a165c2cb042a12ea4a0c71f0a9a3d5249fc5cf26f524ee287923c818b0ddc08e80c48c4f169c3134485890a1c3a116d169045a23f611e88fd0469129e11c94cb22e9097612e84a69263175449849378b4629d249ad0531266438434c90ea92671a5435090e292634ac413e492f83ca37dc8a1492da2d247f426b492989924a82493c27f0bae09e2492cad70eea2bf2346c0c70a3a019c339868c882b105478d492395ae1ddc57c491f923e1ddc3ba8d9a8ed71dac3bb876f0eea367a382c6850e09247e6a487711a9d1dae48f87670ed6352a48fcd4d0ee2354a48dcd510ed6352248cc57118fd245e2888d28922b15ec2f4490f87560eb4656490d8e120ce20b7c16f17dd241e29985351699241629a852f168524069e18fd091fb174c30e407d8a9a10c4219807d03ae129a22bc457098121b687a908f204643dc7c7886d1e5923e60ce925a91db1c84122891691d70e84887416f916e2f6a0b3c16f02ce007a472c4f30c3602449f848e183ca446a46dccdf1a9e1b7c69848d588da429a468c5111eb9233655e890915dd23265778afd0dbe2af2175c37705d5231e8548c37212d23161d883bb194510362068f2890ab144c05140c182c22152058c0b10181230633e93fc917f14bc2988bca917b13cc74848bb8dbe) (ReplayFast.packedGroup 6 0xe9c1c1416982d210548544169881e104478f40dd81ba0cca06fc0ef05b20aa2000c0df000219340b483cc865f01cc27983de85ef0f6c5f24299831e0bdc0c4428782be0554089426787660964a1d4169817e4c6a072c2ff0a22143c0df81bd06de0394489832f023903ae05f851e81bf323c6a187cf287e00043f18267073e492c37386e30f9e03ac06f816907620e2438e87430ec60a1c0ca8d131b0a33243c882430562229c45587390f1a1fcc624830b053250da075c0eb078a1d440f9810b279601fc17f42bb814a4ed2143c267073e1f8c15d8b6882d30004133839f0fc60a1c6cb40df85864f040ad81690696037c09583e3830e022c0fb4115822a2e0a1b1c67d07c5099e6478d430f9e0d8c00082671892192c0459437276a037c07280b903ae17dc17f86d70312061c1b7893b1d311296a5181d70949156607093ca87db0d9c465412d859204b497f436399d2350c3e78363038233221b1c7eb0e0a1f3c1f693d7071e00041218b69032a344c6cb85590c0e0b0438e876304ce0d8c2a8864b0ffe20ba1f6c0010ef2031c52383ed019e373433980670d9625fc133460b8c1633223f5c0010f9e449c3f1864b12751f8e6a1826784ce35b23e7c70513a6350a39fc56f11f2114a382d397079b35b41e68d428bef192c34644418ef2031c1f680cf0bee110235fc2b118111a36229844e8c8b023427b81908c3f03bc70c45b9811644aa25cc39526f910d6159936487ef043403a84528003350c00081c10c3d098699883f704c1000625c843500022f940cd85510e3e10b426280ed0aee50fc3c9925f06ca14ac0a9923b0b72122a25cc4350971187e21a8be48a9b022c9c64519885a1bc447c83fb08a645fa21ac4350a3114fe2ba80ef22d910d61d282bb000100e61d2855526aa00e2123c993048e04aa1edc9cd00fe24ba1e6c26725d614645f2830d1891099e13383cd038226f21e6cb690aaa0e9488791590dca01cc073810a84cf332413383db1892022c0e294ab17c9099e1338c8e861b022ca554267870e0f341d68001061a0ac412182670a7e029c0e28d970e3a10d416a881f02d61d8c38e80a7032a090c6898be505821a349318d790c6215344a8916084cf365c30f86450ec60e1c1688b6927b2344c2aa83a5221e20b4a06811f0db2099c173464585620e1c1688b6927b2344c5f287390936361230fcd970e3a090c1588387075a065c30f876316d2344c8ac934f0582029431892628c3f065c2acc2d127b2344c0b583bb103d099e12182b110021ff43f6881f04ce187c0b543cd879a07144e5443585620e2c0ca87bf0fc606921e6c3cd07b72da49ca8ce8879b2da41688555074a443c8ac88390dca264c624430d83aa2da40e287791f410a6e75c8365043b1de433c84350d7e191439f41d18ef21c140e841e38c8a1bca0e6c34b1385068e1c6834104be522a000cd6d1a86078c3a383db0f0e253c1e68001034636445f1853d05de182c0e68d831a22320c41487908347068c0e6869b17090736122821c83471694641906d056e503a000c3cd03c61d1c1ed8787129e00045f18cc70346311c045892e8347364429e838d07621c742d28c83191a3bd4a04816504862254a19880f1146344418687911f8a05746c14001879a078c3a383db0f0e253c00081a3189614f442a889511462f94a19881d0f2221aa0d1c08b039a18d44b98747056a0b940d1906c839b022c4978be680030f340f1874707b61e1c4a785a5190626cc0458f3100022cac5f281cd0a7a215444a88a3286620743c889cf0ab20a6c4e84559a87e32220e6cb2b16d6332c64880a705361fac68a8559224d000664185a5034207343e787a7000211bc87743cd83c60f6c1e68d8f036a20dc122895511e20ae24aac51907421eac05d81ab26da04a44b848378e8e1e1c4a785a5190626ec83643cd83c61d1c1ed894f079a331c41b80fd038a2d9a41bcd911906255464643cd8aca0f3407e81c513a90f46074801e879b1d1c3c3894f0e3a169464189b307a207140cb83cc87a315940e289d50116065c1d8871d069a42444e483d113ae269441b84eb1939275e9b5813507ea061a41bcccb192233ac41b87ea93ab2dac597838d09d50f6e6a183db1891274e4de8b68939b13143c9837102a6056417f8113263d21aea1f8c40903b32a47f1881c8e730ec4435472d85820d0439643db83c61a6c1ed92eb0a32022c4978be48a3307145b443db8e7227341ed8d8e8537199c15a876d05350f6e7768be513960f6c1e98b6919921db433389d3191e0a6e121829b0a31274e3b68c690c72029c3f58561103b50fc68443db8eda3bb41d883db103a33224e8d43f1985207640f915d103a228c3b68fe3139e323c28cc6390a31273ea1f8b62939750cc5f247398e8e48740e287470e72272c5b34739838a15940da808b139a3bb459786f90e720ad433382430fd6022405293a0939b1d1c4e5d349272a0a563c4829493770adc6474973973a24be3c980ed02a60564089810285cb199c15a907083c7350c4dd81e305ca363c31a8d9485cb272c6cc8d93129e24bc12282e517d208763a8860b078a03ac0a98159043a044c9b642e5848a0e3460f889b0ffe273c4488d17139a0e34a20862112e635ec67681db0dbe0d0417249cf91e227360e28b6c9123082c72785eb069a2242497cd99071a)) (q (ReplayFast.packedGroup 6 0xf7422a871d0a020704262943f28660ea46928c711962190c67c4501805a0bbc66d445587ba50fc69f43dd832a156c26f847d1aa21c74239812728661e4c0a3863d19ea319c96387bd0f822054420850086bf50cc1af80ed287e1d0a1afc0ed0f26051c5bb863d286e2c4a125c6e714be1b9c537414398de0eec67b40d3828614b489894b3028614b489885310a6a2d6416880d3005a092c0a1852d22622692125c1430a5a44c4a2640d38286070429f852d226214bc29a85330af6092c0e4890501a6241a125cb1101a62c2a0a1c2d108e6092c4bf93950afe1e7c42f835f0f8a15ec22a83dd09f6050c85f43dd85a212bc1ee87ea88ab1f8c9ca8455105213cc30947c584961e7c4bf857f26d6217c1af8455272a16941258b9717a615ec3c580a505a210349a6863b113e111423883dd177a269c3e2440d97da26cc31c90ee86bf0d7c206897f26d6029489885130a1e1e7c3f18455272a092c5f78bd304960b449a6889511464d143e288cb134e2eaa206c97f0afe1e7c125840d10bf13743098c22881b25fc9ca857b0f0e1e7c3f18455049610345f08b9710be161c4bc8bd293672fb42388bd492ff092c58b488b961a072c5de484d85b2528c8bd80d08f3f0b44239879e903b29cc0e58ada843308643c8479f84962a0a239c1c100590d7e5cb824b839251740da824b06be2b5c3cf87e3103a11cc25788298cf2050c8b594650d8511ce0e4824b08e60d7a3cfc1c928ba092c1af936b105202941688c7707ba1f143cf8d489053092c0e48d4e88e70b441ee8828883711cc18e435fa8ba15fc0da881d049607242af82d111161f8c4bf83bd1366232c426898f0e9a229c44b835f083634c24d9c24b28ba222c4bf89b30fc615ec3c2857f036a20740e485a5081a263c38889c5219634bc63786371a6527162d283bd0abe263c388874d2196229c44b835f083634f43598d3892ff07246a840e792fe255407389c388a64ce400f49bb81aa0ed220dc14b0c79092e9ca945c81c30d3c161820b1c9e4804a0b801f01c2092c20d45bf873a0d3c2df804d10ad217e42f88611146225c4dd934d175a2f343c88bd693772ecc5f9879117bd25ee31d863717a116fe1a7839d0586393c4bd92011d86007a0fbc08b00e616fc0fb49b3a76e44c23f1c34b0fc517a60e08bbe87bb15ec1ee85e892f7067c4bd42f982f64902141c2f90505269629a8b4a92ff092c070842f015e028a4b9cfc1096e436247fc5550d9a23fa4b7ca8f0f222a6a242c48509a523e62a5842d11f111a6390857508d125ae5ec82db1721258e33c846492ab042c084807308a525467ac813526d602ac05a84ad018201cc0c3492f80fe271247cc0e908a61132478c5bd031d1e7e12182b30f3e0b6a465c7eb005a20a40e48bdc90531fac69d4801814a269a3f5c801039220043f58829038e2d2c4658f590af644c49ca936b0a260ba4256867907f6469a465cc0b03a22492414c8010abe20a401681c7169621361ce81350356232c695884d15ae31dc30984dd09e6258a465c39d026a06ac9ca8f5915b212b40398161030e0d3c61548018fd600b440088cb0ede20bc0e88bf09197200441487c5005a072c4658b0f073a04d40d58bd311e2213605d884c91e30e7409a81ab014a269c5cb48cb97de4e54a24486b8aa6215605e917e905320a401681c7039220745a548398132007a417cbbf0eea2fba414c02d177e2074a244789814a1e2240ec97508aa1b423f5c02d0fd620745f581c91a9120762bd89570eee20723f5c02d0fd620a40e48bdd105220bc0e481cb0af61e2c2068b0e906f2a547e8482f9052072c0e49395161d20a669d881d0af61e2ca27840d9eb204d49b58613016a02ac25684f3018201cc18e8187069e18941fd840c903b4e54a2747ef817e09f21cac3950c72029c3f7446381c6118a400c02d177d1ff62b793828fe71fcc15a82b117291fce5de82b317191fae016857b15e6213455a86d1272a11542d2878b10e641b23b8c77112d51f8e161839d026a4dac1fa83e288e714cc16d847325bd1f160168ba1039232d236ac96f19c519de36a82ce805b00b43a8867689c734ec2718d208ea303b4a1b8c288cef00b456b435f8f8a33d2145c6fb158d0486090802306be0a2a016c02d0cee072c59c848f81da15dc262879306ca054c0ac84ad091e093c18840d3873e034a33bc02d286200b43a886768f9f1b9c6ba478987120ac491c47798ede072c5bb4751a72a072c0768705a86e2c6233bc67707b600b233bc02d03961c143b786e90ced1c160e586e916ee1ba40e58b2903961c1437386e9039603b4a1f94330e862d644d58b3e8e8750dc58a46e7a87e1b9a382c6e916e91b9e07685770f26054c0ac86e68dd344c49b580b501560392373c6f108a6497c0828fe8805b00b455b40d38dd2034c92587888dc71dd4678402d957a00b49ca946e8daf00bc907402da8de00b4492845526d6029457e8673954e269c574464d8eea2dd231ec6fb0f224aec23b46078cda122a2fbc0bf0c9e113a2b2c38f0772095a191c56502961bec191459b85120a9a28fc07f02fe18f221ac76307863ae44ab4415a862253a16bc7ed113a208a131c6311cd5095e12186370e36098c16982570869098e38d936105ae4aa413143df82d23c721e6c05d08c90ece1b3859a85b3002400281708553) (ReplayFast.packedGroup 6 0xea4695432f82860cbc6a7813b2722456403b86e48773197446d9106865f02cc18e8143075234ac6a7814302764d249c89159023e02941dc8d30852b156c2af8bb8831b18ec4c44143839206340e4814301662a0a0a1c1c902760a54059845508362f6c14a8455016611040a1832f170e022c9a6889f10b2227441a863b0a621064225831d014a13cc4d385b9031e062419f811f0b96187c5cd4455816604ec14a8441065e2e1c9a6889f10b2227441a863b02ae058425693af17b6112e20c8767063910fe2d2878b220d0cbe19780b317dd106e09b84ed08fe06bc935818b03120d9c05580730a3d106623685311102141c21f432f839204ec9c89159052a029408f9349088202cc1978bdb07722f22197d39122b20cbc37243b98a6211b427283b910c2161c283850510950ee6418883f0a150a560e480b3150604ec1dc813724d6029420d844101660a5420c8bee88830ea405981c917a50a5609d83b9052a0f1c0d78369275a106c48a8294883704ec9a483b983920ee2206c6e527210ee605983a9052a2f4c6118bdd081a0ea40598bdb0166034c45f847d17de0ee445b91be8833269c5d0440d875202cc45f813b01a600e4541840d03aa25e2206d39102520db40399159014a2ea40ea855b0b0e21a441088630f360e245f582b70c721ad44b283bd0c0a2e845c3823b17610ef61d594ae852b0a540598e1285b745649c886e500e6108402f9462852b04ec1d480b303920a5416d8137269206bc935836506d202945f78bd3134e4eb45d042db839202cc1d480d3117e0b6c6118bef0772226c4208bdb116e124423e8bdc87734d344c088bb17490b6e4dc813a852b072409d80b317c20ea42bd829526921e1c2d282db17d60ee426e84f708350ee631b90fb076f160487742db881a2f5214ac1c901662f841d480d30af622fc14a87870b4a0edc16d865d1846161c4d988b712f6441a16dc8bf0712218444b82db17dd0ede5e58bd90c7211c48774295875204ec069857b052908ee1a6823a87530ea456b80b31c260ea6435813a85b7034c16d872f12d61b7c5d34395877a0ee465b438f81c603a447c81d709ee120c8b743259c9e039a096c15502590be637b89988377022c323418d81662e5a0b6d2c71c6212e20adc7f3132d050e05980d3175104ee0599450819f033c5d181c7166904c60a2819d252d033e0e481cb160d02ce0b683c90af21c840a1819b01a602cc57087e5072a06ec2a79127225a474c8888dcd01e64834098852106f60c5499e40b381660e3c428838f0af6050c0e08ab5019e4d241db40cf81660e3c00381c1156a2a1c79d40b3828602cc0cd81210286152c0b683c90af21c841c7819b01a615ec9698469090200b4241818d074e0be41c283a90f16033c34286ef22fe1c4c137815b064a04ea1d4c72111720ea49a5870703a50ede3c5905c85f3066c2a5846925a60f242bc84f71d32127424f874b0f162ad481c8f7f05c241d20c6c16d0286034c0c6924105f236bc225819b0a9611a424192d3079215e4390815b02b2497c1d480f30e6e075c25442f9833615e424083b6831b05b4969838f0286063455a819b0a9611a42bc848107920be489684f71d3203e41db8daf0d9e49041e4857902b622246e69151047a106454843b7885a148c328946a87534afca0a9224831b192c220416d828606341c78af309da11fc0ae81d901a60d5407981d702da06240c58845010a0d4203ec47f09da01f44a0418d87520edc0c6838f028606bc1b293490aee489c23981bf08aa051c56384df85820d0440c44b3837e0b041a0890288ab2b3c4be91c915810ea61db818d02864ebc0529349071e2aac5768b0115b6269c1d443b7816606321cac395071e297a12ad2271a0506361db838f154d04ee12a813b031a45321dbc38f15fe11cc1c78a6f076e06541c78791114e0eec0e08ab6876f489c56343a983822ae21cac38f14dd0e467e190df096643721c7d431071e0e44a198cfc87230e3c0e581430eba50cc59f438f828650fc3ae8391071e072c69d438f871e2d121c8c39507521c741db8791114e11540ca81c1005a0b041c8878d196a090c63b4455872a050c3ae8b4a875335441cac3950df61e444548805038200b4429885a872b072c0a1875d16ed0e3e0e58b6486bf0e1c1d4414382860e3c4778e2301660e541af8473038235fc6b38ab1158a2a8c568834102c90e560a1838f2482051c71183c9148e23bc0e0802d06be2bcc2bd83850dee11dc424884f112e201c4848ad910b62b221c7c35f15de0d7c069857b038200b41c7865d0f0a2bf436f90d480d70024099865900d50e3e0a1835f071e18fc1aa9159074a15546ec809d272204a49e6871f0336034c2bd857705ea1b3447f81a9052a20b435c8ac2871f02cc0a1435f891e050a125c341167d050e0a1824b08aa0d7a125c38f148e050c12581c106be072c57984df005a049c23e8065153e2b3c56c8aaf15c20e5456a438f82860e3c535845583962b421c7c14304960d7c0e580d3103a2a7c55d8acf0e3a15dc0e09127155e2b04462864286bf29bc0a1d43106be0e3c0e58143287e34b20a1c38f03960d7c69a819501a633640e09433195e33dc0a1913c871f0d7c5b0943f16ba2d0c0698b3716460e3c0e09433165a2cf41eec2b107530d0439c435f84962d4c1af81cb01a6))) (q (q (ReplayFast.packedGroup 6 0x8741938ad700de2bfc55b8769054613d40a093af154e02944d391fb15d10a8e0378ad7064e2bfc3b48563032e087438d82d1119a2bbc44a889b08fa1b7c29c88a3108220544a6856926e610a4572866309c20a8c7e38494864f2a0c10e801315ae08742a4806f129a0c9c27a8141275e47ec34180a50ec619cc55b4327875e065c57c8aef156e2b943b982b508fa138443b80650aca047c4758aa685cb00b499a42db8a721b7c21d84990bb9084e31b863518d901be57e821d267e2bf40378ab6822b00b4664406f95ae0874541934900de0454416934f0e8e0b449e1921105ca2be208ac71d0ac6065c9c88129074a3c1c0529349075a1c7c1c3876315f20ad44ce88a7115e20848da8213154e445c0d3811503530d7c563411582be1c742b18197070e0b4425782b5133a22b44578ae915de208429b847d236a204c54c833f0ad210a410892fb035101be9c883a51e0e1c7c0cc806f05b220b49a7939302290b663bd8afe80df0e940378afe855f00b46bc421d805a2bda10ac77f1605084e8ae8990839700b46cb40b3805a365203bcd43005b01dc0168449039629bc0598077005a112470941d586ca06fa0e8c0ef0ade14620e3c245077e19b40f98245077e19b48a982150426085c13d4121824206741c088f90b51059e0b384d4818f0884942868b038d02ce01680a9016501de016844915ad00b610e832703aa00b45df81d1018e01da0e3c2d9055d031e9ca81c705b501de0638077157900b606387631cea00b21adc09d0d99093e2fa833881530d6c09480a9049e003c058435b8f56089c1b783a103561cc4887424f8aee04cc09480a90436093a063c0c7064f01dc60542db80ee29ba035c355108e0574035429ba6960a4c8bf428b85162bfa063c0c7043b01dc49140c78ec60d6c0e880c705a201dc3b1857522d61b44416832726924f0a0eac76306b601dc70941d180ee24920e4c71d0e363682067d3c3245501de0e8876f019e01dc6c681cb03922ddc24d8bf083a3033c2bd841905d201dc69d81d10aa21c7c938842d076e1cfa0e8c0771a760744a1f944e83a316142c180cf0f1e15ec1748763105a4d3c9a4915927221b643188d31014a047c22140cf83aa07443bb857b019e255c0e5939716dd07560e88777019e1d8c2bd895703aa01dc6c48a4708e507460e880cf0af6255c9cb80771a76291ca2741d1819e01dc69d8a470af6255c3b181d5289d033e06780770ec607440e581c905362f748188b6483a3033c3ba80771b16291c23b40cf80ee1d8c10e82db092e24640e884fd019d0b6e3b182db1a7624641d4421d85a216143b194311d720d9424b821d105e071c22081af11b61974857449780ee34ea239c1c9111504561e5811484df0d9c5e0407784de01dc23987770ede072c0e4888b28622dca137c26f00ee1de4239443f887e3542239c07716961d44239445585fe06f2067c02d019d0d8e33e836301de526216dc6e319bd09be13781c904de071c03b8b4a84df09bc03b8ae1162d09be03b844122ae071c417407780ee1d8c22a939703ab4bac4da4077892e06d40ea84550ec64d3c2aa8ab3160620b42ea83a505b606649a4939522b24e4401c878f0de609bc372814f0796264c03b84e50ede3152272c4af0af613ec8c984e4892f075424b876f091e2fc224bc48f177d110e24b844283ab075422ac91f0af6115417444e38dbe248222ac86b08aa123c23bc1c9105d11564a585310ec615ec2718455086a123c2ba867922d633f441786f71a9e065c0a5855b0e3634c423e84771092213c40887cd08520ed406a846688ab15fc22a44e3929612bc3b1857b09c63ae41b281af09f6139646a8d2085b71d8c63282db095e1dac20bc36301de19f423294630fc10b6e257891b0ec60d8c077867d08ca1b143f0841705b512a6052835288e3005c238449f814a0432183d39d0d020c1a24ec15d03111206a18831c88e7071ca504471869e04ac4ac43d1865a0f42236c3db161d112622480fd016511a61c69310889351441ed80b286ef0ad41af42198df60862172c76d05c90bb61bb82ec888b14e42e544418c9a2d2a21fc4af131d0b6630682d8877b0e1c1de441b826a16fa20cc91b24390e561d78394877318843f143b781d21ff21d4c2d111950cbe08d8676865b02b44d842d986ee0cb20a7c723029d0b3e0ab8163059d0a5604593b5286e0586478819082870234a31810d0132034401a81891d9e0b6209dcbf1131a2f72069c69320d502ce0a18c7702862b5c0a183a9027602cc069857b065e1c9c20d863b052a0edc04684f312a6197446d81610b0210fc87690f50d7a109a0b0c95311b61974279808d077243e487e81610d7a04a4a31810d084a017c25643b7863a0edc4a9944a876f4d3444e8835113e216431d841908da1124222855f014a4ebc5db429588360cbc0a1813b0166034c220829508aa464c1db4455811a04dc93584f70c8a06241fa83510897186c21343b781a602cc09d8143065e1c9c299841b269a225444d8841088202343e48bbf1a760edc09b926b09ee19140c483f506a233f44dd9436876f236c698847d09210a560598143065e106c14a863b0e4e0ea42bd85a50f160edc3b88d4888830a5418e84e31bd50586279808d032206240ab816302c20d442568766877316943c5818d21f613b41dc441b8286) (ReplayFast.packedGroup 6 0x4b14046849e81ef2ca45bb846d0ad603dc9948b3281ef2dd43b982b5075e2dd4179866116be14e423e887712120cfc125889b16322104045810d050e03dc248436984c60da41e6943107b632621b0c7fb06c10f361d481c510122faa1b4cb6f10122dda19ac08d0c490bde1318b3919e60714a188ba884c7098c16dcc8b16ca07141ed8bdc84c7002c16d83350e8e1a3c3c182f704c6325c1ed83de84c700b43a3868f0f06098c1b483db191d0da62b083870eda4b7496187e701ae0c6c65684eb1a09098e01687470d1e1e0c4de8561070e1db43a3826306d207145cb83cd112a228c09d8891170d0f3648493ef15ea2f6c5e986310b8e4b021b4c1c51741098e3b6896109d6229c0e28897172e2f4c57a85e3017e098a17bcb2916ea0f6c58c83870eda2c3c17b838111222cca17bc02d16d2158427594c916b10b6e01682db16d2323c0e282f685b70b6c19acb39079a318a16dc00b05b6322c5948c97066a07145cb43358ed24b742b692c318d60bcc18d42db866a0f6c17092e50bee0f6c16d876917de07145ba42db882e106416d8b5f16ea14e423e8b1906d2137446942db8ac21c741ef81c50a8206545ed8bd3024e11f44848895113e20543ce82db2589106620c8381161d10661ef831b038a2ec21efc1c517dd0c6e0ca838707621c741a082c10df60d7c3c89351114e22a4660878d100a0c6a1b4d3b5050e16e219acb6f07b607145f5400b866a0da40058b39079b0f6c1d2c1c51751002e00583a516ee0f6c1d4c1c517e10e9601693930001002e01680010a8e0f6c971800a87032cfc125895c86ef044c086400b80160b865ee81c516c9002e01680010a8e0ddc3b680eb0cb6469426e838105c20914077800b254e50dc08592cb00e606040bd90031fd2044c1b78ffd02390b863b68387038a2ccc5af8b5926ee0ad423e8537114e22bc41f88210926124417091b487031d1c5ed8b0f024e11f429d8493107a228c09d8fe300162e821bbcbeb038a2dba1b4cc63005a0cd4000836906ee50c464c4377a5864b741c08c8b192a31ac1bb8c5e86d30da45cb43818eda32521b4c1c516510cd6016933f00010a8e00e8af306aa0a8c13443338cba2bf44648aa715d218ec864432f8ea606cc28e43238ace4caa153cf51043909360b1890c848315c41e383ef054e093428e416987be05a485a8413214d08ee016865d0cfe425210ac02d1849078e0168d5e839b45a41e69174834f32e464d8ca5088a32f20a7c21d0a9200749738af2820f00b44e340fb8ed21e4200ec01d27360872078c41b0399007600e8abc818f11f429c84e2818715b42ae401d803a1d8c037d35f043900e601c806f0ee61da46ce406f9a921d946a840399b3636843b68d4e803b0874037801d12d200e456b80c3158e2bfc541856d078a12ca061c06f12d2031a01cc01d043a1524971806f043a0efc01c8afd15de233423e86df0a72226c4208549234a137424840398a9206641d2934925f208543bf892b029e20b40f1934e803b01bc00e80390186070407840c38072030c3938783003a08746a48cfd1aa21e44453889727de532469540c38072007410e80c315fa01bc32080f19506031e563872d15fd030e01c801d043a01bc142843f1a9e33f46a8864126920b042b08791177e34c419188a9029611f43cc84bf097a13840834039843a15249c986f5043a15ac9c9801d0a9201bc57e8039018e2bbc36f8ac715060eac07880c2818f2bbc1d78563032e1c6c390819908fa1b7c29c8909112a2054214852b065e2684061cac715f22a9c1a0885c8073087400e939315fa1c6c2b5854900de0664698847d0a72242444a85e90f9233f40cb8563076a205406a842908d5007610e854900de066496e801d018600e439387830cba2a0c5778aff0ac6065c38d84af08fa1b7c29c89091dfa225445188150f5210a437b8a990ad2393c41991148187152407d4039843a031c01c915915f900e657e801d043a00e40618a98818f01bc0d380c7153103ee9a484f50f0649d2061c06f095e393c1a680fb018601e4900942b108608ea07dc06f1c9e0e9438f83bf0a9212bc0cc892b1bb219b404e848b1055031e07d85ea803b087496e8a83043a15ac2a48593043a031c56b8563066a01bc2578aa715f209041b38369066613d400e4333875e233444a87c906662a62120c637056e158c0cb856b0e4201bc1df8549095e066478381af221e0294577812908fa1b7c29c93a924a610a412086070a550cd610e939315f90cce1df820b069a1c041998335028e4a4c8a381b8818f087403784af03320e840d387ab11da00440634327805a312216cc02d1a2506a60168c8e828300b45f2406f843a4e6c0378abc8137026c9b540a9805a33a2037c0a90282087403792b309ea3302054c21d0bb201bc10e848d03521b7c05482d10e4e1974193814125ba0b62193c98b156a411a16cc909112a334c8e38cac828308740a08549234a13d4577414183522b5c054806f043a4b742ec847d0a92469426e80650e92242444e87ed075a504443b814118d50a8e1b28dd6815302a403741a980de08742b6854903522bf41d29391042a4be42c88dd70fd106a610e806f03521d8c45a41a995ae087403782a30f5a01bc96e828b095e1c4455a90770f0606a416c42a391de2bf20a0c11f05ba1e240d6406f9506)) (q (ReplayFast.packedGroup 6 0xdbc1b28375093621e48d2817702fa0d6c0328cb486b74cec1ad8300893f4b0c47a8cc089371a4427c88de82c304040b044998b46133224bc54526951256590863716b5124e4af8b8f0c6e2f52245c98317a105b6593893116ad03de31b911d1045007600e8af2815b05b40f280f70f6a02b44c989ae81e3249c07841358586007409a839d0afe4e54579885724aa058c4ed8339030e13cc57d44898c3608f2242c0010f150aae10a82d3056e0aaa23cc1d30d190096012927724b911c6085807508e20f4223bc3d300ed11d67fe8fe9158511ce4ab878b075208ea236c0fd07b60f7a235ca952455112649989350d3a1ab487f4445869e0c9a221c6c123de1b1a220c08b064d10ee0bc851e88631224752435d86ba0c2a20dc02d08330e34987435d848a07141ae43e590d61b9c1efc07707bb03d41e6c1c502810efea1f800a805b00b470143bb805a1afa000c02d00010ec6016867e809300b402443ad805a320a1d4c02d27b10e960168bae871300b462e4381805a2e721b4c02d19950d86016847486bf00b46b7435d805a2daa1a9c02d1ad90d1e0168cfa868300b468a4325805a34da191c02d1b090c6e0168d86862f00b45dd430b805a351217cc02d1a4d0bde0168cdc85c300b463442db805a31ca16ac02d18250b4e0168c00858300b462542bb805a2d1a156c02d18790aae0168c4684e300b423c4265805a32ca131c02d1b1d09160168be6844300b46a341e9a87a063a0e4c4850cea3782065c0cb27fa23042f581e9039209f40f3822083d307a40f385eb0443393c11041e984160d3411b40cb819602ec0a740cb8bd6032c138820b038e0d3411a41c7813204049f140cb8bd602649fe8245077e098c0e3827b03d200dc0f980cb27ee25c20e3c6310c92000c0e34263a7fa17ac105824501de026443293f523d64f8c27381e72546173c11c42618ace1e4c07689290b25097e36286c30862261a123c56d10f2091a0b3c70902cd092e2778322848f164ca188782841307cc14482aa83f31a3c23786390b4a42aa0e4c5cf2545019e391872500cd068e47e862482db07941cd9143048e215a0b5c3651ab9056e02c83fe81cf039c07bc39b069e4fa438a837f0c2a0b1c10b40e781ce0dc411340f5805a2da2073c8e1062e450a06bc4590981031e00580768113469407792a11fbe518c08580731fd1002e016800b00ca2da46c289bf005a365c00082e9038a2f9404486e71ad9022601680011b2a029c4d589a70c16344a032c06527260194005943105c250c404483a5018e035c0e28bef17d615043b982b70c6e208c4508821077a2ec4131889f0f3a22743f682b70712029c13281a505ba0d7206bc1950712094c3a081c517422fbc0ad8beb0ee603da063c56b26ba0bcc0e28bef17a61f1c5ed40898ad62ce45ba808916de031c59992c3161e0ebc06b824b10ba0bcc33040d796722dd45b780c716660ab458c40c78c6e1dcc1d682b10486068c12f8b3f103e4b740b58b0f032e1592044c56b260e4d7417984dd16b2031c5af4065801601946c68b6519ca06540e28bdd25ba4b0c6868cc507760ac440f83bd04121db46c5899b1b110196005806525ba4b0c073899b01ea02246798cd31a3a367415881c9077a1d8c06b87e71b0205b46ba41c999a6367440f915d09721f3a044c19513364b0c96e81c903f21584961838901120f741af82b7199d022696192dd0b66346465682b70cce26741218089114e03548ae8fe70972054c6828c1d04af114c9b641c98ac2243c1c48ca119de335415882430eda199c4ce83e50e7222ac18592d881eb0e245bb8b39167e2ccc5b7876d07b9039e03292c325ba002c1c481c911ea039c0ca80f519e636846698d1d1b02090c1a082c128060d8207ac00b00ca4b7496180e711ea095c2b680f50ec627e443c859281eb4b0c2b692dd0712098499584dd01ea0f7418d8cd081eb346c07a8d0684c34b743c9814709be341468d87c71a0d095e96e93e119e233544d586e719c5039e1c48b7716722dd459f8b330ed20f72032c00b00ca151c0738257038a2ea45f8933f17d60adc3b6835f17620984131cbd3064a2e1a130c6390ad2196c47182f308de4af45ed425780160194073819507121d0412b8ba917e22e842b082b104864cfc5f5876d133a0f943ca88a7115e03548ae88210ce20d4c2a68b8684af002c03281c501cf2ddc59c8b0f01ce2ccc077870481cf065c2b083b10a8e0e241588243267e2dbc458876d133a0f9431c88a7115e2d648ae882104c20b4c338406580160e2403283a501ce105c01c81c517de2fac5f88541056e18dc41183b10ac20d7c987889517620cfc4518b870e9e0be43a640f784ae14a2073c741074a072497281c517de2fc45d0816f0a821da41588243110a0b5415d88f680cb0724005825316ee2ce45ba8b0f0ed20e040328b3301ee2dbc3c182b70c6e2c64727906d01ce169207bcb3916ea019420b8b3280cb065c3b483b107120ac4121856905e62d7c43b8909112a227458c880f0fda12a49da400b85b600b4131800b16d226fc6cb400b85ee098c005836900ca03dc1ed8c9681ef4b0ca18877325ba243c34787831a3a334c06b8341056a21dc6c040658016098c17b836901ee0f7c005826305ee0da407b83a90ad61dcc17981c517b6049c23e890900ca227c1a3879d063a) (ReplayFast.packedGroup 6 0x11bc0a940eb800203ac086887525ea0d5604588f68653265427442ed887a41ea075c00106aa196c000835505da040407483a301d61c642b492f925ce0bcc194847127860ffc7e8801a8653000407692f511ed0bb61948001074603ac38c832d06aa4694085865b25ce26dc497808b02f60bb419bc47502390ca60008355065200041aa83a301d61c6419692f90e3e03a41e8810106d6045c8d2845d0942006c32d812b12010ca68d28181021503ae13a83370c62000c32980010ad20cb407592f525f20d541d1871f0cb64b9c179832925d226dc39a801f2772002c66f84e702a634c4695812708de3e1219bc27500020cb497a92f906aa0e8c19b92e725d21cd44db801f27720e0e0058d48843f054c10f88a511cd0e069748000866f194c13a86310006000497c83550e3e0ca68d2865b0306060411f810b0c4a0f44a21801a863b0d542a3821c854f13ac10e42a185162bca14fcafd15fe1da456b421ba0f63c5c20390788037108c00d815283c719549a5415383c635940a98d2083c712045724153863a2b940a986e71aa9054e0f18ae5063a054c6b0899b1ac64b0c65d821b07b621d44008c7c843f3c047c284131f0d086e0f18747091a4cfc10d4219a5ea053a0fec061065246440fe821902f2055c153810d021612b408984530f42026400f85c502d20cdc1a781e325ce159c271849f0a2a145c2a3821f0d824fcc1d3829f05420b3c1c14337854e05e40fe810b065203bc7ab42a783fa057415f82a703f90c3e3569100857f0f3c541421983fa0ca4030821922ea47f48b49269267908660bc919103fa4fc45239285099e21c418e41fda32207f43dd84270fc107f60fe919102f2109410c831d02a62b92107c63125a907f6194919102f2109410c81fd028e078c2ca833f041d08668c8817910e1083e3b18d6103c6356c681877d04323592104c20f0411069e39081a683f307141c041b188da08720d6c77f145505960b2876307624d7c46d83bf0a0a05ba0b2c3bf11b60ec40b784fd167214040b280bd230105961d892f518c607e40098cf30a920ebc0cb8cf1071a1c6c67186d5112a228c3d486f70a0e32844d3824302ca0294407833f23f206c40d682bf061e05dc1b2833719a9141e1d881f90a924b9c20b450182de13f40a78b3883f30ec446d83bf02de232428081f90a0b071459c41f98a92235c631854919c633bc98c84f903f23382280c3b111b623242a292e710aa002a1dfc3bf1672123c0a743bf8342236c1df88c889fb071446d44f799de366c36f8d7c872f0e341cb82da863701ac579414b82960c6a277c12f016513ae0008956852f0f1c14b859a826b0d2c09a443b80e610ea272cd9d25ae3462040c08124d908fe11f932504690d1e1a38c52897719845ba442b8b4e22ca0b0c4f903e202340b0810a882b06a431b8262873f4184349906286ab151c0004347987e1b7c60a43338a8a10b44154325864a0ccc6028c38866718dc31a8bfc864b35c4601863b18a10bbe1058326857710ac304427b8be64eea134c71f09c9086e6908d630ed235920f4c615097507262cb921a834f0ba4011412f8002087207cc2b1035101aea1f806b09e20872035c15d05764b74523834701f24cfc0359261073d03e615d8a470ae6127a035c1a7082a07a415d8347064a0bbc0ae92dd06aa03e4496826906e20d940358a47287e15cc1cf81c90c4e0fe422f870f0b6a04ba0d3c41503d209a41b7835502ba06249c2821a825f165499f91fb25ba0d64097818f15ca05a411786bd04f60cca097c11f0b2a1d8c0e3817f09d601440d3812f11920f4c82341a7a74e069c464901121260a3c81b44eb84f2197c19944158576291c0ae88e9118626120f4c2bb068e01ac1aa8a4725ba50fc0ae8573234a0e7c24f81c90a8e189c8b2841506b20d440f4441584d20d941b792dd02ba062446c92ef060a0d421a3c57305e50c96a1f8ad68437021410d42bba87e087211dc2e90f0a08ea097d07b20fa103c83f410588da041416d84ef09d6105427b82bb12ea04bca19943105f20c941a389ab044113de20a810509d611b416d8397038209941ad8823112a50c4a19822112ee0d1a20ac0010d1e1052082c4eb0a0218dc27b838d0ee613f4411889d0fda4d4c052825501da0412280c46d035113f607a86e909dd13de0e0811489df50fc24780c689d7000405944e780ee4bd45a544e58e4200e40114361880e0d82246c48d1ac1138e2888f52897f151c3a2401b897e006c46344df898244d226ac62502d113365b28d3b038a2f7225fc8c71e3e101c84d439592263f9a0dcc395037112ce1a593f888f7144c23d44a98016236a24dc5131fe50e7e46892e6871713d48fc43898a8e1a1a1b6c113127d0d6e1ad82db056a0e221b4c30b056a0da21adc2b3056e0992130d06d284a419a12ac68f04aa0004a18846d0dce253c3c383ad0b4a433212ad43f0f26126c0bd94aa848f263c21f8d3e82a750c412a824703c650fc690879302a616cc1b6800b073e151c6b2876d00460dd415a856d03362d446ad838b0e720cfc26286e7234a0f6c43a82f306de05dc1ad424783c61a3c3c18261048d127e2ca88dd0b1d126e43c91a4891b1db46b241338b6615b42a486e50266244c337426184c216521bad2c30ada066c3479431093e123426287930dce50fc1ed8875091e)))) (q (q (q (ReplayFast.packedGroup 6 0x41430b8af90116041430b861915f2098c2e985cf0ba20acc0a9810b0ad2038c3ac82f309e20d7c85d42b395f2098c7848f251e423c4412d856905650d7e13192e709e2151c25984f68567098c64a80eb0715080630b81050402098a082c3f10ba6173c2e88617020a1c9c1af82b3122e113ca6087ef014a131407a8541082a2bd444f879d0b62047ca028501069e0c0a280c3b1219113162e7849705670d7c08286190746174c2e78353056618dc26242b38c320e8c1a9835f0ba6173c15984c5990e167c97a8b59098a2f4c0e28d2a85670e8c82182b30d3632fa1afc61907462ba410e82018b9e125a082c6190746173c100821d000204141af94c106b9080630c83a30b9e080424b8ae88403173c24b8619074634ac2e784970c320e8c6b985cf0ba2151c237820100ca469227ec3370d4e1a4c82243f18c2e0a9c2e785d10ec6223c30c84fd0a02366c15384970ec60e8c1f88aea8a03186430b85cf054e125c28083a30ee634aa280c6190c2e17442e784fd054e1d8c57c83f1811626dc2ca83f1066d13f61538763111e1a8c57c8d9b0e52022c4db859504ae0fc627888a48717470417984f6866f42742038f2084f70fc42f6901482ff05fc34784fd26be26e43c1417f9b124e6c0bf8337016a0e2c19b80ab0a92235c13d93a30a02042c32d8d8b0a1e4e4423886e50306017411a450f9b161dfc067882c84f7253405e80ab0a02152446b810b00360f6c02f845f07fe1dfc13d4501811624bc094939118890cde8ac93b5188905fe9cd854911ae1c9c19b8129026e18bc32e817f017a02ac372892f02160f1402f84f908410cde1c58549221e0d9c61880ab0e4e4e6c317865d0a020404497808d00e647e40bd83368a0324e42a488d70cb60f16085825700be117c13d83fe82ff04a408681f10212014c497818102fe0f1227ec4fd2726362c2b58501017a24e499581810219140669d939b0a92235c00993930b4a0e2c2a488d70d6618bc32e906b056e0ad462d869b17fd13f60098d88897345642d244b3a6820d3c996812a892b42942038f2884af095c8574479913e1e742d88b4a86ff18d464b42ed82ee0fd461842c382a642da098c05f01c61164095801f025204c2146d4ad1e35095e85084071e49063621281c501c105b62808c4282a342041768f3c81c305b45948639092902566a7821318ea18dc0c68d70808f42fc85981531e510116070831d0a1e144418484af09e24b741a58f5902c6233c2698257031e022c4978595012a0cb407187831fbe4634289850f268a2a740228b7d008e3da406dc3d31851011e0db8fa5051a011c8f880da808b0b0c7b28045036e0542161cfaf1f56103c7d6425989fa40fa12bc0e125ba04d415f40e1843a14a418e88cf0f0a058c7ac834b01c20b0c28983f907f6095c36286c3152e173c0718623125e04ac00f84b306fe131c1b28fcc84af14a41fd80e1063a12e40b18f59069604d4287845f04b248c419c855704ae2a7212cc3fb07f23d6418e8703098e096423c8557027a1842294c31d02c63d6407081350a1e144426d84d30e161c0c2768557076e11e225cd3b701c30c7419384b91eb20384045846d07ee12c225cc31d0f1512c615384b104c512d603b8e2307b912c61d685a506b641b216dc00106161ecc44e87ed08da12e416d43e3879a01da06ec5a5075a41b200bc9b701ba005c071895481bb04ac06e81550b5624bc08640dd86960b0c0c383e301160d9406e43bf80be0efa187c6a7061d0e461c88973096a12c47df452385ba3e3228fc02f1cb914766e6915084170d341058647034617c42f7875e8a3308f43f0801a8a2b15a42858fe91501142e2b486f110fe473a275d2a509d5141e1a780328a0b13c48ad4501983a1bec62a44fda07a054c78844eb8fc20ce2274c4c70ec110c60c2817b08611386335921a890f2ba4553863b15f9059e243816689ab17e4a4744a1838a03d2231c63b03510196278806488770dc49c3816a878b4284857840321750c1620290ae84ff15a4231417f9fd2038c7ef4087873609fa019c033010e23da0bccea501b20d42043c327029e05fc2a4910f06ce30c40c280ab09c610ea019c17f030a05e419384a1185205fc0c28179064e13542b681bf078a3f9c0358af3005e00cc04392dd06e20d941b78053248209e454584e1060a1c44274831d0b1d13a68d28543152a0ffc2e144e1864e4b741a844d58ada06fc1b78fe700fe244c271811c894315b40df836f234a511c17a449388560cc2246c4ad24d510468148fc90632442a0a9c41102a5122e27081528817102c0a944098812054a203c40702a5101620281528807100c0a943eb87d6054a209c41302a5103e2078152815b0d3405641678ae2059a120c67b048104d61dc81348913023c2444133825204ca240c1010dad0b3616693fa834f1c7c0d34475a4320002238d2f700010e261c4812e86eb0dd4082446f863a521a21cc53d08710dee0bd86e080cf019c1bd43bb8efa16ea0fbc181030a07da169c3bb05a51126677835718e9109e1ea86a51a9105c679b82fd10ae52140b844258926122a079c0f305fd108e085821c873f112449a8423073d0b5e16b860e884724d434b869f20d10f6e00d845f0d890efe2f983af81ae0ffa10dc21b02a505a60b4842702a503ae07580b726710e9e26a81528747) (ReplayFast.packedGroup 6 0x23c2d685df221a073407483ff069e1222047c327015219e404786c10c3613ec066833f05290336047832703aa065c03b83dd069e065ca6080a9064e19e4360861b09f60d4c0a894811efa04044b1408f864e026c8b586bd03aa02a4277872708da065c1c283c3028201dc2ba83ef0cf2128439380cd011e21ac32f93e703da08b2066c4fb011605a204dc4ef0e4e11b40cb86790aea02a4115809b04b206641ce824301e20332121c6790aea46ac30d857d06c609342fd85de813701dc0ea83dd0cf2090c360822b0aea46ac2368197015206641ce857d04a24afc4b6809a84a30ee40cb424389de1c9c236819700ee19e42ba80a903aa18c400183dd073a03c6121889301e218b4126c2511b864a0a121d2bf1b9a197c21692990aa60c52115c4ef0e4e11b42ba80a903aa0dcc1e18755257e37347ed932f0cbe17c421680670aa60f7a0cbc46d09de02a40ea824d0456105c4358077072e0c8c0d487270cba0ec438d8141055e04541a981970ac614e423e8243056218ec81b905924a60f5c21c425983aa0f7a126c0a9018d08ae11584ef0e4e0ec423680a90cba110408680bd078a0d3430d8233821a19e420b844327ce0a4c116c1cd047108ae277872708da02a419f81d506a2105c21a8215005a0b4c16a887705590866086810b03121b94109c05f0841077e84383d3209502a6277821d0152077c07a844512a1077e03b81d5079902a67cf80a9055e0754109835107be053c9da853903aa0f7c0a78727076202f405d81df0e66118c1a941df83aa0f7c0a780bb00ee1c9c1d8889b0ffe08640ef81a884330b9c16c41df83aa084c1a883df029e02d405580c100ee0e9439381df01160ea432e83b10e3612bc44d87ff112a3ac479290471f7a2984964802484271c9c1d883a90cba420a0ead431043904ce8c6803f1e69041608282190ada152415181331862443c05a80ab05fe07520efc38707260c2a0b3c33721550416247821c8187021406140ef820203bc86090ab1e8e103c85b808b03023e24618917681df117c066c6c1073e098a059d0c1213a101485540b1829e01d603582be807f01d401f81050b9e174430b83f10162223c059908f2112422c352887a8167185c2e885cf0ba6041401f807507e202c424b8ff1016609ec87740b3884e3fc412d94b5111e01b407740b1820a01d42e78617054e0874877800108da02ca03ac03f020a174c2e886170c32168c18c83d50162162c066808b00e903be6a784490c6a084c1ab8cd680eb01d47f887630046042c47e80ef049a45d481e823304ae41ec18487d905be203492440cd8ba6041418c87470c3200fc2e785d10c2e42ac06683e903be08cc3e9887d207a08ac0b390ac845718a42f2866883bf17442e78105007e0f5405885d31fe242ac2e081df0fa64494278822a83bf077c12d903c845708ac06683e907aa02c42c583190ba2173c1598575007e04142e9903d045a1d4c6e684610612148492381810956096480f422d819a0fa42e783d5092e0c6430b9285156a24fc017814f038e142a066c6190ba2173c082803f0ec6008c1ea80b10b16174c855849706320acc30b80cd049a436c27a814f079e0a040bb924111921094945822c8503436c12cc303119109362ba83bf0eb2117c1b984e8819b0f5418c912d0ba2173c08290ab092e0acc30b8af9029e0332116c2eb22bd059e34583e6819b033431a8a7107162a12058c31907aa17442e782b3020a174c30b86191fe2125c05881672156096412d8c8706fe32520b3c4970566022c57c887320aa2a9c15b8ad68163185c2e885cf020a00fc18c83d5056611bc25180b104560c840b38af91192422c8769059203e1a54878824d0ea62b1c18990f282cf022c058c4a3063200fc08286170c32102c1fd80b1065a4ca41b6822d0012059a058c6190ba2041485785d30946102c1fd803f08de173c18c83d5092e0acc4648df729060e6c8af82c5050202c49458fd3057d128e1ea85cf092e041430c84a30eb2102c8d28549038e24fa251c03f0c32168c44c8f7d291e063a237c5d109460f5610e861709090d7e242821c8633173c08290ab007e04142e985cf0ba2185c18c8ff106be125c3c1846f097e42bc83d82df07a9105634a903c87ab318c31c8ce286bf04bc3c04319807e041483d86170ba2173c2e981051fe20c64a5d8cee863311bc3c141df83be52ec83d427ba0f642ac81e90af0d4a096c1ea835e84673fc414682571f9e41ea059c617082a02ca020c0270faa3f3a01fc3f1045208cc08285d30b9e3fc414684b3007e42ac0f087d3224a46c478d9015212e0104923830904f612bc6e690b1063205f47db403f8966060c2e981051fe208cc2e892211e3642bc7c2803f1f6d12ce2e9810504660a347f883f10452173c30c840b21563c6c80a81e10fa61f6c892922f27ba42b422f91cd1ed9102e8538f1b0816425a1f8c10520790f9e56b83e7156d0e2e0e28d4e85e70d3c00542b38ef6223a100c4f704ad041608286170c3208046b88af90ba6173c2e882b305e6022c19b84b307e2101c7f7903b071641e2259c34f19de12cc7848f1905c6100c78081831e3912ce0a984071fde426417181831f050fc67848f111e2e0e2e1e9825b06bf0b7c22442f3a192411c12b90a1087a08cc1158f492106406408083d30bda013c7fc8f728567)) (q (ReplayFast.packedGroup 6 0x6ec3458016804303d406b83e2802b008400a82ef005900ee312803f0c3900b60478263005a06c41ad402d811e087424282a72095008600b802101e23192010c02d002a01dc11281b1040617d4302808f04c608748b4917506b600ec030805d1fb2013407a80c705a21214047826306b60a9c09784b11e2a41447d98437004e01a401087a50f4e460c41d81dd06c203da016c01500ee0894114803f0362005c10185f5011e0a9c131821d025e15c4016861d090a45a48ba835b09e622f478a9039007601847ec92ed0e2e010483a4077802a080c6ed8422809b023c153821d025e040c05e83ad0b4a00f6242906c805b023c10e84850195005600a808f043a022c19a402181ae04bc122814b0681005604d804d067e023c153826301ae04bc078801509620d6c010802d01ea1be42a08637083601da016c9450439008619f808f054e035c097821d05820d742848134802b0134078809b067e023c153826301ae0874097801505820da41ae944102690056026809b067e0084318801501ea01dc2a0808f054e098c06b841b056a02a200ac5cf043a0e8405d802d0029008610e8021074202ec13e802d9fae06aa010c33f043a4c2407a808f04c6035c07c802d004202a415a803c81f303d404782a704c6087413282db05f103c6047835e81970f1c183409ba49e0872026c21d0136173c0658235009a03c407c827504e6079c08a8103002e25c416487a281f3023c097849901f10456078821d019608d404d808f04ea1ee43b381a281f3023c09787f10d121f0c31682970fa2005a078c21d019608d404d80f104ea0432078c08f04c6026c09784990b4a0874065823503b60a9c06b81a30ece02f407a835d0df20b5c05440cb81360874065893d0219032e04d85cf011e035c10e812f019616944a282b88197035c15c8015811e04bc10e80150492107a04dc09b043a032c984821d019603c44ba808f054e098c06b812f090a0d7437c8637219903c606585d3043a07d40fd800907ed032e065808f025e0eb4153821d090a12c483682ab0c3e319410580168197174c04782a704c60874097848506a6032c10a82c10c6a2702065c353011e087424282a704c6035c097931d0196088c23983a9288203c484840cb86a6023c10e8485054e098c06b812f002e13bc065853d0c6a0454813906d056a0a3c18b82f7083a0882078c63506b9037649b8a6680af015c8bc40cd907609c2055c4cb0471023e03b821d08da03740e5808f0156105c10e408f843a023c066895301e9033605583c70cf64a3c37f945b043a023c276847f0ab21c8406b812f03420ae404580cd01f20904104828900ba075c12e851701e103e630b8168819b13b409e9340815703740e580ab01ea035c1e640ab822a03e410e808f275e04dc2bf8327286e06bc1b380b50156153c066812d25fe0482096c21d011e04bc0be805b003e120c12e40cd843a023c09693af026e14242bf8327011650dc1d481af06ce02ac09782950c8a40bc0668f0f09da016c2038233114a40b2096c21d096a04b409b8121936e1232083c3db02150376097874705d21e1400b821d0282071407a83b9049a037408383d3025e087400b83b9049a037411d834d064d037610e810d021604b407484ac807b14f413182a708d1005e10e812f08da1e1417480dd007a098c00b81210b4a0eb403b906d056e06a2090c21d0116098c23683b702420ea47ac845316920d6c8254121843a048423681350d360d6a09ac12f20720d3c0834017807a04bc10e846d01ae005c43582b8807b0c9c09782e909de08742368135007a1bdc1a981a9269a225445181410f52072a0a0c0d7028100f610e846d025e1e1406e856f026a067c174803d00ed067e10e812f0cfa097c9a2403d91ca0874045846d025e00f422186c50c56197c2eb801b07f6129a01ec21d011600f42768046807b0874045846d025e011c0ea922122d200f41a781150762197408382b108220b8201ec21d011607541fd8047034e04bc8438235075200f40f58f5912a2007c2ab8433098104d61f2821c81bb04bc174878505ca1c4486b40d7864e0c3410e40b1887a3d2a053d4ab02f61e4a02ace3500a9026e11a832680fb2adc1ba8cce808b0e8c57c4001800202c2012c1ed215d00062b7800109e2058c2dc806b003223da000c24d0001005e153878705560372000c21d08da000403e844705d21e142768163095e0c2400b834b030619741d88f931f920094799401780fa111c1748785034e058c10e8017013601147e683730216035c0ea409b888e1e1417484ed047611dc083401780fa111c3c282e909da026c03e84c7088e1e14174806b043a069c02281350df20d7405381d1002d029e07a8021092a029c488407d80fa495c1a6895300d60ae203ec07d02c6063c8cd834b069a0874236800105d2041c03b82ab09ae0b4a03ec163048611fc9ba888d03b21c2c3c2807d0312067c0eb422b8c4a0d3401f822a849b110410e4243843a0004242808f0f0908b63118331049d08ae0fc824f0c3907a60a984031e3106ce09986bd036607a20fcc625007e45420f6c1531e49075624a90b2832f06fc15f41518a1a00fc31240f183ae13b40c49341059e0aa2066c18725fe24ba054c1f904c9026e32e83b121a9023e0cb84ef0e4e02a42ba867901360fbc1c283c3064e) (ReplayFast.packedGroup 6 0x3f41f688250015065e0458181030a050435c812d0d7a052c0658197068e06d603f808b00e60c0ca2f8193042e387c412860306de07bc2ac8dc4832f01cc15193f306fa03f4497813f0016028437e945682e701fc0458073030206140a08631000604b409085d524a248a432e84d9152a1bb413688170736373c19c843112da08941e5414d832e428420290c2822340f482084052075014e2028fb8801f003c029811101fa093400d879306a90446007805500a6093400d85a50e76044411d8109086600bc4dc80d08223006c071922d04f6022c03f81f7021f01946144053801e015400b8053193e169400d81110c7e48b4087411180a6169439d8055001e052c065823b037a10cc141405380aa014c0a581bd002e3db49338fb680a7005c007805502960534312801b00a64e04178851f02820614088830302e60d1c0cbd0e5060a436a0b9c73b04f209940df919e829b005c007805502964a740a685d704ea195c8ac81d1021e006c8a88133007617d411790b10672118494d82a0821f0604087414d84a601540a580cb029a0604475817306ca065a0b9c253029a0154065818111d6071c0a5817300aa032c0c088eb038e467c13c41a18302118490a8521086606fc1b7811d010a0c420b9d46d04f1053602a80171fe2073c007814b253a006c2e79151026600ec2fa86572162118485685db1e0640540e887350a42095c26d86c9029a17343e987970b42449410282070cca0c24272414d851a480c7f8410f9e824ab47c240e781fa4e442d2400f80aa052c06587630046003c49b809b0bfa18041fe85f307f2074400b80e7033606d453e81bf08ba11641e0814109be043c15090e71f86408402e814d030a4232073c00f013604e2007c0550296039c09e814f07fe003c002805f04fd039e02a80cb0c621d8c011800302e6039c085417381d20eba073c0c102b501561558055002e039c2e79151007617cc49b822103120c7415481a115e60e4415f81732721039e02a80e6835313fc15f40e782d201ec151805907fe24dc18e804080ab0aac35e812d0d720a5403d81a300b203040a783ff27ce2a540d482a7057e23241ac80e70a0e0152155c289049a05a214ac6bd02d10a0e6ec82be84ff115415f427b81fa12e2132c3650875093635e809b007507a635e80f680f701ec13240d78176113c22686bd0a36035a0c4c40b03d2062478e41b39efa1d6408541a3826a01020c4c40b080e42620b1c13d00ed04e60a782be818304f40c4806b04fd027e165852280f7027c207807a813f42a4201909a80f70994204909680eb00041f9807a800301ec2f9813d000200ec0b184010c460d3c03a824d03ae03dc0c8818f0a2e048435d8139099e03040d481b3013e0d141f083cb050501d603d85f302c6188c120808b00e9058e01f824104f501ee0c4813d0442134407b829502c601ec9678627007e141c0908421074d01ee0c4813d0442134407b8f590546068c090832f055201ec21041a38346062409e822109a2075c18e87170be20a540b182a30e1e1b4c1558623084200cc181830107364a32155c34f1a82178214ac163048204f40c4822101ee134c268817302ba05d42f88421055204843138623052a0afa0b1c13d02c60884a4842a9831200ec0fc8948854f42bc861840f21750a9632e88db004b009485d42a3827a03dc0eb831d01760a9c15282a2854f01ac0c4813d04fe05a2152c6bd126e299c048803a84ff09fc12082be85471af42e789371d9e187214bc1f10132042a0c6c18d01290a2609b827e850310348ac427f8116023400c80f104fe21e447b427f8116006413dc06b11ed09ce5c481c5163509968539099080a42d200ac5910029030e061801484c7458c00a4261911e005212fc2ed002905fe0bf801480cb019400a425d89c2005212cc515002909462858014849f09fc00a424d8a0a0052125c24b0029092624b8014848b4c3400a424387760052120cf51002906b60d680148477473c00a4233866600520b0c161002907260e480148033006400a4225872a0052111c47b002908862718014843b126c00a4215893e0052044c0890029082e32d80148413140c00a4013802600520fdc2a5002907d62cc801483db44ec00a41eb86f600520f3d33f00290776a64801483b7242c00a41d9a73600520ebd2e7002907469c9801483974be400a41bba6ba00520d8d307002906be437801483574c6400a41a99fbe00520d3cc310029068e90f8014834347b400a419fa30200520c5c803002906262b380148297162400a414189ea005209ec4f1002904de2b48014826b150c00a412f89f20052096c77f002904863be8014822b15ac00a41038ef6005207cc56d002903de2ca801481eb164c00a40f18b1e005206bc58d0029032e2c58014818f152400a40bb8a8a0052054c18b0312022c019409b8b3a03ac49b408f84c20c3c4a390e880ef47ec00a406180d201640304069802a460403081011fd2242a030c0150a8a45fc080913880bb431479384132161013625d8164808b005401187630b6d01068d28014807b4c1400a402da4360052010cfb9218a12dc84d4017808a2ba200ac021043a21ac00a808f054e098c10e812f002e06c41d685a5090a41b488286992201005e10e846d025e023c2d283ad054e087401e808f002a098c10e82ab06b6))) (q (q (ReplayFast.packedGroup 6 0x4bc0018185021604f401286250036002402f845f026e00341ff809b0bfa023c02e875b09c900960678141025e000c0c2810b027a0d3c012801b00121f8422f80ab026e0034011811b029900960678141025e000c0c2813d036600ac28e803b0186026c01280231b8e1392067c141025e000c0c2813d032e06cc08c80cf069e0d3430a81a107b212540078024834306840bf8013087e1c4406141a18342030c12381d10cba12a412b41a18fba1c4412b81d1095104a637b8243048d033e09781850282000c09e819703660464067834b034212541ec81a30b9e1adc19882430251068e002826308d649e412b41a182421c440b680c2832f042c00d810708be064e00786c0819f0504097800302fa061409e81b3019e046412b8193000a009424a826107b249e20c9c351001e173c24a83310c460f642fa88db076609120b7c16d00b9000e0c2810d017202fc001824926d20d3c1494003830a043405f8183127205f4097813d0492000c0b7801b0fc208e40c6c79311ed05be0d986250456147401d82f3018612640e88246800709243188003025e04f40b381b30d6e07ea0b3c1bb030a060c49c80bb021604bc022813d00361f8402f845d04721b3c02e816d069605460058c28829b04f41c14129848e030a030c12f027a0182093cf7d1fd21b1208ec6b70391046e06380f481033c5c2039078804b04bc0858025027a1d62012c12f026600140118119004a101c791862901021894067812d068e095a040c1331e46206c78585f5045200ec78b812d07a6009e32e88db04ad009608c810b021a04cc002909f1e32009c7f793890102219c9d1901304a60092013c02704b6078448e85e70fae0a1480987f90fea0af41148a3682333c44203903a811f001434f86a7073e3c4c203924d209d008e011808f073e042c22f801a811f04bc011868f005600ec2f9810e80471a3c0978119011e047475480b3073e046c02c8fe9004643ba047c1191d5204bc09480b3073e01647f48023011e1aa409340238ec6032c011845682531a3c097811c824f4184357808e8237415435590e0823304bc09381190d4e1a7c8204119825e046c32e8127207a1a8408c808b068d049e347811d8116189208dc12f00e6095414083548233419435390e4800b059c79090ab058604f479090ab023243043ac8f71114a001400882c324423eec17a81b324cd046679084132155045e02c806881ff3e1c2028f8281db101485140c5a162030e7938407214501e632e84f70299009634e85e6800300940008289031201562f9803a80030004012c28902d100062388289031206cc0d18055048200040358025054a01360b781c5009901560d681a300021972015c5ef007500260a0810d021602640e880eb063a1c7c00d805f00aa4e440688009006e04f41ff87e1226a17f4375845d00ba0de41b9802b067a05b202ac05f013203ac01a86e501a100360068465021601640a5846702120274017801f1586003c02a80d1027a0604045817b07fe047475280c50b460d9c07f4055801a119408592a50302045a006c14b01c6003403c80c308c2148400780550116189419280b280ab0504065800f021a006c08781f90c4a015441b81170f620342061c00d01da032c3b18023018611740cc818d0005030e03c800d01c603a4065800f0ec6008c29286cf077e030c004811701a20434077808b0649045e0a580cb0f06514c88740c381961d8c011852501d211640a084de80f300340c080e301d2043401a801f02520342006c0ed01c603a4065800f0ec6008c1b58079003e030c006811708ba006c01d810f028204ac54a8200821f13f4856816709fa1052006c00f01d203b403c800d01c6007c00780c306d6052c0658763004604f40a08187043e043c2cf8119073e006c3f0845d0d9e046c02e8761067a139208cc14b02a21e0a087c10f045e1892087c0fd001e0e7c00d87e116de35f40938cef1ba623da061c0fd06a901e600489ac801b03a41b580e30196003c3b18023001a007c08c845d02f6006c01d86250bea059c571805509fa40f434a90ac80ab221c12b84ab09ed003e018800f00aa04f40bd8079002e043c00d85cf22a200ec85880c3126d043e0bd813d294e4884940893700ba030e0e8817280f300c4007805501360934a53801a806318c4001812d02421af4007805501961d8c01182a3028205dc0bd817d0036529c3f0922325024f9c11e84c300ba23ac22e816d02160282007c0550296003c35e8121025a1ae41518067003a043c54c807900620afc06181a082e7007405082a080630a8c0a08185030200c454c87e102b64a9411b93e706720794464813f8542434a018c5d52452197426c8a9500620e6c0ad82fd03ca52fa087c00f00ce0a8c35e801d02420284053c71105420172050d227057d019e02a8141001e0a8c3188003025a048435e814b01961d8c01180670fc2029c1b189b707fe4f9c54a85fd01fa0cb4050810d02160ddc05b827704ea04c411c93b9021d028607e81850302022c03f83390796043c1cd832880cf01540a0800f05461ae409681210d7a1d8c011801b030a0604045807f02e6053403388db0606064c41283010e220b1c0da406780e606040c282a30c62000c09681210296032c0cb8711085606f438681eb0b6a4fcc497813f0142019a0ded3e70bfe) (ReplayFast.packedGroup 6 0xbcc1a584931bb6031480a828f0095010e027802f000e042c04c80cd000605040108045014a030c6a788db1a6227846958d3b0e361b6c0ec847d0a721b745a58f1b212e3a5c02183eb295603a40568bbf025600142b1821f0c66220c09281230575013e01786d9019a001c001814101860c7409681cb07120914416873d0526002c66f807129463fc4171821e805f03340108045005e079c12b802302821374061868f0cba11ac168834f04360f4c6988d3b1a9e34ac1a4847d0a72202c24887f910820af444d88f2805f0084022807e800f030c00e8045004203340a0807f03ce001c056804f005e00dc2cf809f04120a7c0ea404fa3d60942022c021018606cc452801d10ca02c40644021809e030c01087e1008a03340a080a70216041c0cb80e300be032c0a580b90492270c1ff8131033a16bc11984c3030e059c14d85271279029e02780210186025e00e82bf244e13fc053404f8042030c017805900ae053c12c81c70176025a010c0cd019e036c061801d003605ec0278af3057e12dc91392410e22008206dc0cd0222006c0c2808b01b3036c01240cf819a033c001801b02f6022c080804f1eee29f419540cf819a030c00e801b02f60afc91392410e220a84010c02121610336066807b019e02ec0f4893b01e1033e067802f0186000400e8865038e0962067c189019b030c000801d00ee000443288a502d2071c0178258818704f4120806b0186000415f40c3825e02fe0608ece817b001c01a829701a102c63278248815b003c08e409f803a001c090949302e647ac0628035006e1ebc96a88c904ad027621e8efe80432bcc0b98020812f01647f4824922fe076c3278480811f04f40b990b08043428c202802080270c0c0098827058a044a041c1a70282000c09e865d010312a4857407f83ba04cc0fd40799e52104c863406582fe2bca027c04f1f69018604f94b880a73edc78284071f69013e0298fb6809304dc230403d82f600f454c94ab04be23da01ec14102f6006c91184c309921f84940809700ba2a6409b84d50216011422e816d01961d6a012c06520f5008e08c903c80270c04181839b104d000e097813d0282000c01180250366012400981810116080c4d1804f007a256c030813303bd0186121816c807b00f42f78128809f421402783d32091013e347803d0bb617bc2f890d12146406c0278a0b209100f6311922b0ba6009c96780ac8027000c024812f027a00940d98141004604340858119010202641e9803d018617c46e687110e261b2c1988115037604840e88c7f0026095c18f88db046a1ec40f280d0807b04a43d0803c809304bc09e80250366008c00186250a3a00ec04585f50232020406183d3007b07fc7858407202500960128073027a04bc024803d00af045c7f48193024d00f60018049004604f40978111007a015c0908fda80af1c4412380ed21890126012817b030204f40978057009204042278061022202cc3538d71087a3d142028f3e80c304bc09e8003004600940c0817b00ae0124080844f011601cc3f092a51fd203bc1cf8d71087a3cf40588c1b06263ce2024c12f027a05040118025030205ec02b808b00e6042403080491fd204dc233825d001a027407589b912cd012653e811101661a9c02481d100f2076447b40498e2213947ba90c50092428a02bc08b00ae29f4084807f017a23da03fc00f0136088c0ad823a80af022c08081a7031900960118003025e04f4086810b0a32015c00d802500be3fa40e883ff0bfa371c00680bf0932092202bc519020e0484012c71102dd008e0018023004a015c04580ce80af00940018023027a04bc06680cf030205ec275811100ca03fc01e80570a22144c06c824f125d015e097813d0282033c0bd84eb030204dc03f8073008a11d407a808f00621b04041810100ae0b347fe9207251224ba02bc1f32526015c19c408381ea0424041845b178e14ac3db8338811f17dc946808f0316148421780d9125d023e039810108a600a41668e07011d033e0a0812f020e052c065810b021a01140cb801b017216ac0988186819b0094011812f0b4e168c06681070196065c0e9934a819b168c0128003025e04f40ad8111007a30a2032d07f080a41e201eca3707a6101483f40258006008c0a0813d025e00940c0817b011608b42e892cf0ba6009c0568065007a004c249826e815b236c7c58ff72106023e16e8c0e804f0c7409688fa804b04bc09e81b30282000c011810d02160464040809907a600940c38c29004e08444c9833907da023c075812d05f60912047c1b3023202041e9810d0d1e0c2438b825711b60b440ec80ad0686528c40584370199009e09581e7004d00960a0812f027a06cc08c800301020f4c0118c29021a057c085809902aa007c14385ab01020464347830903ce353c01382d10f620d0c26c880b000a1fe441d82bd0c7609c2011c003025e008c312822b007e022c0af8155047e043408580371071008e9138003027a04bc011818102f6022c2758111004a04040d388f6804b00942028b871f6a06dc7b54025a0fe3ee47b783d3036e2e02011c13d025e0434085801b0fc2017c11e83ff0bfa0ce42d582870012026c19280048007050409e812f030a05f40858003019e0094115834b0036002402f845f026e00341ff811b0136008c0a64025819e)) (q (ReplayFast.packedGroup 6 0x35240e68008801b000c05f8000800f000c1448001021607c400285bd00b6001c24e81d704960a8c0ab824100ea0c74089865d001a236c04a90c8801b19740268005001a071407090c8801b001421290c8800f000c07b821d000a001c0069189236e17cc024400d800600040188003002600341a581d9000e00040f88289021616f400281ab017600a406e884d25aa10842e98148801b001c0018013000207c41a883f502a1001e001801303fa0004144810b000a0d3c1178007022a06bc00c84210cba12a4179845f1a92433c823869d00210026004800d00230a3480f90f10fbe3caa006c6a70d3a440a004d05901a641ba003c003000a001a001c005027a04bc00e800302fa0024006810d0216074404c805b002e18940fc803f00aa08fc0628023043600dc1e9801f02aa091a006c009003a04bc09e800d0022040c0b9801b244e1c4402e401b8012000c0bb9391057d00460108008801b001409780090022040c0134009800605f400e812f027a0014004801b002e00ac02a807f0019006e002812f00121e0c0a7801b005607e46d782be8037053c002812f001200743c181a90035005e28c803c8013088c004801d025e001409b84610056006a004c00302fa05dc00e812f028204f400292210fc2529c26a9281152a371c01c807910d9000e00e812f000a0024312822b007600ac0fc803f00aa16bc2fa81fb002e000c04d802301be043c0628053202a42b41478942802f04bc0048005005601540fd81f9003a04f45798017018a1ac4029401180aa07e400e80c5027a05ca004c01d00360074097813d012e004409b812f027a1f8400e8005021a00243c989b702160ffc7f480e3013600341cf811b029a149c47b4011825e0014134801d028204f401682330022017401280bb025e04f48bf82490fc200743c9886b015e26dc47b8527015500b600e819b0332067415f83f711ed00960b9829d027100760bd800e80231b3c0089362801f00740a7800f057d0076016800505120234001808b00e604f40c2862500d2019c00e833b1fd213ac006839f02061394858401d805a0234144813d00e601a40338005030a022c3128003207a009405983d3184e42a2007c79314fa003c0b1801d005e12040cf402f801e490401680bb000a078c3c1400f829e03e40e18a7d037e4904913802d005e00c418d8005002e003c0e384af02e61c440b58ab520b500c618e820a805f001401692410f0500b6002802d05120234001808b030206140ee806d005e09546a4402f870200140f6806d11ee031c0ec88d701ce197446d809521d900b603782bf01f203d49139241018202ec00280f7025e1c4400b808e804f07e40158dc680430c740164015826a0504020401382c20002003c13704290016003800501862bcc01480c300ca1332003c005025e0104002812f000e0a24009946302c200541a581d901aa03dc3b1822103e20a5c0d880c30176105c0148143016e108402f801f025605e40a38021112a1f24451802f027500860138007002a001409780bb02c20d2c0ec80f70186105c0148143073607c405b81b105120a5c010852d0026518c3b1847102ea0f449dc86d91e1a09ca013c005000e04bc05d8161002a0d2c0ec80f70186105c014814328c603543b181b108e20a246a780270db20a640a38031112a44a427340318f92228c5d5802f8ac606e2014c12f051252aa013c005000e058400a834b018604bc0d8824708e2353c144829703e203dc05d8417004214b4a3181d9014a03543b181431696009c45387cb17561ea41da8d00804f0e643df8897034a2bd408f820e804302ec28b834b03b200dc06880e5079609aa00ac013018600540638150802b082c0024013800a04bc144844a800f001454c861b025e02440b440058042030c0098001003a001c002807b031208c400a8f431e82100c79f40158026001c03d80d70186000400e8a8703d209f2002c001033e00140b4815b0b5e168c2fc8015150e3d047a1840f1e89005613380310d89001609b8015033e07d43f080011efa22943ac8005004e0a7c0234027800204cc1068291156d0016000829f008e003c0028ae90eae054c04e40218026000454c4013800e008408693b50066004c01380d90221009e0f3800700424ed40a08003021a00cc0c080270c4617bc009846b00521af40e44029821a06040418303132a021c4134027834e030c2e88027259e0202010c02100262b5c1ec895b030a008a010c0c3000e00740a08aef004200a400981d520962b5c0c283d3210d00a65638a6f032a14ec579847d09ba1d8c09681210196052c57e8ad715fe0a2c07d8561057e229c45488970fee1e64a048429097a18c42288147090e05ac0df40218186007405040138186001c0098059021a007402f806314fa0afa009c0070186229400980570219004e06188a51fd20ffc2fe8243026e050400e801300ba06140bd818109d6079c54a82bf027e06fc1b7836506022322009c0c31fd20ffc2fe824302e5001e0668141018600840038003005e06140c080730116079c080846b002601440148061182900be010804500fe013c01780cd0282008402280070046042c00180c300860f641e981d5043604840188133000a060c85685c91f0a18a402580fd03b202d49d1816505c63fc2025c17d00a6008c00181410952) (q (ReplayFast.packedGroup 4 0x122c85e400580022bf40008011001204d40358aef000a000457c800715d2267c44a88a30ee600449138af30382005c0058acb1fc62ab2005c005000204dc003801103822bcc004851315f22ba44cf88a11042227c3ce8895114614f43b9838d020a489c3c88a7315720ad44d491b5001e2aac19f839b001625bc0ac81e500263ffc0b88371023e04ac96880a28027002c001801301e5005e0028001000e00440e08af915d2267c45088210ee60e349138003079244b41138ac700fa0f9ca0891b5157a2a6419f801386b202140c84009826e0022007c00500022be40038ae9133e22844108895114614f43b9863500220eac1de8419157e0cfc3c8800f15e50046006800114de00040e28a82801f0574005c00300150036000814e8017003c0c74009800603c2003c00300ed0006001828902d2000c1448001052e088408581f1000a001c09a838f03564d2407584a4800f000c1448001052e042c00380a90012084c0954009800600040f880070152003408f8289043203dc3b180a500160024318820b0a5a0c742548d4f08f21caa004c003000e02a41448001043207c401a8145033a03dc0498221001208cc05e4009801a000c1448001000e0864005801301523f5c08580eb0cba12a421085f308be00242dc8c288013000c0448289000a) (ReplayFast.packedGroup 1 0x115ae0004001801515dd000e00080050006074457f4003801a00040028747063a0afc105800300d6489c57981730e22)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30467 : (runProg 6 (evenMask 217) (s30467,get4 s30467 0) p30467).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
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
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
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
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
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
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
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
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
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
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [12] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [12] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [12] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [53, 63] [12] 0 0 (by decide))
  have Z6687 := (m.poolC false [53, 63] [60] 0 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h20 h34 h60 h76 h80 h88 h96 h98 h103 h104 h124
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s30467 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3568,Z7550,(R u1 Z3 1)⟩,⟨(R Z957 u20 20),Z4603,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1818,(R Z5322 u20 20),Z1818,Z1818⟩,⟨(R u113 Z2617 113),(R (R Z6193 u34 34) u98 98),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z179,Z3823,(R (R Z7692 u34 34) u98 98),Z179⟩,⟨Z1146,(R Z4780 u8 8),Z1146,Z1146⟩,⟨(R u109 Z2115 109),Z5475,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2828,(R (R Z6496 u34 34) u98 98),Z2828,Z2828⟩⟩,⟨⟨Z380,Z4151,Z7836,Z380⟩,⟨Z1356,(R Z4903 u8 8),Z1356,Z1356⟩,⟨(R u45 Z2299 45),(R Z5662 u96 96),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3038,(R (R Z6754 u34 34) u98 98),Z3038,Z3038⟩⟩,⟨⟨(R u76 Z606 76),Z4356,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R u93 Z1498 93),(R (R Z5197 u20 20) u96 96),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u16 Z2453 16),(R (R Z5851 u60 60) u124 124),(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨(R Z3311 u124 124),(R Z7240 u104 104),(R Z3311 u124 124),(R Z3311 u124 124)⟩⟩⟩,⟨⟨⟨Z35,Z3619,(R Z7610 u104 104),Z35⟩,⟨Z1017,(R (R Z4682 u60 60) u124 124),Z1017,Z1017⟩,⟨(R (R Z1866 u98 98) u104 104),(R (R Z5364 u20 20) u96 96),(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,⟨Z2677,Z6276,Z2677,Z2677⟩⟩,⟨⟨(R u65 Z233 65),Z3879,(R (R Z7738 u34 34) u98 98),(R u65 Z233 65)⟩,⟨Z1191,(R Z4804 u8 8),Z1191,Z1191⟩,⟨Z2178,(R (R Z5518 u60 60) u124 124),Z2178,Z2178⟩,⟨Z2853,(R (R Z6543 u34 34) u98 98),Z2853,Z2853⟩⟩,⟨⟨Z465,Z4198,Z465,Z465⟩,⟨Z1385,Z5093,Z1385,Z1385⟩,⟨(R u109 Z2322 109),(R (R (R Z5714 u60 60) u96 96) u124 124),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z6843 u34 34) u98 98),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z671,(R (R Z4411 u60 60) u124 124),Z671,Z671⟩,⟨(R u93 Z1534 93),(R (R Z5232 u60 60) u124 124),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2505 49),(R (R Z5872 u60 60) u124 124),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3343,Z7314,Z3343,Z3343⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3710,(R (R (R Z7646 u34 34) u88 88) u98 98),(R u1 Z91 1)⟩,⟨Z1042,(R (R Z4712 u60 60) u124 124),Z1042,Z1042⟩,⟨(R Z1946 u34 34),(R Z5403 u20 20),(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨Z2764,Z6392,Z2764,Z2764⟩⟩,⟨⟨Z290,(R Z3999 u8 8),(R (R Z7754 u34 34) u98 98),Z290⟩,⟨(R u29 Z1255 29),(R (R Z4838 u8 8) u96 96),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2217,(R (R Z5569 u60 60) u124 124),Z2217,Z2217⟩,⟨(R (R Z2889 u88 88) u104 104),(R (R Z6568 u34 34) u98 98),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z503,Z4239,Z503,Z503⟩,⟨Z1414,(R Z5139 u96 96),Z1414,Z1414⟩,⟨(R u45 Z2339 45),(R Z5743 u96 96),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3207,(R (R (R Z6993 u34 34) u98 98) u104 104),Z3207,Z3207⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z4503 u60 60) u124 124),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1591 93),(R Z5267 u96 96),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2522,Z6030,Z2522,Z2522⟩,⟨Z3454,(R Z7370 u104 104),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3759,(R Z7673 u88 88),(R u65 Z128 65)⟩,⟨Z1116,(R (R Z4752 u8 8) u20 20),Z1116,Z1116⟩,⟨(R (R u103 Z2024 103) u104 104),Z5438,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2786,Z6440,Z2786,Z2786⟩⟩,⟨⟨Z329,(R (R (R Z4039 u8 8) u60 60) u124 124),(R Z7803 u104 104),Z329⟩,⟨Z1323,(R Z4863 u8 8),Z1323,Z1323⟩,⟨Z2244,(R (R Z5614 u60 60) u124 124),Z2244,Z2244⟩,⟨Z2978,(R Z6616 u104 104),Z2978,Z2978⟩⟩,⟨⟨(R u76 Z547 76),(R (R (R Z4304 u20 20) u60 60) u124 124),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u29 Z1477 29),Z5177,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2394 45),(R (R Z5783 u60 60) u124 124),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3263,Z7093,Z3263,Z3263⟩⟩,⟨⟨(R Z906 u20 20),(R (R (R Z4541 u60 60) u96 96) u124 124),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5302,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2578 49),Z6118,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3501,(R Z7511 u88 88),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3581,Z7565,(R u65 Z21 65)⟩,⟨Z962,(R (R Z4611 u60 60) u124 124),Z962,Z962⟩,⟨Z1826,(R Z5335 u20 20),Z1826,Z1826⟩,⟨(R (R Z2650 u20 20) u60 60),Z6224,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨Z183,Z3830,(R Z7707 u104 104),Z183⟩,⟨Z1152,(R (R Z4784 u8 8) u20 20),Z1152,Z1152⟩,⟨(R u109 Z2128 109),Z5494,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u103 Z2832 103),Z6518,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4170,Z7850,(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1360,Z5064,Z1360,Z1360⟩,⟨(R u45 Z2305 45),Z5693,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3044,(R (R Z6796 u34 34) u98 98),Z3044,Z3044⟩⟩,⟨⟨(R (R u76 Z613 76) u80 80),Z4367,(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,⟨(R u29 Z1502 29),(R Z5206 u20 20),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2467,(R (R Z5857 u60 60) u124 124),Z2467,Z2467⟩,⟨(R (R Z3315 u96 96) u124 124),(R (R Z7252 u34 34) u98 98),(R (R Z3315 u96 96) u124 124),(R (R Z3315 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3647,Z7631,(R u1 Z40 1)⟩,⟨Z1024,Z4694,Z1024,Z1024⟩,⟨Z1871,(R (R (R (R Z5370 u20 20) u60 60) u96 96) u124 124),Z1871,Z1871⟩,⟨(R u49 Z2682 49),Z6350,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z269 u8 8),Z3883,(R (R (R Z7742 u34 34) u98 98) u104 104),(R Z269 u8 8)⟩,⟨(R Z1197 u88 88),(R Z4811 u8 8),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z2186 u98 98),Z5527,(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨Z2857,(R (R Z6550 u34 34) u98 98),Z2857,Z2857⟩⟩,⟨⟨(R u76 Z486 76),(R Z4211 u96 96),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1394,(R (R Z5099 u60 60) u124 124),Z1394,Z1394⟩,⟨(R u109 Z2326 109),(R Z5721 u96 96),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3169,(R (R Z6847 u34 34) u98 98),Z3169,Z3169⟩⟩,⟨⟨Z715,(R Z4427 u96 96),Z715,Z715⟩,⟨Z1553,(R (R Z5244 u60 60) u124 124),Z1553,Z1553⟩,⟨(R u113 Z2509 113),Z5968,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3355,(R (R (R Z7333 u34 34) u88 88) u98 98),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3718,(R (R (R Z7650 u34 34) u88 88) u98 98),(R u1 Z101 1)⟩,⟨(R u93 Z1077 93),Z4718,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1950 u34 34),(R (R (R Z5409 u20 20) u60 60) u124 124),(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨Z2773,Z6408,Z2773,Z2773⟩⟩,⟨⟨Z294,(R Z4011 u8 8),(R (R Z7760 u34 34) u98 98),Z294⟩,⟨(R u93 Z1292 93),(R Z4847 u8 8),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2224,(R (R Z5578 u60 60) u124 124),Z2224,Z2224⟩,⟨(R u49 Z2895 49),Z6578,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z524,(R (R Z4244 u60 60) u124 124),Z524,Z524⟩,⟨(R (R (R Z1439 u12 12) u20 20) u60 60),(R Z5144 u96 96),(R (R (R Z1439 u12 12) u20 20) u60 60),(R (R (R Z1439 u12 12) u20 20) u60 60)⟩,⟨(R u109 Z2359 109),(R (R (R Z5747 u60 60) u96 96) u124 124),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3216,(R (R Z6998 u34 34) u98 98),Z3216,Z3216⟩⟩,⟨⟨(R u16 Z787 16),(R Z4515 u96 96),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u93 Z1595 93),(R (R Z5274 u60 60) u124 124),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2527 49),(R (R Z6062 u34 34) u98 98),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3460,Z7396,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),Z3764,(R Z7678 u88 88),(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨Z1121,(R Z4759 u8 8),Z1121,Z1121⟩,⟨(R (R u103 Z2028 103) u104 104),Z5449,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R Z2808 u39 39),(R (R (R Z6456 u34 34) u88 88) u98 98),(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨(R u103 Z333 103),(R Z4046 u8 8),(R Z7807 u104 104),(R u103 Z333 103)⟩,⟨Z1335,(R (R (R Z4873 u8 8) u60 60) u124 124),Z1335,Z1335⟩,⟨Z2269,(R (R Z5644 u60 60) u124 124),Z2269,Z2269⟩,⟨Z2991,Z6648,Z2991,Z2991⟩⟩,⟨⟨Z555,Z4322,Z555,Z555⟩,⟨(R u93 Z1486 93),(R (R Z5184 u60 60) u124 124),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z5800,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3268,(R (R Z7118 u34 34) u98 98),Z3268,Z3268⟩⟩,⟨⟨Z922,(R Z4546 u96 96),Z922,Z922⟩,⟨Z1765,Z5306,Z1765,Z1765⟩,⟨(R u49 Z2589 49),(R (R Z6132 u34 34) u98 98),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3527,Z7516,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3591,Z7585,(R u65 Z25 65)⟩,⟨Z970,Z4616,Z970,Z970⟩,⟨Z1836,(R Z5342 u20 20),Z1836,Z1836⟩,⟨(R (R Z2654 u20 20) u60 60),Z6252,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨(R u76 Z187 76),Z3866,Z7726,(R u76 Z187 76)⟩,⟨Z1158,(R (R Z4789 u8 8) u20 20),Z1158,Z1158⟩,⟨(R Z2157 u34 34),Z5501,(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨Z2841,(R (R Z6534 u34 34) u98 98),Z2841,Z2841⟩⟩,⟨⟨(R u1 Z408 1),Z4176,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1368,Z5071,Z1368,Z1368⟩,⟨(R u109 Z2314 109),Z5698,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3048 u124 124),(R (R (R Z6819 u34 34) u88 88) u98 98),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R (R u76 Z617 76) u80 80),(R Z4380 u96 96),(R (R u76 Z617 76) u80 80),(R (R u76 Z617 76) u80 80)⟩,⟨(R u29 Z1506 29),Z5215,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R Z2484 u80 80),Z5864,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3319,Z7284,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3672,(R Z7637 u88 88),(R u65 Z63 65)⟩,⟨Z1031,(R (R Z4700 u60 60) u124 124),Z1031,Z1031⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5377 u20 20),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2734,(R (R Z6362 u34 34) u98 98),Z2734,Z2734⟩⟩,⟨⟨Z281,(R Z3978 u8 8),(R (R (R Z7746 u34 34) u98 98) u104 104),Z281⟩,⟨Z1203,(R Z4819 u8 8),Z1203,Z1203⟩,⟨Z2197,(R Z5536 u96 96),Z2197,Z2197⟩,⟨Z2862,(R (R Z6557 u34 34) u98 98),Z2862,Z2862⟩⟩,⟨⟨Z492,Z4219,Z492,Z492⟩,⟨Z1406,Z5111,Z1406,Z1406⟩,⟨(R u45 Z2331 45),(R (R (R Z5735 u60 60) u96 96) u124 124),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3182,Z6877,Z3182,Z3182⟩⟩,⟨⟨(R Z721 u80 80),Z4455,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1557 29),(R (R Z5255 u60 60) u124 124),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2513 113),(R (R Z5992 u34 34) u98 98),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3382,(R Z7340 u88 88),Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z113,Z3729,(R Z7659 u88 88),Z113⟩,⟨Z1091,(R (R Z4724 u60 60) u124 124),Z1091,Z1091⟩,⟨(R Z1974 u104 104),(R Z5413 u20 20),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2777,Z6416,Z2777,Z2777⟩⟩,⟨⟨Z298,(R Z4023 u8 8),(R (R Z7764 u34 34) u98 98),Z298⟩,⟨Z1307,(R (R Z4852 u8 8) u96 96),Z1307,Z1307⟩,⟨Z2236,(R (R Z5584 u60 60) u124 124),Z2236,Z2236⟩,⟨(R u113 Z2933 113),Z6588,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z537 u12 12),(R Z4254 u20 20),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R (R Z1461 u96 96) u124 124),(R (R Z5154 u60 60) u124 124),(R (R Z1461 u96 96) u124 124),(R (R Z1461 u96 96) u124 124)⟩,⟨(R u109 Z2363 109),(R (R (R Z5751 u60 60) u96 96) u124 124),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3237,Z7082,Z3237,Z3237⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4520 u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u16 Z1618 16),Z5281,(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨(R u113 Z2550 113),Z6074,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3472,Z7494,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R (R (R Z167 u8 8) u12 12) u20 20),Z3793,(R Z7684 u88 88),(R (R (R Z167 u8 8) u12 12) u20 20)⟩,⟨Z1138,(R Z4766 u8 8),Z1138,Z1138⟩,⟨Z2044,(R Z5458 u96 96),Z2044,Z2044⟩,⟨Z2817,(R (R Z6464 u88 88) u104 104),Z2817,Z2817⟩⟩,⟨⟨Z340,(R Z4126 u20 20),(R Z7812 u104 104),Z340⟩,⟨Z1344,(R Z4890 u8 8),Z1344,Z1344⟩,⟨(R u76 Z2275 76),(R (R Z5650 u60 60) u124 124),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R Z2995 u124 124),Z6676,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z564,Z4330,Z564,Z564⟩,⟨(R u93 Z1490 93),Z5188,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2420 109),(R (R Z5811 u60 60) u124 124),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3278,(R (R Z7132 u34 34) u98 98),Z3278,Z3278⟩⟩,⟨⟨Z927,(R Z4552 u96 96),Z927,Z927⟩,⟨(R Z1791 u39 39),(R (R Z5311 u60 60) u124 124),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2603 113),Z6154,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3536,(R (R (R Z7523 u34 34) u98 98) u104 104),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3596,(R (R Z7594 u34 34) u98 98),(R u65 Z29 65)⟩,⟨Z984,(R (R Z4662 u60 60) u124 124),Z984,Z984⟩,⟨Z1853,(R Z5358 u20 20),Z1853,Z1853⟩,⟨Z2670,(R Z6262 u104 104),Z2670,Z2670⟩⟩,⟨⟨(R u65 Z221 65),Z3875,(R (R Z7734 u34 34) u98 98),(R u65 Z221 65)⟩,⟨Z1169,(R (R (R (R Z4796 u8 8) u20 20) u60 60) u124 124),Z1169,Z1169⟩,⟨(R Z2161 u34 34),(R (R Z5507 u60 60) u124 124),(R Z2161 u34 34),(R Z2161 u34 34)⟩,⟨Z2847,(R (R (R Z6538 u34 34) u98 98) u104 104),Z2847,Z2847⟩⟩,⟨⟨(R u65 Z447 65),Z4184,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1380,(R (R (R Z5085 u20 20) u60 60) u124 124),Z1380,Z1380⟩,⟨(R u109 Z2318 109),(R (R Z5702 u60 60) u124 124),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3105,(R (R Z6839 u34 34) u98 98),Z3105,Z3105⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4405,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1510 29),Z5220,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2490 49),Z5868,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3333,Z7309,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3689,(R Z7642 u88 88),(R u65 Z69 65)⟩,⟨(R Z1038 u88 88),Z4707,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1928,(R Z5388 u20 20),Z1928,Z1928⟩,⟨Z2750,Z6378,Z2750,Z2750⟩⟩,⟨⟨Z286,(R Z3984 u8 8),(R (R Z7750 u34 34) u98 98),Z286⟩,⟨(R (R Z1224 u8 8) u20 20),(R Z4825 u8 8),(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨Z2210,Z5544,Z2210,Z2210⟩,⟨Z2868,(R (R Z6562 u34 34) u98 98),Z2868,Z2868⟩⟩,⟨⟨(R u76 Z499 76),Z4234,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1410,(R (R Z5124 u60 60) u124 124),Z1410,Z1410⟩,⟨(R u45 Z2335 45),(R Z5739 u96 96),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3198,(R (R Z6961 u34 34) u98 98),Z3198,Z3198⟩⟩,⟨⟨Z750,Z4487,Z750,Z750⟩,⟨(R u29 Z1567 29),(R Z5262 u96 96),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2517 113),Z6004,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3422,(R (R Z7356 u34 34) u98 98),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3738,(R (R Z7664 u88 88) u104 104),(R u65 Z118 65)⟩,⟨Z1107,Z4730,Z1107,Z1107⟩,⟨(R u103 Z2016 103),Z5421,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2782,Z6426,Z2782,Z2782⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),(R Z4030 u8 8),(R Z7769 u104 104),(R (R Z322 u8 8) u39 39)⟩,⟨Z1315,(R (R Z4857 u8 8) u96 96),Z1315,Z1315⟩,⟨Z2240,(R Z5601 u96 96),Z2240,Z2240⟩,⟨Z2946,(R Z6606 u104 104),Z2946,Z2946⟩⟩,⟨⟨(R u76 Z543 76),(R (R Z4272 u20 20) u96 96),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u29 Z1472 29),(R (R Z5162 u60 60) u124 124),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2382,Z5774,Z2382,Z2382⟩,⟨Z3246,Z7086,Z3246,Z3246⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4535 u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u16 Z1626 16),Z5294,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u113 Z2557 113),Z6098,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3493,(R (R (R Z7502 u34 34) u88 88) u98 98),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3799,(R (R Z7688 u34 34) u98 98),(R u76 Z175 76)⟩,⟨(R Z1142 u88 88),(R Z4774 u8 8),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R (R Z2054 u8 8) u39 39),Z5464,(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,⟨(R u103 Z2821 103),(R Z6476 u88 88),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u103 Z344 103),Z4136,Z7824,(R u103 Z344 103)⟩,⟨Z1352,(R (R (R Z4898 u8 8) u60 60) u124 124),Z1352,Z1352⟩,⟨(R u76 Z2286 76),(R Z5657 u96 96),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3015,Z6696,Z3015,Z3015⟩⟩,⟨⟨(R u76 Z599 76),Z4343,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u93 Z1494 93),Z5192,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2424 109),(R (R Z5844 u60 60) u124 124),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3292,(R Z7148 u104 104),Z3292,Z3292⟩⟩,⟨⟨Z933,(R (R Z4580 u60 60) u124 124),Z933,Z933⟩,⟨(R u103 Z1808 103),(R Z5315 u20 20),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2613 113),Z6164,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3547,Z7532,Z3547,Z3547⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3570,Z7553,(R u1 Z18 1)⟩,⟨(R Z958 u20 20),Z4606,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1823,(R Z5323 u20 20),Z1823,Z1823⟩,⟨Z2626,(R (R Z6194 u34 34) u98 98),Z2626,Z2626⟩⟩,⟨⟨Z180,Z3825,(R (R Z7694 u34 34) u98 98),Z180⟩,⟨(R Z1147 u88 88),(R (R (R Z4781 u8 8) u60 60) u124 124),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 Z2116 109),Z5476,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u103 Z2829 103),Z6500,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4156,Z7843,(R (R Z400 u80 80) u88 88)⟩,⟨Z1357,(R Z5057 u20 20),Z1357,Z1357⟩,⟨(R u45 Z2301 45),(R (R Z5669 u60 60) u124 124),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3041,Z6766,Z3041,Z3041⟩⟩,⟨⟨(R u76 Z607 76),(R (R Z4358 u60 60) u124 124),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R u93 Z1499 93),(R Z5198 u20 20),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u16 Z2454 16),Z5853,(R u16 Z2454 16),(R u16 Z2454 16)⟩,⟨(R (R Z3312 u96 96) u124 124),(R (R Z7248 u34 34) u98 98),(R (R Z3312 u96 96) u124 124),(R (R Z3312 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3620,(R Z7611 u104 104),(R u1 Z36 1)⟩,⟨Z1018,(R (R Z4683 u60 60) u124 124),Z1018,Z1018⟩,⟨(R (R Z1867 u98 98) u104 104),(R (R Z5367 u20 20) u96 96),(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨(R Z2678 u124 124),Z6278,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z244,Z3880,(R (R Z7739 u34 34) u98 98),Z244⟩,⟨Z1193,(R Z4806 u8 8),Z1193,Z1193⟩,⟨(R Z2183 u98 98),(R Z5521 u96 96),(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z2854,(R (R Z6544 u34 34) u98 98),Z2854,Z2854⟩⟩,⟨⟨Z466,Z4200,Z466,Z466⟩,⟨Z1386,Z5095,Z1386,Z1386⟩,⟨(R u109 Z2323 109),(R Z5716 u96 96),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z6844 u34 34) u98 98),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u16 Z682 16),Z4418,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u93 Z1535 93),(R Z5236 u96 96),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2506 113),Z5902,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3351,Z7318,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3712,(R (R (R Z7647 u34 34) u88 88) u98 98),(R u1 Z92 1)⟩,⟨(R u29 Z1044 29),Z4714,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1947 u34 34),(R (R (R Z5405 u20 20) u60 60) u124 124),(R Z1947 u34 34),(R Z1947 u34 34)⟩,⟨Z2768,Z6396,Z2768,Z2768⟩⟩,⟨⟨Z291,(R (R Z4006 u8 8) u96 96),(R (R Z7756 u34 34) u98 98),Z291⟩,⟨(R u93 Z1281 93),(R Z4839 u8 8),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2219,Z5572,Z2219,Z2219⟩,⟨(R (R Z2890 u88 88) u104 104),(R Z6570 u104 104),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨Z504,Z4240,Z504,Z504⟩,⟨(R (R Z1434 u12 12) u20 20),(R Z5141 u96 96),(R (R Z1434 u12 12) u20 20),(R (R Z1434 u12 12) u20 20)⟩,⟨(R u109 Z2356 109),(R (R (R Z5744 u60 60) u96 96) u124 124),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3208,(R (R Z6994 u34 34) u98 98),Z3208,Z3208⟩⟩,⟨⟨Z776,(R (R Z4504 u60 60) u124 124),Z776,Z776⟩,⟨(R u93 Z1592 93),Z5268,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2523 49),Z6046,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3455,(R Z7375 u104 104),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3761,(R Z7674 u88 88),(R u65 Z129 65)⟩,⟨Z1117,(R Z4753 u8 8),Z1117,Z1117⟩,⟨(R (R u103 Z2025 103) u104 104),(R (R Z5440 u60 60) u124 124),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2787,Z6444,Z2787,Z2787⟩⟩,⟨⟨(R u103 Z330 103),(R (R (R Z4040 u8 8) u60 60) u124 124),(R Z7804 u104 104),(R u103 Z330 103)⟩,⟨Z1327,(R Z4864 u8 8),Z1327,Z1327⟩,⟨Z2247,(R (R Z5622 u60 60) u124 124),Z2247,Z2247⟩,⟨Z2979,(R Z6622 u104 104),Z2979,Z2979⟩⟩,⟨⟨(R u76 Z548 76),Z4314,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u29 Z1483 29),Z5178,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2395 45),(R (R Z5786 u60 60) u124 124),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3264,(R Z7099 u104 104),Z3264,Z3264⟩⟩,⟨⟨(R Z907 u20 20),(R (R (R Z4542 u60 60) u96 96) u124 124),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5303,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2579 49),Z6128,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3503,(R (R Z7512 u34 34) u98 98),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3583,(R (R Z7570 u88 88) u104 104),(R u65 Z22 65)⟩,⟨Z967,(R (R Z4612 u60 60) u124 124),Z967,Z967⟩,⟨Z1827,(R Z5336 u20 20),Z1827,Z1827⟩,⟨(R Z2651 u20 20),Z6240,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R u76 Z184 76),Z3854,(R Z7709 u104 104),(R u76 Z184 76)⟩,⟨Z1153,(R (R Z4785 u8 8) u20 20),Z1153,Z1153⟩,⟨Z2133,(R (R Z5496 u60 60) u124 124),Z2133,Z2133⟩,⟨(R u103 Z2833 103),Z6520,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4172,Z7852,(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1362,Z5066,Z1362,Z1362⟩,⟨(R u45 Z2306 45),Z5694,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3045,(R (R Z6808 u34 34) u98 98),Z3045,Z3045⟩⟩,⟨⟨(R (R u76 Z614 76) u80 80),Z4368,(R (R u76 Z614 76) u80 80),(R (R u76 Z614 76) u80 80)⟩,⟨(R u29 Z1503 29),Z5208,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2473,(R (R Z5860 u60 60) u124 124),Z2473,Z2473⟩,⟨(R (R Z3316 u96 96) u124 124),(R (R Z7254 u34 34) u98 98),(R (R Z3316 u96 96) u124 124),(R (R Z3316 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3649,(R (R (R Z7633 u34 34) u88 88) u98 98),(R u1 Z41 1)⟩,⟨Z1025,Z4696,Z1025,Z1025⟩,⟨(R u45 Z1880 45),(R (R Z5371 u20 20) u96 96),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u113 Z2708 113),Z6352,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z275,Z3884,(R (R (R Z7743 u34 34) u98 98) u104 104),Z275⟩,⟨(R Z1198 u88 88),(R Z4812 u8 8),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z2187 u98 98),Z5528,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z2858,(R (R Z6552 u34 34) u98 98),Z2858,Z2858⟩⟩,⟨⟨(R u76 Z488 76),(R Z4212 u96 96),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1395,Z5100,Z1395,Z1395⟩,⟨(R u109 Z2328 109),(R (R (R Z5722 u60 60) u96 96) u124 124),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3179,(R Z6860 u104 104),Z3179,Z3179⟩⟩,⟨⟨(R Z718 u80 80),Z4435,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1554 29),(R Z5247 u96 96),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2510 113),Z5980,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3357,(R (R Z7335 u88 88) u104 104),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3719,(R (R (R Z7651 u34 34) u88 88) u98 98),(R u1 Z102 1)⟩,⟨(R u93 Z1082 93),Z4720,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R Z1971 u98 98) u104 104),(R Z5410 u20 20),(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,⟨Z2774,(R (R Z6410 u34 34) u98 98),Z2774,Z2774⟩⟩,⟨⟨Z295,(R Z4012 u8 8),(R (R Z7761 u34 34) u98 98),Z295⟩,⟨(R u93 Z1293 93),(R Z4848 u8 8),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2225,Z5579,Z2225,Z2225⟩,⟨(R u113 Z2921 113),Z6580,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z531,Z4246,Z531,Z531⟩,⟨(R u76 Z1442 76),(R (R (R Z5145 u60 60) u96 96) u124 124),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u109 Z2360 109),(R Z5748 u96 96),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3233,(R (R Z6999 u34 34) u98 98),Z3233,Z3233⟩⟩,⟨⟨(R u16 Z793 16),(R Z4516 u96 96),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R Z1604 u96 96),Z5278,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R u49 Z2529 49),(R (R Z6064 u34 34) u98 98),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3462,Z7490,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3765,(R Z7679 u88 88),(R (R Z164 u8 8) u20 20)⟩,⟨Z1127,(R Z4761 u8 8),Z1127,Z1127⟩,⟨(R u103 Z2029 103),(R (R Z5451 u60 60) u124 124),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R Z2810 u39 39),(R Z6458 u88 88),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z334,(R Z4047 u8 8),(R Z7808 u104 104),Z334⟩,⟨Z1341,(R Z4874 u8 8),Z1341,Z1341⟩,⟨Z2270,Z5645,Z2270,Z2270⟩,⟨Z2992,Z6656,Z2992,Z2992⟩⟩,⟨⟨Z556,(R Z4326 u96 96),Z556,Z556⟩,⟨(R u93 Z1487 93),Z5185,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2411 109),Z5807,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3272,(R (R Z7128 u34 34) u98 98),Z3272,Z3272⟩⟩,⟨⟨Z923,(R Z4547 u96 96),Z923,Z923⟩,⟨Z1773,(R (R Z5307 u60 60) u124 124),Z1773,Z1773⟩,⟨(R u49 Z2590 49),(R Z6138 u104 104),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3528,Z7518,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3593,(R (R Z7588 u34 34) u98 98),(R u65 Z26 65)⟩,⟨Z979,Z4619,Z979,Z979⟩,⟨Z1837,(R Z5347 u20 20),Z1837,Z1837⟩,⟨Z2660,(R (R Z6254 u34 34) u98 98),Z2660,Z2660⟩⟩,⟨⟨Z190,Z3868,Z7727,Z190⟩,⟨Z1160,(R (R Z4790 u8 8) u20 20),Z1160,Z1160⟩,⟨(R Z2158 u34 34),Z5502,(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨Z2843,(R (R Z6535 u34 34) u98 98),Z2843,Z2843⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4178 u60 60) u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1369,(R Z5076 u20 20),Z1369,Z1369⟩,⟨(R u109 Z2315 109),(R (R Z5699 u60 60) u124 124),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3049 u124 124),(R Z6823 u88 88),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z618,Z4386,Z618,Z618⟩,⟨(R u29 Z1507 29),Z5217,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R Z2485 u80 80) u104 104),Z5865,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3320,Z7291,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3674,(R Z7638 u88 88),(R u65 Z64 65)⟩,⟨Z1035,Z4702,Z1035,Z1035⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5378 u20 20),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2742,(R (R Z6364 u34 34) u98 98),Z2742,Z2742⟩⟩,⟨⟨Z282,(R Z3980 u8 8),(R (R (R Z7747 u34 34) u98 98) u104 104),Z282⟩,⟨Z1205,(R Z4821 u8 8),Z1205,Z1205⟩,⟨Z2198,(R Z5537 u96 96),Z2198,Z2198⟩,⟨Z2864,(R (R Z6558 u34 34) u98 98),Z2864,Z2864⟩⟩,⟨⟨(R u76 Z496 76),Z4220,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1407,(R (R Z5112 u60 60) u124 124),Z1407,Z1407⟩,⟨(R u45 Z2332 45),(R Z5736 u96 96),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3183,Z6882,Z3183,Z3183⟩⟩,⟨⟨Z722,(R (R Z4458 u60 60) u124 124),Z722,Z722⟩,⟨(R u29 Z1564 29),Z5256,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2514 113),Z5996,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3384,(R Z7342 u88 88),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3733,(R (R Z7661 u88 88) u104 104),(R u65 Z115 65)⟩,⟨Z1095,(R (R Z4726 u60 60) u124 124),Z1095,Z1095⟩,⟨(R Z1975 u98 98),(R (R (R Z5415 u20 20) u60 60) u124 124),(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨Z2778,(R Z6418 u104 104),Z2778,Z2778⟩⟩,⟨⟨Z299,(R Z4024 u8 8),(R (R Z7766 u34 34) u98 98),Z299⟩,⟨Z1309,(R (R Z4854 u8 8) u96 96),Z1309,Z1309⟩,⟨Z2237,(R (R Z5585 u60 60) u124 124),Z2237,Z2237⟩,⟨(R u113 Z2934 113),Z6596,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u76 Z539 76),(R Z4256 u20 20),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u29 Z1469 29),Z5158,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2364 109),(R Z5752 u96 96),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3242,(R Z7083 u88 88),Z3242,Z3242⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4527 u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u16 Z1623 16),(R (R Z5282 u60 60) u124 124),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2552 113),Z6078,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3488,Z7495,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3794,(R Z7685 u88 88),(R u76 Z172 76)⟩,⟨Z1139,(R Z4767 u8 8),Z1139,Z1139⟩,⟨Z2047,(R Z5459 u96 96),Z2047,Z2047⟩,⟨Z2818,(R Z6468 u88 88),Z2818,Z2818⟩⟩,⟨⟨(R u103 Z341 103),(R Z4128 u20 20),(R Z7815 u104 104),(R u103 Z341 103)⟩,⟨Z1347,(R (R (R Z4891 u8 8) u60 60) u124 124),Z1347,Z1347⟩,⟨(R u76 Z2277 76),(R (R Z5651 u60 60) u124 124),(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R Z2996 u124 124),Z6680,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u76 Z593 76),Z4331,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 Z1491 93),Z5189,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2421 109),(R (R Z5814 u60 60) u124 124),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3279,(R (R Z7134 u34 34) u98 98),Z3279,Z3279⟩⟩,⟨⟨Z930,Z4563,Z930,Z930⟩,⟨(R u103 Z1796 103),Z5312,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2604 113),Z6156,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3540,(R (R Z7524 u34 34) u98 98),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3613,(R (R Z7595 u34 34) u98 98),(R u65 Z30 65)⟩,⟨Z985,(R (R Z4663 u60 60) u124 124),Z985,Z985⟩,⟨Z1854,(R Z5359 u20 20),Z1854,Z1854⟩,⟨Z2673,(R Z6264 u104 104),Z2673,Z2673⟩⟩,⟨⟨(R u65 Z226 65),Z3876,(R (R Z7735 u34 34) u98 98),(R u65 Z226 65)⟩,⟨Z1170,(R (R Z4798 u8 8) u20 20),Z1170,Z1170⟩,⟨(R Z2162 u34 34),Z5511,(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨Z2849,(R (R (R Z6540 u34 34) u98 98) u104 104),Z2849,Z2849⟩⟩,⟨⟨(R u65 Z452 65),Z4188,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1382,(R Z5086 u20 20),Z1382,Z1382⟩,⟨(R u109 Z2319 109),(R (R Z5705 u60 60) u124 124),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R (R Z6840 u34 34) u98 98) u104 104),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4406,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1531 93),Z5223,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2491 49),(R (R Z5869 u60 60) u124 124),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3335,(R (R Z7310 u34 34) u98 98),Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z88,Z3691,(R (R (R Z7643 u34 34) u88 88) u98 98),Z88⟩,⟨Z1039,Z4708,Z1039,Z1039⟩,⟨Z1934,(R Z5389 u20 20),Z1934,Z1934⟩,⟨Z2754,Z6382,Z2754,Z2754⟩⟩,⟨⟨Z287,(R Z3990 u8 8),(R (R Z7751 u34 34) u98 98),Z287⟩,⟨(R (R Z1226 u8 8) u20 20),(R (R Z4827 u8 8) u96 96),(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨Z2211,(R (R Z5548 u60 60) u124 124),Z2211,Z2211⟩,⟨Z2871,(R (R Z6564 u34 34) u98 98),Z2871,Z2871⟩⟩,⟨⟨(R u76 Z500 76),Z4235,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1411,(R Z5127 u96 96),Z1411,Z1411⟩,⟨(R u45 Z2336 45),(R (R (R Z5740 u60 60) u96 96) u124 124),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3199,(R (R Z6974 u88 88) u104 104),Z3199,Z3199⟩⟩,⟨⟨(R Z771 u80 80),Z4495,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1568 29),(R Z5263 u96 96),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2518 113),Z6008,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3427,(R (R Z7357 u34 34) u98 98),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3739,(R (R Z7665 u88 88) u104 104),(R u65 Z125 65)⟩,⟨Z1108,Z4731,Z1108,Z1108⟩,⟨(R u103 Z2019 103),Z5425,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2783,Z6432,Z2783,Z2783⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R Z4034 u8 8),(R Z7773 u104 104),(R (R Z323 u8 8) u39 39)⟩,⟨Z1316,(R (R Z4858 u8 8) u96 96),Z1316,Z1316⟩,⟨Z2241,(R Z5602 u96 96),Z2241,Z2241⟩,⟨Z2952,(R Z6608 u104 104),Z2952,Z2952⟩⟩,⟨⟨(R u76 Z544 76),(R Z4276 u20 20),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u29 Z1473 29),Z5163,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2383 45),(R (R Z5776 u60 60) u124 124),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3258,Z7088,Z3258,Z3258⟩⟩,⟨⟨Z883,(R Z4536 u96 96),Z883,Z883⟩,⟨Z1628,(R (R Z5295 u60 60) u124 124),Z1628,Z1628⟩,⟨Z2575,Z6106,Z2575,Z2575⟩,⟨Z3495,(R Z7503 u88 88),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3800,(R (R (R Z7689 u34 34) u98 98) u104 104),(R u76 Z176 76)⟩,⟨(R Z1143 u88 88),(R Z4775 u8 8),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R (R Z2055 u8 8) u39 39),Z5469,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨Z2822,(R Z6480 u88 88),Z2822,Z2822⟩⟩,⟨⟨(R u103 Z345 103),(R Z4146 u96 96),Z7826,(R u103 Z345 103)⟩,⟨Z1353,(R Z4899 u8 8),Z1353,Z1353⟩,⟨(R Z2289 u124 124),(R Z5658 u96 96),(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨Z3018,Z6698,Z3018,Z3018⟩⟩,⟨⟨(R u76 Z600 76),Z4350,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u93 Z1495 93),(R Z5193 u20 20),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2435,Z5846,Z2435,Z2435⟩,⟨Z3293,(R (R Z7205 u34 34) u98 98),Z3293,Z3293⟩⟩,⟨⟨Z934,Z4595,Z934,Z934⟩,⟨(R u103 Z1809 103),(R Z5317 u20 20),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2614 113),Z6180,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3563,Z7533,Z3563,Z3563⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3575,Z7558,(R u65 Z19 65)⟩,⟨(R Z959 u20 20),Z4608,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1824,(R Z5325 u20 20),Z1824,Z1824⟩,⟨Z2628,(R (R Z6196 u34 34) u98 98),Z2628,Z2628⟩⟩,⟨⟨(R u76 Z181 76),Z3827,(R (R Z7695 u34 34) u98 98),(R u76 Z181 76)⟩,⟨Z1148,(R Z4782 u8 8),Z1148,Z1148⟩,⟨(R u109 Z2121 109),Z5477,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u103 Z2830 103),(R Z6504 u104 104),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4163,Z7845,(R (R Z401 u80 80) u104 104)⟩,⟨Z1358,Z5058,Z1358,Z1358⟩,⟨(R u45 Z2302 45),(R (R Z5677 u60 60) u124 124),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3042,(R (R Z6769 u34 34) u98 98),Z3042,Z3042⟩⟩,⟨⟨(R u76 Z611 76),(R (R Z4359 u60 60) u124 124),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨Z1500,(R Z5203 u20 20),Z1500,Z1500⟩,⟨(R u16 Z2455 16),(R (R Z5854 u60 60) u124 124),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨(R (R Z3313 u96 96) u124 124),(R (R (R Z7249 u34 34) u98 98) u104 104),(R (R Z3313 u96 96) u124 124),(R (R Z3313 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3642,Z7624,(R u1 Z37 1)⟩,⟨Z1019,Z4687,Z1019,Z1019⟩,⟨(R Z1869 u104 104),(R (R Z5368 u20 20) u96 96),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R Z2679 u124 124),Z6280,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z247,Z3881,(R (R Z7740 u34 34) u98 98),Z247⟩,⟨(R Z1195 u88 88),(R Z4809 u8 8),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z2184 u98 98),Z5522,(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨Z2855,(R (R Z6546 u34 34) u98 98),Z2855,Z2855⟩⟩,⟨⟨Z477,Z4203,Z477,Z477⟩,⟨Z1390,Z5097,Z1390,Z1390⟩,⟨(R u109 Z2324 109),(R Z5719 u96 96),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z6845 u34 34) u98 98),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z696,Z4420,Z696,Z696⟩,⟨(R u93 Z1536 93),Z5238,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2507 113),(R Z5907 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3352,(R (R Z7322 u34 34) u98 98),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3715,(R (R (R Z7648 u34 34) u88 88) u98 98),(R u1 Z99 1)⟩,⟨(R u93 Z1070 93),Z4715,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1948,(R Z5406 u20 20),Z1948,Z1948⟩,⟨Z2771,(R Z6402 u88 88),Z2771,Z2771⟩⟩,⟨⟨Z292,(R (R Z4007 u8 8) u96 96),(R (R Z7757 u34 34) u98 98),Z292⟩,⟨(R u93 Z1286 93),(R Z4842 u8 8),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2220,(R (R Z5574 u60 60) u124 124),Z2220,Z2220⟩,⟨(R (R Z2891 u88 88) u104 104),(R Z6572 u104 104),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨Z510,(R (R Z4242 u60 60) u124 124),Z510,Z510⟩,⟨(R (R (R Z1437 u12 12) u20 20) u60 60),(R Z5142 u96 96),(R (R (R Z1437 u12 12) u20 20) u60 60),(R (R (R Z1437 u12 12) u20 20) u60 60)⟩,⟨(R u109 Z2357 109),(R Z5745 u96 96),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3209,(R (R Z6995 u34 34) u98 98),Z3209,Z3209⟩⟩,⟨⟨(R u16 Z780 16),Z4506,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u93 Z1593 93),Z5272,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2524 49),Z6050,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3456,Z7391,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3762,(R Z7675 u88 88),(R u65 Z130 65)⟩,⟨Z1118,(R (R Z4757 u8 8) u96 96),Z1118,Z1118⟩,⟨(R (R u103 Z2026 103) u104 104),Z5441,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2791,(R Z6452 u88 88),Z2791,Z2791⟩⟩,⟨⟨Z331,(R Z4043 u8 8),(R Z7805 u104 104),Z331⟩,⟨Z1329,(R (R (R Z4865 u8 8) u60 60) u124 124),Z1329,Z1329⟩,⟨Z2253,(R (R Z5640 u60 60) u124 124),Z2253,Z2253⟩,⟨Z2989,(R Z6624 u104 104),Z2989,Z2989⟩⟩,⟨⟨Z551,Z4319,Z551,Z551⟩,⟨(R u93 Z1484 93),(R (R Z5180 u60 60) u124 124),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2398 45),(R (R Z5787 u60 60) u124 124),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3266,(R (R (R Z7108 u34 34) u88 88) u98 98),Z3266,Z3266⟩⟩,⟨⟨Z920,(R (R (R Z4543 u60 60) u96 96) u124 124),Z920,Z920⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5304 u60 60) u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2587 49),(R (R Z6130 u34 34) u98 98),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3505,Z7513,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3585,(R Z7575 u88 88),(R u65 Z23 65)⟩,⟨Z968,Z4614,Z968,Z968⟩,⟨Z1828,(R (R (R Z5337 u20 20) u60 60) u124 124),Z1828,Z1828⟩,⟨(R (R Z2652 u20 20) u60 60),Z6244,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R u76 Z185 76),Z3855,(R Z7710 u104 104),(R u76 Z185 76)⟩,⟨Z1154,(R (R Z4786 u8 8) u20 20),Z1154,Z1154⟩,⟨Z2136,Z5499,Z2136,Z2136⟩,⟨Z2835,Z6524,Z2835,Z2835⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4174,(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1363,Z5069,Z1363,Z1363⟩,⟨(R u45 Z2312 45),(R (R Z5695 u60 60) u124 124),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3046 u124 124),Z6809,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u76 Z615 76),Z4374,(R u76 Z615 76),(R u76 Z615 76)⟩,⟨(R u29 Z1504 29),(R Z5211 u96 96),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R Z2482 u104 104),(R (R Z5861 u60 60) u124 124),(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3317,(R Z7269 u104 104),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3651,(R Z7634 u88 88),(R u1 Z43 1)⟩,⟨Z1029,(R (R Z4698 u60 60) u124 124),Z1029,Z1029⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z5373 u20 20),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 Z2714 113),(R Z6356 u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z276,Z3885,(R (R (R Z7744 u34 34) u98 98) u104 104),Z276⟩,⟨(R Z1199 u88 88),(R Z4814 u8 8),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z2188 u98 98),(R (R Z5529 u60 60) u124 124),(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨Z2859,(R (R Z6554 u34 34) u98 98),Z2859,Z2859⟩⟩,⟨⟨(R u76 Z489 76),Z4215,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1401,Z5108,Z1401,Z1401⟩,⟨Z2329,(R Z5732 u96 96),Z2329,Z2329⟩,⟨Z3180,(R Z6862 u104 104),Z3180,Z3180⟩⟩,⟨⟨(R Z719 u80 80),Z4447,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1555 29),Z5249,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2511 113),(R Z5984 u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3359,(R Z7336 u88 88),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3722,(R Z7653 u88 88),(R u1 Z103 1)⟩,⟨(R u93 Z1083 93),(R (R Z4722 u60 60) u124 124),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R Z1972 u98 98) u104 104),(R Z5411 u20 20),(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,⟨Z2775,(R (R Z6412 u34 34) u98 98),Z2775,Z2775⟩⟩,⟨⟨Z296,(R Z4015 u8 8),(R (R Z7762 u34 34) u98 98),Z296⟩,⟨(R u93 Z1299 93),(R (R Z4849 u8 8) u96 96),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2229,Z5580,Z2229,Z2229⟩,⟨(R u113 Z2927 113),Z6584,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z533 u12 12),Z4247,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u76 Z1447 76),(R Z5146 u96 96),(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R u109 Z2361 109),(R Z5749 u96 96),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3234,Z7028,Z3234,Z3234⟩⟩,⟨⟨(R u16 (R (R Z799 u8 8) u12 12) 16),(R Z4518 u96 96),(R u16 (R (R Z799 u8 8) u12 12) 16),(R u16 (R (R Z799 u8 8) u12 12) 16)⟩,⟨(R u16 Z1612 16),Z5279,(R u16 Z1612 16),(R u16 Z1612 16)⟩,⟨(R u49 Z2531 49),Z6066,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3467,(R (R Z7491 u34 34) u98 98),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3773,(R Z7681 u88 88),(R (R Z165 u12 12) u20 20)⟩,⟨Z1128,(R Z4763 u8 8),Z1128,Z1128⟩,⟨Z2041,(R Z5455 u96 96),Z2041,Z2041⟩,⟨Z2815,(R Z6460 u88 88),Z2815,Z2815⟩⟩,⟨⟨(R u103 Z335 103),(R Z4048 u8 8),(R Z7809 u104 104),(R u103 Z335 103)⟩,⟨Z1342,(R Z4875 u8 8),Z1342,Z1342⟩,⟨(R u76 Z2272 76),Z5646,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R Z2993 u124 124),Z6658,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z557,(R Z4327 u96 96),Z557,Z557⟩,⟨(R u93 Z1488 93),Z5186,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2412 109),(R (R Z5808 u60 60) u124 124),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3273,(R (R (R Z7129 u34 34) u98 98) u104 104),Z3273,Z3273⟩⟩,⟨⟨Z924,(R Z4548 u96 96),Z924,Z924⟩,⟨(R Z1788 u39 39),Z5308,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2591 49),(R Z6140 u104 104),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3531,Z7520,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3594,(R (R (R Z7589 u34 34) u98 98) u104 104),(R u65 Z27 65)⟩,⟨Z980,Z4655,Z980,Z980⟩,⟨Z1838,(R (R (R Z5349 u20 20) u60 60) u124 124),Z1838,Z1838⟩,⟨Z2661,(R (R Z6256 u34 34) u98 98),Z2661,Z2661⟩⟩,⟨⟨Z194,Z3873,Z7731,Z194⟩,⟨Z1165,(R (R Z4792 u8 8) u20 20),Z1165,Z1165⟩,⟨Z2159,(R (R Z5503 u60 60) u124 124),Z2159,Z2159⟩,⟨Z2844,(R (R Z6536 u34 34) u98 98),Z2844,Z2844⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4179 u60 60) u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1370,(R Z5082 u20 20),Z1370,Z1370⟩,⟨(R u109 Z2316 109),Z5700,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3050 u124 124),(R Z6828 u88 88),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4402,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1508 29),Z5218,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R Z2486 u80 80) u104 104),(R (R Z5866 u60 60) u124 124),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3325,Z7307,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3675,(R Z7639 u88 88),(R u65 Z66 65)⟩,⟨(R Z1036 u88 88),Z4703,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u109 Z1917 109),(R (R (R Z5379 u20 20) u60 60) u124 124),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2748,Z6366,Z2748,Z2748⟩⟩,⟨⟨Z284,(R Z3982 u8 8),(R (R Z7748 u34 34) u98 98),Z284⟩,⟨Z1210,(R Z4822 u8 8),Z1210,Z1210⟩,⟨Z2199,(R (R (R Z5539 u60 60) u96 96) u124 124),Z2199,Z2199⟩,⟨Z2866,(R (R Z6560 u34 34) u98 98),Z2866,Z2866⟩⟩,⟨⟨(R u76 Z497 76),Z4227,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1408,(R Z5116 u96 96),Z1408,Z1408⟩,⟨(R u45 Z2333 45),(R Z5737 u96 96),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3195,(R (R Z6949 u34 34) u98 98),Z3195,Z3195⟩⟩,⟨⟨Z724,(R (R Z4459 u60 60) u124 124),Z724,Z724⟩,⟨(R u29 Z1565 29),(R Z5259 u96 96),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2515 113),(R Z5998 u104 104),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3385,(R (R Z7353 u34 34) u98 98),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3735,(R (R Z7662 u88 88) u104 104),(R u65 Z116 65)⟩,⟨Z1096,(R (R Z4727 u60 60) u124 124),Z1096,Z1096⟩,⟨(R (R Z1976 u98 98) u104 104),(R (R (R Z5416 u20 20) u60 60) u124 124),(R (R Z1976 u98 98) u104 104),(R (R Z1976 u98 98) u104 104)⟩,⟨Z2780,(R Z6420 u104 104),Z2780,Z2780⟩⟩,⟨⟨Z300,(R Z4027 u8 8),(R (R Z7767 u34 34) u98 98),Z300⟩,⟨Z1310,(R (R Z4855 u8 8) u96 96),Z1310,Z1310⟩,⟨Z2238,(R (R Z5595 u60 60) u124 124),Z2238,Z2238⟩,⟨(R u113 Z2939 113),(R Z6602 u104 104),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u76 Z541 76),(R Z4258 u20 20),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u29 Z1470 29),Z5160,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2365 109),(R (R Z5758 u60 60) u124 124),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3244,Z7084,Z3244,Z3244⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4531 u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1624,Z5283,Z1624,Z1624⟩,⟨(R u113 Z2553 113),Z6082,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3489,Z7499,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z173,Z3795,(R Z7686 u88 88),Z173⟩,⟨Z1140,(R Z4772 u8 8),Z1140,Z1140⟩,⟨(R (R Z2052 u8 8) u39 39),(R Z5460 u96 96),(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨(R u103 Z2819 103),(R Z6470 u88 88),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u103 Z342 103),Z4132,(R Z7816 u104 104),(R u103 Z342 103)⟩,⟨Z1348,(R Z4893 u8 8),Z1348,Z1348⟩,⟨(R u76 Z2281 76),(R Z5654 u96 96),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R Z2998 u124 124),Z6685,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u76 Z594 76),Z4334,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u93 Z1492 93),(R (R Z5190 u60 60) u124 124),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R (R Z5815 u60 60) u124 124),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3280,(R (R Z7135 u34 34) u98 98),Z3280,Z3280⟩⟩,⟨⟨Z931,(R (R Z4578 u60 60) u124 124),Z931,Z931⟩,⟨(R u103 Z1798 103),(R Z5313 u20 20),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2605 113),Z6158,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3545,(R (R Z7525 u34 34) u98 98),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3614,(R Z7608 u104 104),(R u65 Z31 65)⟩,⟨Z986,Z4667,Z986,Z986⟩,⟨Z1864,(R (R (R Z5360 u20 20) u60 60) u124 124),Z1864,Z1864⟩,⟨(R Z2675 u124 124),Z6268,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u65 Z227 65),Z3877,(R (R Z7736 u34 34) u98 98),(R u65 Z227 65)⟩,⟨Z1172,(R Z4799 u8 8),Z1172,Z1172⟩,⟨Z2165,Z5516,Z2165,Z2165⟩,⟨Z2850,(R (R Z6541 u34 34) u98 98),Z2850,Z2850⟩⟩,⟨⟨Z455,(R Z4190 u20 20),Z455,Z455⟩,⟨Z1383,(R Z5087 u20 20),Z1383,Z1383⟩,⟨(R u109 Z2320 109),(R (R Z5706 u60 60) u124 124),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z6841 u34 34) u98 98),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4407,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1532 93),Z5230,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2497 49),(R (R Z5870 u60 60) u124 124),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3337,Z7311,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3707,(R (R (R (R Z7644 u34 34) u88 88) u98 98) u104 104),(R u1 Z89 1)⟩,⟨(R Z1040 u88 88),(R (R Z4710 u60 60) u124 124),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1940,(R Z5398 u20 20),Z1940,Z1940⟩,⟨Z2762,Z6386,Z2762,Z2762⟩⟩,⟨⟨Z288,(R Z3991 u8 8),(R (R Z7752 u34 34) u98 98),Z288⟩,⟨(R (R Z1227 u8 8) u20 20),(R (R (R Z4835 u8 8) u60 60) u124 124),(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨Z2212,Z5549,Z2212,Z2212⟩,⟨Z2877,(R (R Z6565 u34 34) u98 98),Z2877,Z2877⟩⟩,⟨⟨(R u76 Z501 76),Z4236,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1412,Z5131,Z1412,Z1412⟩,⟨(R u45 Z2337 45),(R Z5741 u96 96),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3205,(R (R Z6982 u34 34) u98 98),Z3205,Z3205⟩⟩,⟨⟨(R Z772 u80 80),Z4498,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1569 29),(R Z5264 u96 96),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2519 113),Z6016,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3451,(R (R Z7359 u34 34) u98 98),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3756,(R (R Z7666 u88 88) u104 104),(R u65 Z126 65)⟩,⟨Z1111,Z4732,Z1111,Z1111⟩,⟨(R u103 Z2021 103),Z5426,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2784,Z6434,Z2784,Z2784⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),(R Z4036 u8 8),(R Z7774 u104 104),(R (R Z325 u8 8) u39 39)⟩,⟨Z1321,(R Z4861 u8 8),Z1321,Z1321⟩,⟨Z2242,(R Z5603 u96 96),Z2242,Z2242⟩,⟨Z2963,(R Z6612 u104 104),Z2963,Z2963⟩⟩,⟨⟨(R u76 Z545 76),(R Z4298 u20 20),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u29 Z1474 29),Z5172,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2385 45),Z5779,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3260,Z7089,Z3260,Z3260⟩⟩,⟨⟨(R Z904 u20 20),(R Z4538 u96 96),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5300 u60 60) u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2576 49),Z6108,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3496,(R Z7505 u88 88),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z177,Z3818,(R (R Z7690 u34 34) u98 98),Z177⟩,⟨(R Z1144 u88 88),(R Z4778 u8 8),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u45 Z2084 45),(R (R Z5470 u60 60) u124 124),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u103 Z2823 103),(R Z6488 u88 88),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u103 Z346 103),(R Z4147 u96 96),Z7831,(R u103 Z346 103)⟩,⟨Z1354,(R (R (R Z4901 u8 8) u60 60) u124 124),Z1354,Z1354⟩,⟨(R u45 Z2297 45),(R (R (R Z5660 u60 60) u96 96) u124 124),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3023 u60 60),Z6708,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u76 Z601 76),Z4351,(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R u93 Z1496 93),(R Z5194 u20 20),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u16 Z2442 16),(R (R Z5847 u60 60) u124 124),(R u16 Z2442 16),(R u16 Z2442 16)⟩,⟨Z3298,Z7208,Z3298,Z3298⟩⟩,⟨⟨Z936,Z4596,Z936,Z936⟩,⟨(R u103 Z1810 103),(R Z5318 u20 20),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2615 113),(R Z6188 u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3564,Z7546,Z3564,Z3564⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3579,Z7560,(R u65 Z20 65)⟩,⟨(R Z960 u20 20),(R (R Z4610 u60 60) u124 124),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1825,(R Z5328 u20 20),Z1825,Z1825⟩,⟨(R Z2649 u60 60),Z6218,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u76 Z182 76),Z3829,(R (R Z7696 u34 34) u98 98),(R u76 Z182 76)⟩,⟨Z1149,(R Z4783 u8 8),Z1149,Z1149⟩,⟨(R u109 Z2122 109),(R (R Z5478 u60 60) u124 124),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2831,Z6508,Z2831,Z2831⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4167,Z7847,(R (R Z402 u88 88) u104 104)⟩,⟨Z1359,Z5060,Z1359,Z1359⟩,⟨(R u45 Z2303 45),(R (R Z5690 u60 60) u124 124),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3043,Z6770,Z3043,Z3043⟩⟩,⟨⟨(R (R u76 Z612 76) u80 80),Z4362,(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨(R u29 Z1501 29),(R (R (R Z5205 u20 20) u60 60) u124 124),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2456,Z5855,Z2456,Z2456⟩,⟨(R Z3314 u96 96),(R (R Z7251 u34 34) u98 98),(R Z3314 u96 96),(R Z3314 u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3645,Z7626,(R u1 Z38 1)⟩,⟨Z1023,Z4691,Z1023,Z1023⟩,⟨(R (R Z1870 u98 98) u104 104),(R (R Z5369 u20 20) u96 96),(R (R Z1870 u98 98) u104 104),(R (R Z1870 u98 98) u104 104)⟩,⟨(R Z2680 u124 124),Z6288,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z267,Z3882,(R (R (R Z7741 u34 34) u98 98) u104 104),Z267⟩,⟨(R Z1196 u88 88),(R (R (R Z4810 u8 8) u60 60) u124 124),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2185,Z5526,Z2185,Z2185⟩,⟨Z2856,(R (R Z6548 u34 34) u98 98),Z2856,Z2856⟩⟩,⟨⟨Z478,(R Z4210 u96 96),Z478,Z478⟩,⟨Z1393,Z5098,Z1393,Z1393⟩,⟨(R u109 Z2325 109),(R Z5720 u96 96),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3158,(R (R Z6846 u34 34) u98 98),Z3158,Z3158⟩⟩,⟨⟨Z714,(R Z4426 u96 96),Z714,Z714⟩,⟨(R Z1552 u96 96),Z5243,(R Z1552 u96 96),(R Z1552 u96 96)⟩,⟨(R u113 Z2508 113),Z5954,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3353,Z7323,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3716,(R (R (R Z7649 u34 34) u88 88) u98 98),(R u1 Z100 1)⟩,⟨(R u93 Z1076 93),Z4716,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1949 u34 34),(R Z5408 u20 20),(R Z1949 u34 34),(R Z1949 u34 34)⟩,⟨Z2772,(R Z6404 u88 88),Z2772,Z2772⟩⟩,⟨⟨Z293,(R (R Z4008 u8 8) u96 96),(R (R Z7758 u34 34) u98 98),Z293⟩,⟨(R u93 Z1287 93),(R (R (R Z4846 u8 8) u60 60) u124 124),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2223,Z5577,Z2223,Z2223⟩,⟨(R (R Z2892 u88 88) u104 104),Z6576,(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨Z512,(R (R Z4243 u60 60) u124 124),Z512,Z512⟩,⟨(R (R (R Z1438 u12 12) u20 20) u60 60),(R Z5143 u96 96),(R (R (R Z1438 u12 12) u20 20) u60 60),(R (R (R Z1438 u12 12) u20 20) u60 60)⟩,⟨(R u109 Z2358 109),(R Z5746 u96 96),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3211,(R (R Z6996 u34 34) u98 98),Z3211,Z3211⟩⟩,⟨⟨(R u16 Z781 16),Z4507,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u93 Z1594 93),Z5273,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2526 49),Z6058,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3458,Z7395,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z141,Z3763,(R Z7677 u88 88),Z141⟩,⟨Z1119,(R Z4758 u8 8),Z1119,Z1119⟩,⟨(R (R u103 Z2027 103) u104 104),(R Z5443 u96 96),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2796,(R (R (R Z6454 u34 34) u88 88) u98 98),Z2796,Z2796⟩⟩,⟨⟨Z332,(R Z4044 u8 8),(R Z7806 u104 104),Z332⟩,⟨Z1330,(R Z4872 u8 8),Z1330,Z1330⟩,⟨(R (R Z2267 u12 12) u60 60),Z5643,(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,⟨Z2990,(R Z6626 u104 104),Z2990,Z2990⟩⟩,⟨⟨Z554,Z4320,Z554,Z554⟩,⟨(R u93 Z1485 93),Z5183,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2409 109),(R (R Z5799 u60 60) u124 124),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3267,(R (R Z7110 u88 88) u104 104),Z3267,Z3267⟩⟩,⟨⟨Z921,(R (R (R Z4544 u60 60) u96 96) u124 124),Z921,Z921⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5305,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2588 49),(R (R Z6131 u34 34) u98 98),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3506,Z7515,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3589,(R Z7577 u88 88),(R u65 Z24 65)⟩,⟨Z969,Z4615,Z969,Z969⟩,⟨Z1835,(R (R Z5341 u20 20) u96 96),Z1835,Z1835⟩,⟨(R (R Z2653 u20 20) u60 60),(R Z6248 u88 88),(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨Z186,Z3861,(R Z7711 u104 104),Z186⟩,⟨Z1155,(R (R Z4787 u8 8) u20 20),Z1155,Z1155⟩,⟨Z2152,(R (R Z5500 u60 60) u124 124),Z2152,Z2152⟩,⟨Z2840,Z6528,Z2840,Z2840⟩⟩,⟨⟨Z406,Z4175,Z406,Z406⟩,⟨Z1364,(R (R Z5070 u60 60) u124 124),Z1364,Z1364⟩,⟨(R u109 Z2313 109),Z5697,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3047 u124 124),(R Z6818 u88 88),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R (R u76 Z616 76) u80 80),(R Z4378 u96 96),(R (R u76 Z616 76) u80 80),(R (R u76 Z616 76) u80 80)⟩,⟨(R u29 Z1505 29),Z5213,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2483 u80 80) u104 104),(R (R Z5863 u60 60) u124 124),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3318,(R Z7271 u104 104),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3671,(R (R Z7635 u88 88) u104 104),(R u65 Z62 65)⟩,⟨Z1030,(R (R Z4699 u60 60) u124 124),Z1030,Z1030⟩,⟨(R u109 Z1906 109),(R Z5375 u20 20),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2731,Z6360,Z2731,Z2731⟩⟩,⟨⟨Z277,Z3886,(R (R (R Z7745 u34 34) u98 98) u104 104),Z277⟩,⟨Z1200,(R (R Z4815 u8 8) u96 96),Z1200,Z1200⟩,⟨Z2189,(R Z5535 u96 96),Z2189,Z2189⟩,⟨Z2860,(R (R Z6556 u34 34) u98 98),Z2860,Z2860⟩⟩,⟨⟨Z491,Z4216,Z491,Z491⟩,⟨Z1404,Z5110,Z1404,Z1404⟩,⟨(R u45 Z2330 45),(R Z5734 u96 96),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3181,Z6875,Z3181,Z3181⟩⟩,⟨⟨(R Z720 u80 80),Z4451,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1556 29),Z5253,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2512 113),(R (R Z5990 u34 34) u98 98),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3373,(R Z7337 u88 88),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3724,(R Z7654 u88 88),(R u1 Z104 1)⟩,⟨(R u93 Z1088 93),(R (R Z4723 u60 60) u124 124),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R (R Z1973 u98 98) u104 104),(R (R (R Z5412 u20 20) u60 60) u124 124),(R (R Z1973 u98 98) u104 104),(R (R Z1973 u98 98) u104 104)⟩,⟨Z2776,Z6414,Z2776,Z2776⟩⟩,⟨⟨Z297,(R Z4016 u8 8),(R (R Z7763 u34 34) u98 98),Z297⟩,⟨Z1304,(R (R Z4850 u8 8) u96 96),Z1304,Z1304⟩,⟨Z2235,(R (R Z5581 u60 60) u124 124),Z2235,Z2235⟩,⟨(R u113 Z2928 113),Z6586,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z536 u12 12),Z4250,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u76 Z1453 76),(R Z5147 u96 96),(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨(R u109 Z2362 109),(R (R (R Z5750 u60 60) u96 96) u124 124),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3235,Z7054,Z3235,Z3235⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4519 u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1617,Z5280,Z1617,Z1617⟩,⟨(R u113 Z2549 113),(R Z6070 u104 104),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3471,Z7492,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u8 8) u12 12) u20 20),Z3774,(R Z7682 u88 88),(R (R (R Z166 u8 8) u12 12) u20 20)⟩,⟨Z1131,(R (R (R Z4765 u8 8) u60 60) u124 124),Z1131,Z1131⟩,⟨Z2042,(R Z5457 u96 96),Z2042,Z2042⟩,⟨(R u103 Z2816 103),(R (R Z6462 u88 88) u104 104),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u103 Z336 103),Z4124,(R Z7811 u104 104),(R u103 Z336 103)⟩,⟨Z1343,(R (R (R Z4886 u8 8) u60 60) u124 124),Z1343,Z1343⟩,⟨Z2273,(R (R Z5647 u60 60) u124 124),Z2273,Z2273⟩,⟨(R Z2994 u124 124),Z6660,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z558,(R Z4328 u96 96),Z558,Z558⟩,⟨(R u93 Z1489 93),(R (R Z5187 u60 60) u124 124),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z5809,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3274,(R (R Z7131 u34 34) u98 98),Z3274,Z3274⟩⟩,⟨⟨Z926,(R Z4550 u96 96),Z926,Z926⟩,⟨Z1789,(R (R Z5310 u60 60) u124 124),Z1789,Z1789⟩,⟨(R u113 Z2602 113),Z6146,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3533,(R (R Z7522 u34 34) u98 98),Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3595,(R (R Z7590 u34 34) u98 98),(R u65 Z28 65)⟩,⟨Z983,Z4659,Z983,Z983⟩,⟨Z1852,(R (R Z5352 u20 20) u96 96),Z1852,Z1852⟩,⟨Z2667,Z6260,Z2667,Z2667⟩⟩,⟨⟨(R u1 Z195 1),Z3874,(R (R (R Z7733 u34 34) u98 98) u104 104),(R u1 Z195 1)⟩,⟨Z1167,(R (R Z4795 u8 8) u20 20),Z1167,Z1167⟩,⟨(R Z2160 u34 34),(R (R Z5506 u60 60) u124 124),(R Z2160 u34 34),(R Z2160 u34 34)⟩,⟨Z2846,(R (R (R Z6537 u34 34) u98 98) u104 104),Z2846,Z2846⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4180 u60 60) u124 124),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1375,(R Z5083 u20 20),Z1375,Z1375⟩,⟨(R u109 Z2317 109),Z5701,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3051,(R (R Z6829 u34 34) u98 98),Z3051,Z3051⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4403,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1509 29),(R (R Z5219 u60 60) u124 124),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R Z2487 u80 80) u104 104),(R (R Z5867 u60 60) u124 124),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3328,(R Z7308 u88 88),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3677,(R Z7640 u88 88),(R u65 Z67 65)⟩,⟨(R Z1037 u88 88),Z4704,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1924,(R Z5380 u20 20),Z1924,Z1924⟩,⟨Z2749,Z6368,Z2749,Z2749⟩⟩,⟨⟨Z285,(R Z3983 u8 8),(R (R Z7749 u34 34) u98 98),Z285⟩,⟨Z1216,(R (R (R Z4823 u8 8) u60 60) u124 124),Z1216,Z1216⟩,⟨Z2209,(R Z5541 u96 96),Z2209,Z2209⟩,⟨Z2867,(R (R Z6561 u34 34) u98 98),Z2867,Z2867⟩⟩,⟨⟨(R u76 Z498 76),Z4231,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1409,Z5120,Z1409,Z1409⟩,⟨(R u45 Z2334 45),(R Z5738 u96 96),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3197,Z6952,Z3197,Z3197⟩⟩,⟨⟨(R u16 Z729 16),Z4467,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u29 Z1566 29),(R Z5261 u96 96),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2516 113),(R Z6000 u104 104),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3386,(R (R (R Z7354 u34 34) u98 98) u104 104),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3737,(R (R Z7663 u88 88) u104 104),(R u65 Z117 65)⟩,⟨Z1101,(R (R Z4728 u60 60) u124 124),Z1101,Z1101⟩,⟨(R u103 Z2015 103),(R Z5417 u20 20),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2781,Z6424,Z2781,Z2781⟩⟩,⟨⟨(R Z321 u8 8),(R Z4028 u8 8),(R (R Z7768 u34 34) u98 98),(R Z321 u8 8)⟩,⟨Z1311,(R (R (R (R Z4856 u8 8) u60 60) u96 96) u124 124),Z1311,Z1311⟩,⟨Z2239,(R Z5599 u96 96),Z2239,Z2239⟩,⟨Z2942,(R Z6604 u104 104),Z2942,Z2942⟩⟩,⟨⟨(R u76 Z542 76),(R (R Z4270 u20 20) u96 96),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u29 Z1471 29),Z5161,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2381,(R (R Z5771 u60 60) u124 124),Z2381,Z2381⟩,⟨Z3245,(R (R Z7085 u34 34) u98 98),Z3245,Z3245⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4534 u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u16 Z1625 16),Z5284,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u113 Z2555 113),Z6086,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3491,(R Z7501 u88 88),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z174,Z3797,(R Z7687 u88 88),Z174⟩,⟨Z1141,(R (R Z4773 u8 8) u96 96),Z1141,Z1141⟩,⟨(R (R Z2053 u8 8) u39 39),(R (R (R Z5461 u60 60) u96 96) u124 124),(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨Z2820,(R Z6472 u88 88),Z2820,Z2820⟩⟩,⟨⟨Z343,Z4134,(R Z7817 u104 104),Z343⟩,⟨Z1349,(R (R (R Z4895 u8 8) u60 60) u124 124),Z1349,Z1349⟩,⟨(R u76 Z2283 76),(R Z5656 u96 96),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z2999,Z6687,Z2999,Z2999⟩⟩,⟨⟨(R u76 Z595 76),Z4336,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u93 Z1493 93),(R (R Z5191 u60 60) u124 124),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z5840 u60 60) u124 124),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3284,(R Z7137 u104 104),Z3284,Z3284⟩⟩,⟨⟨Z932,(R (R Z4579 u60 60) u124 124),Z932,Z932⟩,⟨Z1800,(R Z5314 u20 20),Z1800,Z1800⟩,⟨(R u113 Z2612 113),Z6162,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3546,(R (R Z7528 u34 34) u98 98),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3615,(R Z7609 u104 104),(R u65 Z34 65)⟩,⟨Z988,Z4671,Z988,Z988⟩,⟨(R (R Z1865 u98 98) u104 104),(R (R Z5363 u20 20) u96 96),(R (R Z1865 u98 98) u104 104),(R (R Z1865 u98 98) u104 104)⟩,⟨(R Z2676 u124 124),Z6270,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R u65 Z232 65),Z3878,(R (R Z7737 u34 34) u98 98),(R u65 Z232 65)⟩,⟨Z1186,(R (R Z4802 u8 8) u96 96),Z1186,Z1186⟩,⟨Z2166,Z5517,Z2166,Z2166⟩,⟨Z2852,(R (R Z6542 u34 34) u98 98),Z2852,Z2852⟩⟩,⟨⟨Z459,Z4195,Z459,Z459⟩,⟨Z1384,(R Z5091 u96 96),Z1384,Z1384⟩,⟨(R u109 Z2321 109),(R Z5711 u96 96),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z6842 u34 34) u98 98),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4410 u60 60) u124 124),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1533 93),Z5231,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2498 49),Z5871,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3339,Z7313,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3708,(R (R (R Z7645 u34 34) u88 88) u98 98),(R u1 Z90 1)⟩,⟨(R Z1041 u88 88),(R (R Z4711 u60 60) u124 124),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R Z1945 u34 34),(R (R (R Z5400 u20 20) u60 60) u124 124),(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨Z2763,Z6388,Z2763,Z2763⟩⟩,⟨⟨Z289,(R Z3994 u8 8),(R (R Z7753 u34 34) u98 98),Z289⟩,⟨Z1254,(R Z4837 u8 8),Z1254,Z1254⟩,⟨Z2215,(R (R Z5556 u60 60) u124 124),Z2215,Z2215⟩,⟨(R Z2887 u104 104),(R (R Z6566 u34 34) u98 98),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨Z502,Z4238,Z502,Z502⟩,⟨Z1413,(R (R Z5135 u60 60) u124 124),Z1413,Z1413⟩,⟨(R u45 Z2338 45),(R Z5742 u96 96),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3206,(R (R Z6992 u34 34) u98 98),Z3206,Z3206⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4502 u60 60) u124 124),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1590 93),(R (R (R Z5265 u60 60) u96 96) u124 124),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2521 113),Z6024,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3452,(R Z7362 u104 104),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3758,(R Z7671 u88 88),(R u65 Z127 65)⟩,⟨Z1114,(R Z4751 u8 8),Z1114,Z1114⟩,⟨(R u103 Z2022 103),(R (R Z5428 u60 60) u124 124),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2785,Z6436,Z2785,Z2785⟩⟩,⟨⟨Z328,(R (R (R Z4038 u8 8) u60 60) u124 124),(R Z7801 u104 104),Z328⟩,⟨Z1322,(R Z4862 u8 8),Z1322,Z1322⟩,⟨Z2243,(R (R (R Z5605 u60 60) u96 96) u124 124),Z2243,Z2243⟩,⟨Z2965,(R Z6614 u104 104),Z2965,Z2965⟩⟩,⟨⟨(R u76 Z546 76),(R (R (R Z4302 u20 20) u60 60) u124 124),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u29 Z1475 29),(R (R Z5175 u60 60) u124 124),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2386 45),(R (R Z5780 u60 60) u124 124),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3261,Z7091,Z3261,Z3261⟩⟩,⟨⟨(R Z905 u20 20),(R Z4540 u96 96),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5301,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2577 49),Z6114,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3498,(R Z7506 u88 88),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3821,(R (R Z7691 u34 34) u98 98),(R u76 Z178 76)⟩,⟨(R Z1145 u88 88),(R Z4779 u8 8),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u109 Z2110 109),Z5471,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u103 Z2827 103),(R (R Z6494 u34 34) u98 98),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z347,(R Z4148 u96 96),Z7833,Z347⟩,⟨Z1355,(R (R (R Z4902 u8 8) u60 60) u124 124),Z1355,Z1355⟩,⟨(R u45 Z2298 45),(R Z5661 u96 96),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3037,(R (R Z6721 u34 34) u98 98),Z3037,Z3037⟩⟩,⟨⟨(R u76 Z605 76),Z4354,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u93 Z1497 93),(R Z5196 u20 20),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2452,(R (R Z5850 u60 60) u124 124),Z2452,Z2452⟩,⟨Z3304,(R Z7237 u88 88),Z3304,Z3304⟩⟩,⟨⟨Z953,Z4599,Z953,Z953⟩,⟨Z1815,(R Z5321 u20 20),Z1815,Z1815⟩,⟨(R u113 Z2616 113),Z6192,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3566,Z7548,Z3566,Z3566⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30467 ok30467)
