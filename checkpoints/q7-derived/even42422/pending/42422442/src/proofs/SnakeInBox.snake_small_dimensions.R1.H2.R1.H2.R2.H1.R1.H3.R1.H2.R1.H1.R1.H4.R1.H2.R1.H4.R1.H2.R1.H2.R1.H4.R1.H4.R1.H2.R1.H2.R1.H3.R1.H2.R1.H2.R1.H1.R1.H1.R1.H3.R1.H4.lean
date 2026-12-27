import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s24215 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17047249022) (lf 57349) (lf 57349)) (node (lf 1062944631225090188) (lf 7822338321638029361206) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1827019) (lf 936839987327336486) (lf 1827019) (lf 1827019)) (lf 140754200477940)) (node (node (lf 1122439) (lf 131948912050192) (lf 1122439) (lf 1122439)) (node (lf 135801968418967) (lf 14227865684) (lf 135801968418967) (lf 135801968418967)) (node (lf 7986864231) (lf 140751447720016) (lf 7986864231) (lf 7986864231)) (lf 3440925)) (node (node (lf 1252030384766599174) (lf 810742495222071340) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 1613893) (lf 1130538756467507222) (lf 1613893) (lf 1613893)) (lf 132507057627309) (lf 3539297)) (node (node (lf 56628540203047) (lf 9371864819434403758126) (lf 56628540203047) (lf 56628540203047)) (node (lf 53331750395921) (lf 130851011411976) (lf 53331750395921) (lf 53331750395921)) (lf 7852433461) (lf 136352529055760))) (node (node (node (lf 1335435) (lf 139646433230915) (lf 1335435) (lf 1335435)) (node (lf 1071961176664260774) (lf 1080963973644025910) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1585320401457315920) (lf 16375513144) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 1720444884026638398)) (node (node (lf 3020038157) (lf 1080980466318344208) (lf 3020038157) (lf 3020038157)) (node (lf 66524816023605) (lf 1080980466318442580) (lf 66524816023605) (lf 66524816023605)) (lf 1908841) (lf 3359023)) (node (node (lf 14429642899) (lf 11543248940) (lf 14429642899) (lf 14429642899)) (node (lf 12027736550504384708614) (lf 16846225512) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 132507192058031) (lf 3342701)) (node (node (lf 8486322021408760414342) (lf 1116988373153349678) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 64327135158293) (lf 936825693676175372) (lf 64327135158293) (lf 64327135158293)) (lf 69827109511223) (lf 12080144436))) (node (node (node (lf 13221568645) (lf 94564442800144) (lf 13221568645) (lf 13221568645)) (node (lf 31339638579237) (lf 963886874261880896) (lf 31339638579237) (lf 31339638579237)) (node (lf 1990891) (lf 16509747288) (lf 1990891) (lf 1990891)) (lf 17249009904)) (node (node (lf 95667109314694) (lf 7527082322370501181480) (lf 95667109314694) (lf 95667109314694)) (node (lf 2056371) (lf 137997836550152) (lf 2056371) (lf 2056371)) (lf 132506789388457) (lf 3522881)) (node (node (lf 122058542596238) (lf 8855392013067104190508) (lf 122058542596238) (lf 122058542596238)) (node (lf 127557309087940) (lf 138001863344196) (lf 127557309087940) (lf 127557309087940)) (lf 1657386792662138960) (lf 3187075)) (node (node (lf 128104447402149) (lf 112162266251316) (lf 128104447402149) (lf 128104447402149)) (node (lf 65426915254355) (lf 7305658333195195957270) (lf 65426915254355) (lf 65426915254355)) (lf 136905775308983) (lf 116553870237760))) (node (node (node (lf 10134560903) (lf 954862082686615568) (lf 10134560903) (lf 10134560903)) (node (lf 134702322458773) (lf 13690994764) (lf 134702322458773) (lf 134702322458773)) (node (lf 15906709733) (lf 140751447654456) (lf 15906709733) (lf 15906709733)) (lf 3178761)) (node (node (lf 945853788350218387) (lf 954855486422417448) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 17114325167) (lf 137998641856532) (lf 17114325167) (lf 17114325167)) (lf 16040943787) (lf 3424597)) (node (node (lf 125905692598437) (lf 7527091332868290822190) (lf 125905692598437) (lf 125905692598437)) (node (lf 59928551661581) (lf 1130537662458789992) (lf 59928551661581) (lf 59928551661581)) (lf 7986913395) (lf 94560953065488)) (node (node (lf 11745452171) (lf 963869282746941492) (lf 11745452171) (lf 11745452171)) (node (lf 9076798001593970114710) (lf 108862657576996) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 66528440393817) (lf 1144026463994478627)))) (node (node (node (node (lf 548875) (lf 1080980471888609364) (lf 548875) (lf 548875)) (node (lf 1433647) (lf 116560447045686) (lf 1433647) (lf 1433647)) (node (lf 2056395) (lf 8560226090190170095654) (lf 2056395) (lf 2056395)) (lf 2089211)) (node (node (lf 1006739467) (lf 954875276826345488) (lf 1006739467) (lf 1006739467)) (node (lf 1107989974220161190) (lf 14362083414) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 6912794663) (lf 1153056758496673872) (lf 6912794663) (lf 6912794663)) (lf 3195173)) (node (node (lf 1252047979033059334) (lf 810742497369554988) (lf 1252047979033059334) (lf 1252047979033059334)) (node (lf 14295867589) (lf 1130511269750145062) (lf 14295867589) (lf 14295867589)) (lf 1080994218401956012) (lf 3260771)) (node (node (lf 88859811120685952352403462) (lf 136351119769646) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 16107839692) (lf 140746615881736) (lf 16107839692) (lf 16107839692)) (lf 134706483601589) (lf 963877533915988008))) (node (node (node (lf 1089541) (lf 810740295393411088) (lf 1089541) (lf 1089541)) (node (lf 8781505959233624260750) (lf 13690830912) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 843877) (lf 135253084520516) (lf 843877) (lf 843877)) (lf 141304358887615)) (node (node (lf 5167751181) (lf 136347495694352) (lf 5167751181) (lf 5167751181)) (node (lf 516147) (lf 9372026969911710318676) (lf 516147) (lf 516147)) (lf 13282160193960349040680) (lf 3424567)) (node (node (lf 1237141) (lf 7896125292435443646508) (lf 1237141) (lf 1237141)) (node (lf 15503777927) (lf 16846340214) (lf 15503777927) (lf 15503777927)) (lf 1144046262788374758) (lf 3408241)) (node (node (lf 22542605918217) (lf 7527091336166825705524) (lf 22542605918217) (lf 22542605918217)) (node (lf 64327135043605) (lf 114358739402766) (lf 64327135043605) (lf 64327135043605)) (lf 69826975031351) (lf 1116991674574110772))) (node (node (node (lf 11074183301) (lf 810743593928343568) (lf 11074183301) (lf 11074183301)) (node (lf 64325255864357) (lf 1144030862041055296) (lf 64325255864357) (lf 64325255864357)) (node (lf 1990819) (lf 17181769832) (lf 1990819) (lf 1990819)) (lf 3260675)) (node (node (lf 44531361882121) (lf 8855247895680004816936) (lf 44531361882121) (lf 44531361882121)) (node (lf 12685050028) (lf 1130537656016338952) (lf 12685050028) (lf 12685050028)) (lf 136905372803241) (lf 3260741)) (node (node (lf 417827) (lf 9371909854331165917228) (lf 417827) (lf 417827)) (node (lf 127557309071496) (lf 1130538759554515012) (lf 127557309071496) (lf 127557309071496)) (lf 141303419363561) (lf 3416479)) (node (node (lf 127554691580068) (lf 9150503893848021368884) (lf 127554691580068) (lf 127554691580068)) (node (lf 65426915254295) (lf 10067050518) (lf 65426915254295) (lf 65426915254295)) (lf 140204310323415) (lf 136350381572160))) (node (node (node (lf 11208351879) (lf 1144013269854748688) (lf 11208351879) (lf 11208351879)) (node (lf 1098977826827436180) (lf 954875277631717452) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 16443613413) (lf 17180590136) (lf 16443613413) (lf 16443613413)) (lf 3326217)) (node (node (lf 3556941829) (lf 1116985074618466344) (lf 3556941829) (lf 3556941829)) (node (lf 175926223028280) (lf 1130533258775068692) (lf 175926223028280) (lf 175926223028280)) (lf 7315742797) (lf 3277145)) (node (node (lf 125906229502117) (lf 819750796135940142) (lf 125906229502117) (lf 125906229502117)) (node (lf 114912724033677) (lf 140754334695542) (lf 114912724033677) (lf 114912724033677)) (lf 16577880275) (lf 112155286855696)) (node (node (lf 59926403915789) (lf 1116991671688233012) (lf 59926403915789) (lf 59926403915789)) (node (lf 66526963769429) (lf 1098968476816965668) (lf 66526963769429) (lf 66526963769429)) (lf 66528440164409) (lf 14228676692)))) (node (node (node (node (lf 1204357) (lf 1080981571400237142) (lf 1204357) (lf 1204357)) (node (lf 11142328850567594852390) (lf 136351656640566) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1826911) (lf 1153056755678101542) (lf 1826911) (lf 1826911)) (lf 25502318700)) (node (node (lf 13624254603) (lf 1144026463994478608) (lf 13624254603) (lf 13624254603)) (node (lf 9076653868811560468630) (lf 16107044960) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15638257831) (lf 140753998102616) (lf 15638257831) (lf 15638257831)) (lf 3260711)) (node (node (lf 14429642899) (lf 819749694476828716) (lf 14429642899) (lf 14429642899)) (node (lf 14295801989) (lf 1130534359494672422) (lf 14295801989) (lf 14295801989)) (lf 69826572574767) (lf 3211625)) (node (node (lf 100616656707719) (lf 8855392014166615818286) (lf 100616656707719) (lf 100616656707719)) (node (lf 14430150867) (lf 91268860657676) (lf 14430150867) (lf 14430150867)) (lf 134705544077493) (lf 94568939520044))) (node (node (node (lf 4630585349) (lf 1116985074618007568) (lf 4630585349) (lf 4630585349)) (node (lf 12282405043) (lf 1117004865827602496) (lf 12282405043) (lf 12282405043)) (node (lf 1925349) (lf 13959364688) (lf 1925349) (lf 1925349)) (lf 9445881521099733975230)) (node (node (lf 94567463469188) (lf 6715389554328785485864) (lf 94567463469188) (lf 94567463469188)) (node (lf 1564861) (lf 9372062999808240975958) (lf 1564861) (lf 1564861)) (lf 136905372803303) (lf 3473723)) (node (node (lf 10067542152) (lf 9371864818334892130348) (lf 10067542152) (lf 10067542152)) (node (lf 13356277897) (lf 16845045816) (lf 13356277897) (lf 13356277897)) (lf 1144045712696983726) (lf 3195253)) (node (node (lf 57727112241161) (lf 819754094670823476) (lf 57727112241161) (lf 57727112241161)) (node (lf 121510330671253) (lf 82473304375316) (lf 121510330671253) (lf 121510330671253)) (lf 140204444672243) (lf 963877534855512118))) (node (node (node (lf 2617319431) (lf 954858784151683088) (lf 2617319431) (lf 2617319431)) (node (lf 11363716797751741530148) (lf 131948912312384) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 7852597349) (lf 17181868148) (lf 7852597349) (lf 7852597349)) (lf 3350935)) (node (node (lf 1225023080250851336) (lf 918826689403387944) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 8523358271) (lf 1130494775330652172) (lf 8523358271) (lf 8523358271)) (lf 7449976939) (lf 3211591)) (node (node (lf 1466531) (lf 9372026947921477763116) (lf 1466531) (lf 1466531)) (node (lf 15772246155) (lf 140754334302278) (lf 15772246155) (lf 15772246155)) (lf 141303419347153) (lf 3539325)) (node (node (lf 127554691563656) (lf 12080382004) (lf 127554691563656) (lf 127554691563656)) (node (lf 135804116164807) (lf 82469278122006) (lf 135804116164807) (lf 135804116164807)) (lf 9372063017957968363734) (lf 963882476215304227))) (node (node (node (lf 13356032135) (lf 100062001020944) (lf 13356032135) (lf 13356032135)) (node (lf 31339772698647) (lf 9371909871923351961676) (lf 31339772698647) (lf 31339772698647)) (node (lf 16443547813) (lf 891820484265033796) (lf 16443547813) (lf 16443547813)) (lf 3522833)) (node (node (lf 14295408787) (lf 6715398563727063498796) (lf 14295408787) (lf 14295408787)) (node (lf 565315) (lf 1130494776001740822) (lf 565315) (lf 565315)) (lf 62129722466349) (lf 3490139)) (node (node (lf 8412490009117514285188) (lf 11677466670) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8707854109071898132676) (lf 7305586267904576503816) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 2007157) (lf 1597456)) (node (node (lf 130303739125925) (lf 918834384642506806) (lf 130303739125925) (lf 130303739125925)) (node (lf 778323) (lf 11140530214) (lf 778323) (lf 778323)) (lf 66527500640313) (lf 1335392)))) (node (node (node (node (lf 1204359) (lf 136350381572192) (lf 1204359) (lf 1204359)) (node (lf 96218744414351) (lf 963870382258569270) (lf 96218744414351) (lf 96218744414351)) (node (lf 17114587351) (lf 720952) (lf 17114587351) (lf 17114587351)) (lf 2089087)) (node (node (lf 1155085) (lf 16107044880) (lf 1155085) (lf 1155085)) (node (lf 35737953558569) (lf 139654083887216) (lf 35737953558569) (lf 35737953558569)) (lf 16577781959) (lf 3244331)) (node (node (lf 12282159239) (lf 7896026213243641315372) (lf 12282159239) (lf 12282159239)) (node (lf 1630279) (lf 16845930564) (lf 1630279) (lf 1630279)) (lf 13503521126143666995246) (lf 3342697)) (node (node (lf 127005338427527) (lf 8855401021365870575662) (lf 127005338427527) (lf 127005338427527)) (node (lf 14430134419) (lf 127552744914956) (lf 14430134419) (lf 14430134419)) (lf 1103514964915290292) (lf 95663954616366))) (node (node (node (lf 4630683653) (lf 94562295316496) (lf 4630683653) (lf 4630683653)) (node (lf 16308953267) (lf 786496) (lf 16308953267) (lf 16308953267)) (node (lf 1925351) (lf 134154378182736) (lf 1925351) (lf 1925351)) (lf 141304291852528)) (node (node (lf 1171471) (lf 9371720700947792756776) (lf 1171471) (lf 1171471)) (node (lf 1564851) (lf 9372063014101892137072) (lf 1564851) (lf 1564851)) (lf 136904835915945) (lf 3408193)) (node (node (lf 1237135) (lf 131952938975276) (lf 1237135) (lf 1237135)) (node (lf 15638077637) (lf 138005084799032) (lf 15638077637) (lf 15638077637)) (lf 62129856913489) (lf 3252619)) (node (node (lf 57728185999369) (lf 12080119860) (lf 57728185999369) (lf 57728185999369)) (node (lf 1098995421161226388) (lf 936830092259754004) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 140204444672215) (lf 1116999922186387510))) (node (node (node (lf 4764917767) (lf 819754091852234768) (lf 4764917767) (lf 4764917767)) (node (lf 134702322573461) (lf 1144046255204073536) (lf 134702322573461) (lf 134702322573461)) (node (lf 7315693637) (lf 1107994367903711288) (lf 7315693637) (lf 7315693637)) (lf 3514795)) (node (node (lf 12013707411) (lf 131952670539816) (lf 12013707411) (lf 12013707411)) (node (lf 12819292335) (lf 140754333827084) (lf 12819292335) (lf 12819292335)) (lf 16040960235) (lf 3293515)) (node (node (lf 88255274378863047984037892) (lf 7896017207143898185774) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 59928551710733) (lf 138005084799064) (lf 59928551710733) (lf 59928551710733)) (lf 1085498367919587536) (lf 3441023)) (node (node (lf 90068884478223274941366282) (lf 7896161325630509187124) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 999917328870719638) (lf 140747555405846) (lf 999917328870719638) (lf 999917328870719638)) (lf 9372063017957162926262) (lf 112163273048140))) (node (node (node (lf 1188959098322862084) (lf 112155286831120) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 93694038668630720082395158) (lf 9150666036628746534988) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 7449944167) (lf 140750776631366) (lf 7449944167) (lf 7449944167)) (lf 3293463)) (node (node (lf 14295670933) (lf 8855220876281263800364) (lf 14295670933) (lf 14295670933)) (node (lf 1614019) (lf 1130512368188047382) (lf 1614019) (lf 1614019)) (lf 132507057873069) (lf 3408225)) (node (node (lf 30239724216359) (lf 7896125293534955274286) (lf 30239724216359) (lf 30239724216359)) (node (lf 8707854107422429315212) (lf 9127264264) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 8121131061) (lf 117660831105040)) (node (node (lf 130303739076749) (lf 1080963973643763766) (lf 130303739076749) (lf 130303739076749)) (node (lf 1810643) (lf 127554489745446) (lf 1810643) (lf 1810643)) (lf 136905775554793) (lf 16107724912))))) (node (node (node (node (node (lf 155653) (lf 963886874261880867) (lf 155653) (lf 155653)) (node (lf 1062952877763674252) (lf 918834385984782390) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 2056415) (lf 91265371144230) (lf 2056415) (lf 2056415)) (lf 136905708437736)) (node (node (lf 11342520453) (lf 136347495432208) (lf 11342520453) (lf 11342520453)) (node (lf 135802505322663) (lf 131955623329876) (lf 135802505322663) (lf 135802505322663)) (node (lf 7449927751) (lf 9076843033735778336848) (lf 7449927751) (lf 7449927751)) (lf 3473693)) (node (node (lf 1252047976952643590) (lf 7527082324569524437036) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 11953940565911115702338) (lf 140754333909014) (lf 11953940565911115702338) (lf 11953940565911115702338)) (lf 130307497500845) (lf 3162467)) (node (node (lf 56628003266567) (lf 116559910174766) (lf 56628003266567) (lf 56628003266567)) (node (lf 62127843418129) (lf 135249057988616) (lf 62127843418129) (lf 62127843418129)) (lf 112434528969722038816768052) (lf 11275624488))) (node (node (node (lf 1597579) (lf 139651063988320) (lf 1597579) (lf 1597579)) (node (lf 1071952929991475342) (lf 1116992771199860790) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 193520556818520) (lf 16509747256) (lf 193520556818520) (lf 193520556818520)) (lf 141304358953199)) (node (node (lf 5167521805) (lf 1117009263874179088) (lf 5167521805) (lf 5167521805)) (node (lf 66524279119913) (lf 1117009263874277460) (lf 66524279119913) (lf 66524279119913)) (lf 62129454243881) (lf 3408175)) (node (node (lf 12282159239) (lf 94564442964012) (lf 12282159239) (lf 12282159239)) (node (lf 12027736550504384708614) (lf 16846258284) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 140203907735727) (lf 3162479)) (node (node (lf 8486322024707295297670) (lf 1144009971320225838) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 64327403610181) (lf 9002893890470824935436) (lf 64327403610181) (lf 64327403610181)) (lf 66528440148023) (lf 13087703092))) (node (node (node (lf 10000375941) (lf 1080958476085461008) (lf 10000375941) (lf 10000375941)) (node (lf 31339638579221) (lf 116554675683392) (lf 31339638579221) (lf 31339638579221)) (node (lf 1925315) (lf 2097240) (lf 1925315) (lf 1925315)) (lf 3162371)) (node (node (lf 9346855575561) (lf 7822230227550390878248) (lf 9346855575561) (lf 9346855575561)) (node (lf 2056363) (lf 1130512367248523272) (lf 2056363) (lf 2056363)) (lf 16712016101) (lf 3547567)) (node (node (lf 303139) (lf 9150539918246993887276) (lf 303139) (lf 303139)) (node (lf 114362498449544) (lf 1130531062973005892) (lf 114362498449544) (lf 114362498449544)) (lf 132507192107241) (lf 3219847)) (node (node (lf 128104447402121) (lf 7896125296833490157620) (lf 128104447402121) (lf 128104447402121)) (node (lf 48934106587159) (lf 10066788374) (lf 48934106587159) (lf 48934106587159)) (lf 140204310421719) (lf 117653516083264))) (node (node (node (lf 11208302727) (lf 98962489376784) (lf 11208302727) (lf 11208302727)) (node (lf 846776247694688404) (lf 131955086458956) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 16443580645) (lf 127550328864824) (lf 16443580645) (lf 16443580645)) (lf 3211529)) (node (node (lf 1220629) (lf 9371900844932887904296) (lf 1220629) (lf 1220629)) (node (lf 2089151) (lf 1130511268542185492) (lf 2089151) (lf 2089151)) (lf 9224444023324234301610) (lf 3539285)) (node (node (lf 99517145063557) (lf 100067235512366) (lf 99517145063557) (lf 99517145063557)) (node (lf 12248998395249496195084) (lf 1130537662727225452) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 16577896691) (lf 98966985670672)) (node (node (lf 15772016811) (lf 9150548929844295155764) (lf 15772016811) (lf 15772016811)) (node (lf 53332287348821) (lf 114360215797796) (lf 53332287348821) (lf 53332287348821)) (lf 66528440393785) (lf 1144026468625399884)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1117009266760155220) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 61026049810471) (lf 117659958689846) (lf 61026049810471) (lf 61026049810471)) (node (lf 1126021967398977738) (lf 1153035864956862502) (lf 1126021967398977738) (lf 1126021967398977738)) (lf 2056435)) (node (node (lf 5033271307) (lf 112156629106704) (lf 5033271307) (lf 5033271307)) (node (lf 1107989974220161174) (lf 131955757547606) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 16040927463) (lf 140753058463832) (lf 16040927463) (lf 16040927463)) (lf 3309861)) (node (node (lf 10256777044238822162438) (lf 8855247897879028072492) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 15369609413) (lf 1130512369261789222) (lf 15369609413) (lf 15369609413)) (lf 1067481769849749676) (lf 3309923)) (node (node (lf 100617059377319) (lf 139649654702126) (lf 100617059377319) (lf 100617059377319)) (node (lf 1728595) (lf 1153056753664835592) (lf 1728595) (lf 1728595)) (lf 136905641205973) (lf 819749701120606252))) (node (node (node (lf 872488965) (lf 819747494782369808) (lf 872488965) (lf 872488965)) (node (lf 1466419) (lf 954875276826345536) (lf 1466419) (lf 1466419)) (node (lf 942183) (lf 17181474884) (lf 942183) (lf 942183)) (lf 140204310388959)) (node (node (lf 81000834017446539126980612) (lf 1117024657037197328) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 516139) (lf 9372062998708729348180) (lf 516139) (lf 516139)) (lf 13282196222757368004648) (lf 3309881)) (node (node (lf 10134659209) (lf 918828888426643500) (lf 10134659209) (lf 10134659209)) (node (lf 1035945575395639430) (lf 2097403) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 1080995317913796782) (lf 3457393)) (node (node (lf 57727112241189) (lf 100067638165556) (lf 57727112241189) (lf 57727112241189)) (node (lf 12544308436063486623812) (lf 9530179598) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 65427854778423) (lf 100066497396790))) (node (node (node (lf 13221798021) (lf 819750793317302288) (lf 13221798021) (lf 13221798021)) (node (lf 64325255864341) (lf 117654187327552) (lf 64325255864341) (lf 64325255864341)) (node (lf 8929278100447367282850) (lf 135255768875116) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3285391)) (node (node (lf 1224988445433233416) (lf 819747497601056808) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1564735) (lf 1130538755527983112) (lf 1564735) (lf 1564735)) (lf 16175145129) (lf 3293509)) (node (node (lf 1351843) (lf 1080958476085887020) (lf 1351843) (lf 1351843)) (node (lf 12175328511995280900106) (lf 140754334285892) (lf 12175328511995280900106) (lf 12175328511995280900106)) (lf 141303419363537) (lf 3441021)) (node (node (lf 1044928033423917192) (lf 9371864822732938641460) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 65426780905495) (lf 135249997512726) (lf 65426780905495) (lf 65426780905495)) (lf 140204310323383) (lf 13690830915))) (node (node (node (lf 13355835527) (lf 100059853537296) (lf 13355835527) (lf 13355835527)) (node (lf 9002857884217955877012) (lf 9150539935839179931724) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15906676933) (lf 140753058463800) (lf 15906676933) (lf 15906676933)) (lf 3244301)) (node (node (lf 5704687637) (lf 1144006672785342504) (lf 5704687637) (lf 5704687637)) (node (lf 21475369022) (lf 1130537656821645332) (lf 21475369022) (lf 21475369022)) (lf 7315742765) (lf 3293529)) (node (node (lf 125906229436549) (lf 8855256906177794457646) (lf 125906229436549) (lf 125906229436549)) (node (lf 130306960662733) (lf 76974940848136) (lf 130306960662733) (lf 130306960662733)) (lf 16577880243) (lf 112163272884240)) (node (node (lf 1351104630041640972) (lf 1144013269855109172) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 12691900407449987498068) (lf 140748494667812) (lf 12691900407449987498068) (lf 12691900407449987498068)) (lf 66528306077785) (lf 14362001475)))) (node (node (node (node (lf 1335429) (lf 1117010368419266646) (lf 1335429) (lf 1335429)) (node (lf 11142328842320922066958) (lf 139650191573046) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 6510338135) (lf 13153894456) (lf 6510338135) (lf 6510338135)) (lf 3113076)) (node (node (lf 11476787339) (lf 14227767312) (lf 11476787339) (lf 11476787339)) (node (lf 35737953558581) (lf 16643981408) (lf 35737953558581) (lf 35737953558581)) (node (lf 16577847527) (lf 1153056760107286632) (lf 16577847527) (lf 16577847527)) (lf 3309863)) (node (node (lf 1237127) (lf 7527091331768779194412) (lf 1237127) (lf 1237127)) (node (lf 125908377247941) (lf 1130538757541249062) (lf 125908377247941) (lf 125908377247941)) (lf 69826438324271) (lf 3228009)) (node (node (lf 127005875314855) (lf 9150539919346505515054) (lf 127005875314855) (lf 127005875314855)) (node (lf 16309199059) (lf 9395699724) (lf 16309199059) (lf 16309199059)) (lf 1117027414004498644) (lf 107213927219244))) (node (node (node (lf 1409392645) (lf 1144006672784883728) (lf 1409392645) (lf 1409392645)) (node (lf 12148170899) (lf 1144026463994478656) (lf 12148170899) (lf 12148170899)) (node (lf 1990885) (lf 127557308317776) (lf 1990885) (lf 1990885)) (lf 9445881521099197104318)) (node (node (lf 112159649513604) (lf 774711499179786280) (lf 112159649513604) (lf 112159649513604)) (node (lf 1548467) (lf 1117024657037197408) (lf 1548467) (lf 1548467)) (lf 16175145191) (lf 3506491)) (node (node (lf 2326548) (lf 116559775957036) (lf 2326548) (lf 2326548)) (node (lf 15638077639) (lf 138004279394360) (lf 15638077639) (lf 15638077639)) (lf 1974385) (lf 3228021)) (node (node (lf 31338833158153) (lf 8855256909476329340980) (lf 31338833158153) (lf 31338833158153)) (node (lf 1098999269653364932) (lf 9932570644) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 136905775538391) (lf 100062001020963))) (node (node (node (lf 4764803079) (lf 1080959575597105168) (lf 4764803079) (lf 4764803079)) (node (lf 11363716797751741530132) (lf 136347495694400) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 7047258181) (lf 17181884534) (lf 7047258181) (lf 7047258181)) (lf 3416479)) (node (node (lf 1204243) (lf 116559507521576) (lf 1204243) (lf 1204243)) (node (lf 4228309039) (lf 16845471756) (lf 4228309039) (lf 4228309039)) (lf 7315742795) (lf 3260743)) (node (node (lf 1351717) (lf 9372062976718496792620) (lf 1351717) (lf 1351717)) (node (lf 1053954476615417994) (lf 140754334384208) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 141303419314385) (lf 3359103)) (node (node (lf 1400875) (lf 131953475846196) (lf 1400875) (lf 1400875)) (node (lf 135804653068487) (lf 1098960780235571222) (lf 135804653068487) (lf 135804653068487)) (lf 9372063017957968363702) (lf 963882476215304259))) (node (node (node (lf 7305658333200028598407) (lf 1080963973643681808) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 65424767508519) (lf 1080976068271931468) (lf 65424767508519) (lf 65424767508519)) (node (lf 15369543845) (lf 1153035866970128452) (lf 15369543845) (lf 15369543845)) (lf 3195157)) (node (node (lf 117110136283283) (lf 783720897457799212) (lf 117110136283283) (lf 117110136283283)) (node (lf 581699) (lf 16845553686) (lf 581699) (lf 581699)) (lf 7315497005) (lf 3539291)) (node (node (lf 8412526037914533249156) (lf 95663954591790) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8117504253868195217548) (lf 90169080578056) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 8121131123) (lf 116553869975568)) (node (node (lf 130303739125901) (lf 12214337590) (lf 130303739125901) (lf 130303739125901)) (node (lf 778315) (lf 108862791794726) (lf 778315) (lf 778315)) (lf 13872496543863466164280) (lf 786499)))) (node (node (node (node (lf 1335431) (lf 136352529055840) (lf 1335431) (lf 1335431)) (node (lf 131403384971407) (lf 8855401025763917086774) (lf 131403384971407) (lf 131403384971407)) (node (lf 1827031) (lf 15570108472) (lf 1827031) (lf 1827031)) (lf 1720444884563640414)) (node (node (lf 1140957195) (lf 16643981328) (lf 1140957195) (lf 1140957195)) (node (lf 66524816023607) (lf 139654620758136) (lf 66524816023607) (lf 66524816023607)) (lf 16577781927) (lf 3309867)) (node (node (lf 14429642887) (lf 819749696624312364) (lf 14429642887) (lf 14429642887)) (node (lf 56630687883271) (lf 16845946950) (lf 56630687883271) (lf 56630687883271)) (lf 140203907735787) (lf 3178861)) (node (node (lf 6715398561535624495238) (lf 9150548926545760272430) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 16309182611) (lf 129751768203276) (lf 16309182611) (lf 16309182611)) (lf 1117027413064843444) (lf 107214061436974))) (node (node (node (lf 4630814725) (lf 918828887084204048) (lf 4630814725) (lf 4630814725)) (node (lf 16308920467) (lf 16107044928) (lf 16308920467) (lf 16308920467)) (node (lf 1990887) (lf 135253889826896) (lf 1990887) (lf 1990887)) (lf 17249059064)) (node (node (lf 25839664226311) (lf 6715398561528040243240) (lf 25839664226311) (lf 25839664226311)) (node (lf 1564843) (lf 1130484879457419272) (lf 1564843) (lf 1564843)) (lf 15638257833) (lf 3440961)) (node (node (lf 1826967) (lf 136350985551916) (lf 1826967) (lf 1826967)) (node (lf 14027366537) (lf 138005219033144) (lf 14027366537) (lf 14027366537)) (lf 62129722695761) (lf 3342711)) (node (node (lf 10920724715757726105608) (lf 98962489475124) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 9003002017000365523092) (lf 1153035863748902932) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 140204444672183) (lf 1144021519950659638))) (node (node (node (lf 4765048839) (lf 98960341893136) (lf 4765048839) (lf 4765048839)) (node (lf 103915996881045) (lf 1144050653250650176) (lf 103915996881045) (lf 103915996881045)) (node (lf 7852564549) (lf 114355115524152) (lf 7852564549) (lf 7852564549)) (lf 3547567)) (node (node (lf 14161191059) (lf 136350717116456) (lf 14161191059) (lf 14161191059)) (node (lf 1564855) (lf 16845488142) (lf 1564855) (lf 1564855)) (lf 15906726091) (lf 3342667)) (node (node (lf 88255274414891845003001860) (lf 810743596881182766) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 59928820162629) (lf 138005219033176) (lf 59928820162629) (lf 59928820162629)) (lf 1153054011731837136) (lf 3506559)) (node (node (lf 11745468587) (lf 954862083492184116) (lf 11745468587) (lf 11745468587)) (node (lf 1108007568553951382) (lf 91270471270436) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 9372058511608756486326) (lf 1080976068271767619))) (node (node (node (lf 9740061023700435124228) (lf 524304) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 93696104730989123407855654) (lf 9372026965513663807564) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 7986815079) (lf 1044949469739286608) (lf 7986815079) (lf 7986815079)) (lf 3326231)) (node (node (lf 117110136283269) (lf 9150368781461153497132) (lf 117110136283269) (lf 117110136283269)) (node (lf 1630403) (lf 137998776336406) (lf 1630403) (lf 1630403)) (lf 130307900154029) (lf 3473761)) (node (node (lf 30239321546759) (lf 918829987938271278) (lf 30239321546759) (lf 30239321546759)) (node (lf 8707854109071898083468) (lf 114358336749576) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 66528305913909) (lf 13087014928)) (node (node (lf 130304812884109) (lf 1116992771199598646) (lf 130304812884109) (lf 130304812884109)) (node (lf 1810635) (lf 134151559610406) (lf 1810635) (lf 1810635)) (lf 141303956300009) (lf 16643981379))))) (node (node (node (node (node (lf 155655) (lf 963886881576763476) (lf 155655) (lf 155655)) (node (lf 8707709974640019669132) (lf 8855355989767643299894) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1728715) (lf 140748628885542) (lf 1728715) (lf 1728715)) (lf 140754200477928)) (node (node (lf 1122437) (lf 139646432968720) (lf 1122437) (lf 1122437)) (node (lf 135801968320663) (lf 136353669906516) (lf 135801968320663) (lf 135801968320663)) (node (lf 7986798663) (lf 1153051260938453072) (lf 7986798663) (lf 7986798663)) (lf 3490077)) (node (node (lf 1252047979033059346) (lf 98967589650476) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 11953940561512599404548) (lf 16845684774) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 1080994218402152652) (lf 3195235)) (node (node (lf 88859811084653856798556166) (lf 117659421818926) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 62128917192721) (lf 17180983304) (lf 62128917192721) (lf 62128917192721)) (lf 136905641320661) (lf 954855485616750627))) (node (node (node (lf 1597587) (lf 1144050657881211000) (lf 1597587) (lf 1597587)) (node (lf 1071961176664260750) (lf 1144014369366736950) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 193520556818512) (lf 2097208) (lf 193520556818512) (lf 193520556818512)) (lf 141304358953183)) (node (node (lf 42334217707533) (lf 1144030862041055248) (lf 42334217707533) (lf 42334217707533)) (node (lf 66524816023593) (lf 1144030862041153620) (lf 66524816023593) (lf 66524816023593)) (lf 13282196226605860044900) (lf 3424565)) (node (node (lf 14429642887) (lf 1144008871808335916) (lf 14429642887) (lf 14429642887)) (node (lf 15503909063) (lf 16846274670) (lf 15503909063) (lf 15503909063)) (lf 140203773485231) (lf 3285391)) (node (node (lf 1384489) (lf 9372026949020989390894) (lf 1384489) (lf 1384489)) (node (lf 48933972254741) (lf 91268994875406) (lf 48933972254741) (lf 48933972254741)) (lf 69826975260759) (lf 954862087988478004))) (node (node (node (lf 11074117765) (lf 1116987273641295888) (lf 11074117765) (lf 11074117765)) (node (lf 64324987412501) (lf 1080980466318344256) (lf 64324987412501) (lf 64324987412501)) (node (lf 1925283) (lf 130857453863016) (lf 1925283) (lf 1925283)) (lf 3187075)) (node (node (lf 44531361898509) (lf 7896017203845363302440) (lf 44531361898509) (lf 44531361898509)) (node (lf 1126004373065187498) (lf 137997836812296) (lf 1126004373065187498) (lf 1126004373065187498)) (lf 136904835899561) (lf 3178821)) (node (node (lf 319523) (lf 9371900847131911159852) (lf 319523) (lf 319523)) (node (lf 127556637982856) (lf 1130534361507938372) (lf 127556637982856) (lf 127556637982856)) (lf 141303419363565) (lf 3375485)) (node (node (lf 128104447385737) (lf 918833286473154612) (lf 128104447385737) (lf 128104447385737)) (node (lf 65426915254343) (lf 107762206408726) (lf 65426915254343) (lf 65426915254343)) (lf 140204310421687) (lf 10939531328))) (node (node (node (lf 13355786375) (lf 1080962874132037648) (lf 13355786375) (lf 13355786375)) (node (lf 1098981675319574692) (lf 136353133035596) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 15638241477) (lf 134148203937848) (lf 15638241477) (lf 15638241477)) (lf 3260681)) (node (node (lf 3556941843) (lf 9150548923247225389096) (lf 3556941843) (lf 3556941843)) (node (lf 175926223028280) (lf 137998642118676) (lf 175926223028280) (lf 175926223028280)) (lf 1941613) (lf 3359063)) (node (node (lf 125906229469349) (lf 7822239238048180518958) (lf 125906229469349) (lf 125906229469349)) (node (lf 12249124497688531386380) (lf 140754334613612) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 16443662547) (lf 100066497314832)) (node (node (lf 8633859947400709554314) (lf 9371909858729212428340) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 66526426882133) (lf 127554355527716) (lf 66526426882133) (lf 66526426882133)) (lf 66528440295513) (lf 14227767331)))) (node (node (node (node (lf 1106053) (lf 1117009268907638868) (lf 1106053) (lf 1106053)) (node (lf 61026049810447) (lf 12214599734) (lf 61026049810447) (lf 61026049810447)) (node (lf 14832804045) (lf 140748629147686) (lf 14832804045) (lf 14832804045)) (lf 2056427)) (node (node (lf 9597722763) (lf 1080976068271767568) (lf 9597722763) (lf 9597722763)) (node (lf 1107986125593821334) (lf 136353804124246) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 16577798375) (lf 140753326932056) (lf 16577798375) (lf 16577798375)) (lf 3326245)) (node (node (lf 1237139) (lf 9150395803058917769260) (lf 1237139) (lf 1237139)) (node (lf 13758931077) (lf 137999850078246) (lf 13758931077) (lf 13758931077)) (lf 1080994217999302828) (lf 3342691)) (node (node (lf 96218610196615) (lf 7896161322331974303790) (lf 96218610196615) (lf 96218610196615)) (node (lf 5839167571) (lf 78074720927756) (lf 5839167571) (lf 5839167571)) (lf 136905641205941) (lf 94568939257900))) (node (node (node (lf 1409359877) (lf 92363272028176) (lf 1409359877) (lf 1409359877)) (node (lf 3691421747) (lf 112156629106752) (lf 3691421747) (lf 3691421747)) (node (lf 106994141370981130044981282) (lf 13288276038) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 140204310388927)) (node (node (lf 112711552835723) (lf 1144046255204073488) (lf 112711552835723) (lf 112711552835723)) (node (lf 417835) (lf 1117010363385905238) (lf 417835) (lf 417835)) (lf 13282196226605860044840) (lf 3359035)) (node (node (lf 1237129) (lf 8855355984270085161004) (lf 1237129) (lf 1237129)) (node (lf 14027382981) (lf 138001863180344) (lf 14027382981) (lf 14027382981)) (lf 1144046262788374702) (lf 3482023)) (node (node (lf 31338833174537) (lf 7822239241346715402292) (lf 31338833174537) (lf 31338833174537)) (node (lf 12544308436063486623764) (lf 135249460641806) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 113039213253971786519593014) (lf 12214362166))) (node (node (node (lf 7231862348606289805445) (lf 95661806960656) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 64324987297813) (lf 1080981565829988416) (lf 64324987297813) (lf 64324987297813)) (node (lf 1876069) (lf 17181802604) (lf 1876069) (lf 1876069)) (lf 3293443)) (node (node (lf 10035389073414974177288) (lf 11274813480) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 4362592311) (lf 140754333794312) (lf 4362592311) (lf 4362592311)) (lf 16712016041) (lf 3342661)) (node (node (lf 1368227) (lf 1116987273641721900) (lf 1368227) (lf 1368227)) (node (lf 15772262603) (lf 138001997561926) (lf 15772262603) (lf 15772262603)) (lf 141303419347177) (lf 3473789)) (node (node (lf 1044928033423917192) (lf 116560312827956) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 103367511432038939215151174) (lf 17181098006) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 140204310192311) (lf 13691805772))) (node (node (node (lf 11208417415) (lf 12214255632) (lf 11208417415) (lf 11208417415)) (node (lf 1098981675319459988) (lf 9371900864724097204300) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 15906676901) (lf 140753863868472) (lf 15906676901) (lf 15906676901)) (lf 3408145)) (node (node (lf 10182981059645083369476) (lf 9372062974519473537064) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 21475369016) (lf 1130538756333289492) (lf 21475369016) (lf 21475369016)) (lf 7584194637) (lf 3359067)) (node (node (lf 6641602578041397330052) (lf 9150404811357684154414) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 121510062301325) (lf 78074452492296) (lf 121510062301325) (lf 121510062301325)) (lf 16309182643) (lf 286736)) (node (node (lf 1351139264859291660) (lf 9150666023434607001652) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 1549304248486510676) (lf 140748494929956) (lf 1549304248486510676) (lf 1549304248486510676)) (lf 66528306077753) (lf 14362894422)))) (node (node (node (node (lf 1597573) (lf 131952334995552) (lf 1597573) (lf 1597573)) (node (lf 11142328850567594852366) (lf 954863183003811894) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8523620447) (lf 13288128568) (lf 8523620447) (lf 8523620447)) (lf 3113068)) (node (node (lf 13624270987) (lf 14362001424) (lf 13624270987) (lf 13624270987)) (node (lf 31339772813353) (lf 17046683744) (lf 31339772813353) (lf 31339772813353)) (lf 16040911047) (lf 3457321)) (node (node (lf 1499287) (lf 100067101294636) (lf 1499287) (lf 1499287)) (node (lf 117111747289221) (lf 140754334040102) (lf 117111747289221) (lf 117111747289221)) (lf 69826438291503) (lf 3260777)) (node (node (lf 100617059360903) (lf 9371900848231422787630) (lf 100617059360903) (lf 100617059360903)) (node (lf 14295916691) (lf 114358605185036) (lf 14295916691) (lf 14295916691)) (lf 1117027414004498612) (lf 11677491246))) (node (node (node (lf 4630618117) (lf 783720896249823248) (lf 4630618117) (lf 4630618117)) (node (lf 16308936883) (lf 14227767360) (lf 16308936883) (lf 16308936883)) (node (lf 1876163) (lf 129756331606096) (lf 1876163) (lf 1876163)) (lf 9408965512754617893054)) (node (node (lf 112161729912970) (lf 774711501327269928) (lf 112161729912970) (lf 112161729912970)) (node (lf 1548459) (lf 1144046255204073568) (lf 1548459) (lf 1548459)) (lf 132506789404841) (lf 3350935)) (node (node (lf 2326540) (lf 117659287601196) (lf 2326540) (lf 2326540)) (node (lf 14027382921) (lf 138004547862584) (lf 14027382921) (lf 14027382921)) (lf 62129856946281) (lf 3277173)) (node (node (lf 57728185999397) (lf 9371765743541136310324) (lf 57728185999397) (lf 57728185999397)) (node (lf 990909030104334484) (lf 108861583835156) (lf 990909030104334484) (lf 990909030104334484)) (lf 136905775538359) (lf 100066497658934))) (node (node (node (lf 4764852231) (lf 1116988373152940048) (lf 4764852231) (lf 4764852231)) (node (lf 99517816152213) (lf 139646433230912) (lf 99517816152213) (lf 99517816152213)) (node (lf 7047258149) (lf 108857557303352) (lf 7047258149) (lf 7047258149)) (lf 3449251)) (node (node (lf 1543675923) (lf 117659019165736) (lf 1543675923) (lf 1543675923)) (node (lf 8523341879) (lf 137998105247756) (lf 8523341879) (lf 8523341879)) (lf 7315742763) (lf 3293511)) (node (node (lf 29140078370853) (lf 6715425586424339398702) (lf 29140078370853) (lf 29140078370853)) (node (lf 1679437) (lf 138004279394392) (lf 1679437) (lf 1679437)) (lf 9445818464107210014928) (lf 3383707)) (node (node (lf 3154485291) (lf 136351522422836) (lf 3154485291) (lf 3154485291)) (node (lf 135804116066455) (lf 1107967979624529942) (lf 135804116066455) (lf 135804116066455)) (lf 9372063017957968232630) (lf 963882483530252364))) (node (node (node (lf 1122313) (lf 1116992771199516688) (lf 1122313) (lf 1122313)) (node (lf 65424767508503) (lf 1117004865827766348) (lf 65424767508503) (lf 65424767508503)) (node (lf 9003074085041038983332) (lf 140750642413636) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3277077)) (node (node (lf 12147925125) (lf 95669054717996) (lf 12147925125) (lf 12147925125)) (node (lf 614467) (lf 137998776074262) (lf 614467) (lf 614467)) (lf 110016382146554406048989228) (lf 3318163)) (node (node (lf 8412526040113556504708) (lf 1144009971319963694) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8707800064226900869260) (lf 91268592222216) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 7852679221) (lf 116561319460880)) (node (node (lf 103915460010125) (lf 954863182198341686) (lf 103915460010125) (lf 103915460010125)) (node (lf 190221820510282) (lf 114360350015526) (lf 190221820510282) (lf 190221820510282)) (lf 13872496543863466033208) (lf 1597536)))) (node (node (node (node (lf 1597575) (lf 139646433230883) (lf 1597575) (lf 1597575)) (node (lf 131403384938639) (lf 9150548930943806783542) (lf 131403384938639) (lf 131403384938639)) (node (lf 2089183) (lf 15838576696) (lf 2089183) (lf 2089183)) (lf 1720444884563640382)) (node (node (lf 3020005387) (lf 17046683664) (lf 3020005387) (lf 3020005387)) (node (lf 66524279136297) (lf 9150548947436481200212) (lf 66524279136297) (lf 66524279136297)) (lf 15503777959) (lf 3326251)) (node (node (lf 14429905047) (lf 9371765739143089799212) (lf 14429905047) (lf 14429905047)) (node (lf 1468229559387742274) (lf 16846028880) (lf 1468229559387742274) (lf 1468229559387742274)) (lf 132507192090799) (lf 3244397)) (node (node (lf 8486322024707362447522) (lf 9371909855430677545006) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 8929188018558074372242) (lf 130851279847436) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 2023543) (lf 819754099167117364))) (node (node (node (lf 9463472261) (lf 11543085072) (lf 9463472261) (lf 9463472261)) (node (lf 8929043885775664726162) (lf 16643981376) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1892547) (lf 17181573200) (lf 1892547) (lf 1892547)) (lf 17249059056)) (node (node (lf 11745222795) (lf 783718700582027304) (lf 11745222795) (lf 11745222795)) (node (lf 2056383) (lf 1130494775062216712) (lf 2056383) (lf 2056383)) (lf 136905372803301) (lf 3473729)) (node (node (lf 1564815) (lf 139649520484396) (lf 1564815) (lf 1564815)) (node (lf 15637979273) (lf 17181925432) (lf 15637979273) (lf 15637979273)) (lf 1657386792662171752) (lf 3424633)) (node (node (lf 10920940896786378440712) (lf 1080962874132135988) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1098999269653250196) (lf 140747421188116) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 136905775440087) (lf 524323))) (node (node (node (lf 79187223900077411688054791) (lf 918833285130780688) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 134702859460773) (lf 116561923440716) (lf 134702859460773) (lf 134702859460773)) (node (lf 7852564517) (lf 1044949469739221048) (lf 7852564517) (lf 7852564517)) (lf 3358983)) (node (node (lf 12013723795) (lf 139649252048936) (lf 12013723795) (lf 12013723795)) (node (lf 17114325175) (lf 1130494775867523092) (lf 17114325175) (lf 17114325175)) (lf 15906726059) (lf 3457357)) (node (node (lf 99517413531813) (lf 9371756733043346669614) (lf 99517413531813) (lf 99517413531813)) (node (lf 44535388872717) (lf 17181925464) (lf 44535388872717) (lf 44535388872717)) (lf 1153054011731804368) (lf 3539327)) (node (node (lf 11611234443) (lf 8855392017465150701620) (lf 11611234443) (lf 11611234443)) (node (lf 1108003719927611542) (lf 1153012775078117412) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 2039929) (lf 1080976073842098252))) (node (node (node (lf 1188972292462395396) (lf 116553870213136) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 93696104730989123407855638) (lf 9372062994310682837068) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 7047274567) (lf 1071971067906162768) (lf 7047274567) (lf 7047274567)) (lf 3375389)) (node (node (lf 954862087049461892) (lf 9371729710346070769708) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1663171) (lf 1130531059885998102) (lf 1663171) (lf 1663171)) (lf 132507057823949) (lf 3490145)) (node (node (lf 56628540153895) (lf 8855355985369596788782) (lf 56628540153895) (lf 56628540153895)) (node (lf 1712209) (lf 9127526408) (lf 1712209) (lf 1712209)) (lf 7852564565) (lf 131954482479120)) (node (node (lf 846771849111306380) (lf 1144014369366474806) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 2056413) (lf 135251071254566) (lf 2056413) (lf 2056413)) (lf 141303956283625) (lf 16644595832))))) (node (node (node (node (node (lf 548871) (lf 116561319559252) (lf 548871) (lf 548871)) (node (lf 1062952877763625100) (lf 9371864823832450269238) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 2056403) (lf 882796792335859750) (lf 2056403) (lf 2056403)) (lf 140754200461544)) (node (node (lf 1384585) (lf 13690830864) (lf 1384585) (lf 1384585)) (node (lf 855784546461073558) (lf 139652204838996) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 7986798631) (lf 1153052360450097232) (lf 7986798631) (lf 7986798631)) (lf 3522845)) (node (node (lf 10256777044238822162438) (lf 7822230229749414133804) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 11953940565910645915652) (lf 137999849816102) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 1080994218402152620) (lf 3228003)) (node (node (lf 88859811120682653817520134) (lf 11677728814) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 16174948557) (lf 1153035862943596552) (lf 16174948557) (lf 16174948557)) (lf 136905641320629) (lf 954870334661230632))) (node (node (node (lf 7158066364012550996100) (lf 774711497837576208) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1071961176664227982) (lf 9372026953419035902006) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 193520556769360) (lf 114362363281476) (lf 193520556769360) (lf 193520556769360)) (lf 141304358953151)) (node (node (lf 3020005381) (lf 1117010363385823248) (lf 3020005381) (lf 3020005381)) (node (lf 11511308769138242404404) (lf 9150666041026793046100) (lf 11511308769138242404404) (lf 11511308769138242404404)) (lf 108807751488355205487820840) (lf 3359031)) (node (node (lf 14429905047) (lf 112161729380396) (lf 14429905047) (lf 14429905047)) (node (lf 14430036103) (lf 16846323828) (lf 14430036103) (lf 14430036103)) (lf 140203773452463) (lf 3309935)) (node (node (lf 31338833174565) (lf 9372062977818008420398) (lf 31338833174565) (lf 31338833174565)) (node (lf 64327403610133) (lf 9529917454) (lf 64327403610133) (lf 64327403610133)) (lf 69826975162455) (lf 107214464090164))) (node (node (node (lf 13221601413) (lf 1144008871808172048) (lf 13221601413) (lf 13221601413)) (node (lf 31339638464533) (lf 1117009263874179136) (lf 31339638464533) (lf 31339638464533)) (node (lf 1990851) (lf 135255500439656) (lf 1990851) (lf 1990851)) (lf 3227907)) (node (node (lf 44531361898505) (lf 810740298346299432) (lf 44531361898505) (lf 44531361898505)) (node (lf 12685058221) (lf 1130534357481406472) (lf 12685058221) (lf 12685058221)) (lf 16712081641) (lf 3195205)) (node (node (lf 352291) (lf 9150548925446248644652) (lf 352291) (lf 352291)) (node (lf 127557309087880) (lf 1130537660042870852) (lf 127557309087880) (lf 127557309087880)) (lf 132507192107217) (lf 3391869)) (node (node (lf 92919873962120) (lf 8855355988668131672116) (lf 92919873962120) (lf 92919873962120)) (node (lf 48934106488855) (lf 114359276273686) (lf 48934106488855) (lf 48934106488855)) (lf 135805995245751) (lf 13087014976))) (node (node (node (lf 10134610055) (lf 1116991671687872528) (lf 10134610055) (lf 10134610055)) (node (lf 1098981675319574676) (lf 139651667968076) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 15638241445) (lf 135247849783352) (lf 15638241445) (lf 15638241445)) (lf 3293449)) (node (node (lf 5704425491) (lf 1080956277062631464) (lf 5704425491) (lf 5704425491)) (node (lf 175926223028280) (lf 1130531059751780372) (lf 175926223028280) (lf 175926223028280)) (lf 7584194667) (lf 3211609)) (node (node (lf 99517413499013) (lf 7896026214343152943150) (lf 99517413499013) (lf 99517413499013)) (node (lf 130306155323589) (lf 1130538762775740532) (lf 130306155323589) (lf 130306155323589)) (lf 16443662515) (lf 10939269136)) (node (node (lf 1417261) (lf 1080962874132398132) (lf 1417261) (lf 1417261)) (node (lf 66526963769431) (lf 17181212708) (lf 66526963769431) (lf 66526963769431)) (lf 66528440295481) (lf 14227767363)))) (node (node (node (node (lf 1138821) (lf 117660831187030) (lf 1138821) (lf 1138821)) (node (lf 11142112669538808283150) (lf 131953610063926) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 14832795852) (lf 1153049059096592422) (lf 14832795852) (lf 14832795852)) (lf 25502318700)) (node (node (lf 11476770955) (lf 1117004865827602448) (lf 11476770955) (lf 11476770955)) (node (lf 1107989974220062870) (lf 139652339056726) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 15638257863) (lf 140753863868504) (lf 15638257863) (lf 15638257863)) (lf 3162407)) (node (node (lf 12282159251) (lf 9371756731943835041836) (lf 12282159251) (lf 12282159251)) (node (lf 15369674949) (lf 1130533259983028262) (lf 15369674949) (lf 15369674949)) (lf 1957999) (lf 3178857)) (node (node (lf 127005338443943) (lf 954858784957300782) (lf 127005338443943) (lf 127005338443943)) (node (lf 5839151123) (lf 90169349013516) (lf 5839151123) (lf 5839151123)) (lf 136905641074869) (lf 13087637548))) (node (node (node (lf 2483101701) (lf 1080956277062172688) (lf 2483101701) (lf 2483101701)) (node (lf 3691405331) (lf 1080976068271767616) (lf 3691405331) (lf 3691405331)) (node (lf 1892581) (lf 17181491270) (lf 1892581) (lf 1892581)) (lf 9445881521099734106302)) (node (node (lf 112711552835717) (lf 1144050653250650128) (lf 112711552835717) (lf 112711552835717)) (node (lf 172627486720042) (lf 1144031961552781398) (lf 172627486720042) (lf 172627486720042)) (lf 13282196226605860028456) (lf 3391803)) (node (node (lf 1220745) (lf 9150503889449974857772) (lf 1220745) (lf 1220745)) (node (lf 15637995717) (lf 138001997414456) (lf 15637995717) (lf 15637995717)) (lf 1144046262788341934) (lf 3178869)) (node (node (lf 57728185999399) (lf 7896026217641687826484) (lf 57728185999399) (lf 57728185999399)) (node (lf 117112149942421) (lf 17181032462) (lf 117112149942421) (lf 117112149942421)) (lf 113038991888536552793096246) (lf 954863182198366262))) (node (node (node (lf 1543577607) (lf 11677319184) (lf 1543577607) (lf 1543577607)) (node (lf 11363446580124630417428) (lf 1117010363385823296) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 7315726437) (lf 17181818990) (lf 7315726437) (lf 7315726437)) (lf 3326211)) (node (node (lf 1225023080250851340) (lf 92365419708456) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 4362592303) (lf 1130484879725854732) (lf 4362592303) (lf 4362592303)) (lf 9150666052579048063144) (lf 3162439)) (node (node (lf 1400995) (lf 1144008871808598060) (lf 1400995) (lf 1400995)) (node (lf 13758980235) (lf 1130538759688732742) (lf 13758980235) (lf 13758980235)) (lf 132507057856721) (lf 3506557)) (node (node (lf 127554691580040) (lf 117659824472116) (lf 127554691580040) (lf 127554691580040)) (node (lf 103367511432038939215151126) (lf 891795194289520662) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 135805189939383) (lf 954875284275494988))) (node (node (node (lf 13355901063) (lf 954863182198259728) (lf 13355901063) (lf 13355901063)) (node (lf 1499191) (lf 9150548943038434689100) (lf 1499191) (lf 1499191)) (node (lf 16443547845) (lf 140753998102584) (lf 16443547845) (lf 16443547845)) (lf 3457297)) (node (node (lf 12147925139) (lf 6641611587432091074604) (lf 12147925139) (lf 12147925139)) (node (lf 1597507) (lf 140754333892628) (lf 1597507) (lf 1597507)) (lf 7584194605) (lf 3391835)) (node (node (lf 8412526040113757855906) (lf 9371765740242601426990) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 121509793800333) (lf 6124994647185017716744) (lf 121509793800333) (lf 121509793800333)) (lf 9224480056519836713138) (lf 548880)) (node (node (lf 1351139264859242508) (lf 9372026952319524274228) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 1549304248956297302) (lf 1153049058962374692) (lf 1549304248956297302) (lf 1549304248956297302)) (lf 66528305946681) (lf 786467)))) (node (node (node (node (lf 1138823) (lf 131954482479200) (lf 1138823) (lf 1138823)) (node (lf 11142328850567594819598) (lf 8855392018564662329398) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8523604055) (lf 13959299128) (lf 8523604055) (lf 8523604055)) (lf 25502318700)) (node (node (lf 909820592747806859) (lf 786448) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 66524279136309) (lf 136355548954736) (lf 66524279136309) (lf 66524279136309)) (lf 16040911015) (lf 3162411)) (node (node (lf 1761431) (lf 7822239236948668891180) (lf 1761431) (lf 1761431)) (node (lf 8412670172895966150788) (lf 2056248) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 110621361578709332567834670) (lf 3309929)) (node (node (lf 127005875364007) (lf 963865984212058158) (lf 127005875364007) (lf 127005875364007)) (node (lf 16309215443) (lf 9395961868) (lf 16309215443) (lf 16309215443)) (lf 1117027414004367540) (lf 954858784151855150))) (node (node (node (lf 2483200005) (lf 810742494416699408) (lf 2483200005) (lf 2483200005)) (node (lf 12282388627) (lf 14362001472) (lf 12282388627) (lf 12282388627)) (node (lf 1876131) (lf 130855843250256) (lf 1876131) (lf 1876131)) (lf 141304358969585)) (node (node (lf 112161729912964) (lf 9150359772062875484200) (lf 112161729912964) (lf 112161729912964)) (node (lf 2056381) (lf 1144050653250650208) (lf 2056381) (lf 2056381)) (lf 16712016103) (lf 3375425)) (node (node (lf 19059081228) (lf 11543511084) (lf 19059081228) (lf 19059081228)) (node (lf 15637995657) (lf 138004682096696) (lf 15637995657) (lf 15637995657)) (lf 62129856946257) (lf 3162487)) (node (node (lf 57727112224777) (lf 918833285130879028) (lf 57727112224777) (lf 57727112224777)) (node (lf 1098999269653364884) (lf 9932832788) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 140204444672231) (lf 107214598307894))) (node (node (node (lf 2617434119) (lf 1144009971319816208) (lf 2617434119) (lf 2617434119)) (node (lf 134702322573477) (lf 1117024657037197376) (lf 134702322573477) (lf 134702322573477)) (node (lf 7852630117) (lf 1098987168514752568) (lf 7852630117) (lf 7852630117)) (lf 3482023)) (node (node (lf 3422724115) (lf 11275075624) (lf 3422724115) (lf 3422724115)) (node (lf 8523341871) (lf 1130537656284774412) (lf 8523341871) (lf 8523341871)) (lf 7449960523) (lf 3162443)) (node (node (lf 88255274414894044227608610) (lf 98967723868206) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 44535388921869) (lf 138004547862616) (lf 44535388921869) (lf 44535388921869)) (lf 1153054011731837160) (lf 3408255)) (node (node (lf 7181033515) (lf 139650057355316) (lf 7181033515) (lf 7181033515)) (node (lf 1108007568553951430) (lf 1153035863883120662) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 9150697582724241866934) (lf 112161125564492))) (node (node (node (lf 22541129293831) (lf 1144014369366392848) (lf 22541129293831) (lf 22541129293831)) (node (lf 65424633159703) (lf 1144026463994642508) (lf 65424633159703) (lf 65424633159703)) (node (lf 1892455) (lf 1153035867104346182) (lf 1892455) (lf 1892455)) (lf 3277079)) (node (node (lf 14295408773) (lf 783720899605282860) (lf 14295408773) (lf 14295408773)) (node (lf 680003) (lf 1130511268676403222) (lf 680003) (lf 680003)) (lf 132507057873101) (lf 3375457)) (node (node (lf 1368103) (lf 112161863598126) (lf 1368103) (lf 1368103)) (node (lf 8707854109071898132620) (lf 7305658325498614562824) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 8121131093) (lf 117653516083216)) (node (node (lf 130304812884133) (lf 100062001102902) (lf 130304812884133) (lf 130304812884133)) (node (lf 1827037) (lf 11140792358) (lf 1827037) (lf 1827037)) (lf 141303956300021) (lf 16107044931)))) (node (node (node (node (lf 1204363) (lf 139648916504672) (lf 1204363) (lf 1204363)) (node (lf 855780147877691534) (lf 9371909859828724056118) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 53332690018385) (lf 15972810808) (lf 53332690018385) (lf 53332690018385)) (lf 1720444884563509310)) (node (node (lf 1140957189) (lf 116554675683344) (lf 1140957189) (lf 1140957189)) (node (lf 35737953542185) (lf 9371909876321398472788) (lf 35737953542185) (lf 35737953542185)) (lf 9076870068535266164902) (lf 3457325)) (node (node (lf 12282159251) (lf 918828887084367916) (lf 12282159251) (lf 12282159251)) (node (lf 1468229558381068294) (lf 2056280) (lf 1468229558381068294) (lf 1468229558381068294)) (lf 140203907735783) (lf 3260781)) (node (node (lf 8486285992611741450374) (lf 1080959575597514798) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1744981) (lf 17181016076) (lf 1744981) (lf 1744981)) (lf 69827109511255) (lf 98966985769012))) (node (node (node (lf 11074084997) (lf 954857684640038928) (lf 11074084997) (lf 11074084997)) (node (lf 1482805) (lf 17046683712) (lf 1482805) (lf 1482805)) (node (lf 1892515) (lf 15570108504) (lf 1892515) (lf 1892515)) (lf 141304291852528)) (node (node (lf 11745222791) (lf 9371729708147047514152) (lf 11745222791) (lf 11745222791)) (node (lf 1466539) (lf 16845438984) (lf 1466539) (lf 1466539)) (lf 16175145189) (lf 3506497)) (node (node (lf 1826959) (lf 954857685445673004) (lf 1826959) (lf 1826959)) (node (lf 15638077577) (lf 1130512371275055172) (lf 15638077577) (lf 15638077577)) (lf 1657386792662171728) (lf 3449251)) (node (node (lf 92919941079177) (lf 1144013269854847028) (lf 92919941079177) (lf 92919941079177)) (node (lf 1761367) (lf 91269531746326) (lf 1761367) (lf 1761367)) (lf 136905775440055) (lf 548928))) (node (node (node (lf 9597689991) (lf 12080021520) (lf 9597689991) (lf 9597689991)) (node (lf 134702859460757) (lf 117661435084876) (lf 134702859460757) (lf 134702859460757)) (node (lf 6778560549) (lf 1107999865461932088) (lf 6778560549) (lf 6778560549)) (lf 3490055)) (node (node (lf 14161207443) (lf 7896161319033439420456) (lf 14161207443) (lf 14161207443)) (node (lf 1564847) (lf 16845537300) (lf 1564847) (lf 1564847)) (lf 16040943819) (lf 3391829)) (node (node (lf 95119098552453) (lf 819750793988456494) (lf 95119098552453) (lf 95119098552453)) (node (lf 59928820162573) (lf 1130534363923857512) (lf 59928820162573) (lf 59928820162573)) (lf 1153054011597586640) (lf 1597475)) (node (node (lf 15772000427) (lf 9371900851529957670964) (lf 15772000427) (lf 15772000427)) (node (lf 1108007568553853078) (lf 11006312484) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 66528440393833) (lf 1117004870861127756))) (node (node (node (lf 11342520455) (lf 6442975248) (lf 11342520455) (lf 11342520455)) (node (lf 135801968418983) (lf 117661971955796) (lf 135801968418983) (lf 135801968418983)) (node (lf 7047274535) (lf 1107999865461997648) (lf 7047274535) (lf 7047274535)) (lf 3391773)) (node (node (lf 47832446984199) (lf 6715425585324827770924) (lf 47832446984199) (lf 47832446984199)) (node (lf 1728707) (lf 1130537656955863062) (lf 1728707) (lf 1728707)) (lf 132507057823917) (lf 3514795)) (node (node (lf 30239724199943) (lf 9150503890549486485550) (lf 30239724199943) (lf 30239724199943)) (node (lf 62128917192781) (lf 127552476479496) (lf 62128917192781) (lf 62128917192781)) (lf 7852564533) (lf 136350381572112)) (node (node (lf 1062952877763674276) (lf 112162400469046) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1827027) (lf 17181229094) (lf 1827027) (lf 1827027)) (lf 1153058410315284712) (lf 17046683715))))))
set_option maxRecDepth 524288 in
private def p24215 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2de30480b699eb01c467a4d65857e0aec1444d3f821a009a103c5630bb5080610082b5040d345e2e08602997700e46b246b385b232ea342c685055e1bfc3594d07835e360239dcd3f09511b7e20c8d168cf700e46998ce31ac916be2d7873b0cf50a160a682851a0d0eae1d586f90e921b7a6b2c2f108a635922b2c03100f90ec666382e486430bcc19040df8aca102c06f839c875f0ec41d7430785e20c1a0c3c145030d36060a2847f1b0d3546036814d050a35426afc4510bd6357a67bc02d00f90c861e3832099e301c467b471989b21412334c6690e3212a21e9c3d31b011c9620683b687ab10541ea46ad84ee0f2c6788d768cef1d5435682ae8ccb19dc39286649b2703541d2803901d936462b185d09b1b0f1c6c64d8f888214aa6c6c2f3035a12246c682711aed1cde0a68736877b170414643b987720fe41de4d8580b636126c6cd750641362e218852a9b1310cc2e84d8784e2061a6c2c4851aea121e0a284869b07134427a410781aa041a6bacd750da936061e8840a8e87120c18f46c78e861b1c6b542838b62112a13fc27f05060b1239dc6b50e751c163a18705085906860a681a09a8f05140288487890e351a6bfc2f100620c1a6bec4d90a5535ee0f182c49af300c46b54d77828a12240c3448585e612141e283209aeb1bd43494d7388020dc26b8c44f095535be24985db088214c26b6c4ab063e34dc3874d6b85e2116c1d1830687bf174c292844a87bb0f741ff83de9ad30e441ed4d678ac611bc2254d65874a0c1a6b1c48507960c82333cd5f00a61c5c03e828f8dea199a146c28d05720a3a01bc143006d343e0a28273035e061c69f84ac99e3041c348c69104db1c9433b426984da0acc134473780e233c22d6c11708360f6a2cdc5bb1a1d165e23d84510ac2129438787410e6e16b2286c59b0866165a284c50d086214226b0c0a51a4a13cc0f6874d0d3f1cb434f4d5f88fa12aa6aec47302e90ebe1d7840a9ab702340584d598ac616526abc56308de16520d1c2db05be068a6aac2d9050d0e0e1c2838314c11c6635a8718986f182431d45d9999a0b142b5823c8bab175421d85d8986730d461b85351865354e0a68d518936068a6a7c0c103ba023410246a98e7e1aa26a6c1ff040e07740594d4b811a02ca68cc3930add1cc63a18730987330e46194c3f9a3230fa6a4c14f03ba009a69ec0531a79351e13981868037006c225431f85e60c7a6a2c2f300b60c8239ac7250e69350e11882c49a83053424b844a8d131a243a186629a7f14bc3874d3d85e60c7c03d86cf8d9e1d0433046e187561d2c39f86e0987330e42ef8c3a9a77112c3058569081534e624584ce8e8f0b3c17346538e8e194c37c84228e7b1d2c2fa86558caa1cf2182c2f106090c76179831c9a6f1d043674159828605622b2c60b0ac934d61788453060915962b2840a806f091c22a803702b534ce22984aa9a63045c20d8140816f10741718632816b02d400780b69a5f347c2114d2d881a0c241b94d2b8c1210642e686309a53131c1c3855e9a4f0b3c1754d2589e61852691c4131a43109468fc2eb1a3b1bf437f86be9a3713b46594ce988460e9c099432b80de0caa623c6090b6218c41ff856e87ab109431080078ea61bda000c007000233a2195c2fb07aa12641954c3f987e306c2f48c469a33346460c85e7188134662f885e51845345e17086349a1f0b743174c83800e00046874c7f881a0dda62fc58f0c051ba63748c5b18ba179462f46e98dd231ec2f48c828dd317c42f38c7e8c97192c37483ec8c6b182431a4d1585f2052c02580269a270e442054d119a2212aa339c005000219ca391c70f0e821c8a688c68d0e2119ce076867307d91a363a186888ca319443464d0f88a612ac671830699d30fb467483068e2b1c5439286e89a1b095c23885670b31342e0af80269a1318240d18497093618d2683c49b034134160a681a29a0703c407b80269a0311042ca4cff83b6089267ec40d076933ee17d832a99f31b2c2124cf785f612741954cf5829a12740d14cef8a0233ba335c7390cd519d639286748e3b1ce438e4ce78ac6164a339cce70ce533ce3a186c699e312740d046e58eaa1b92677c38706e933b666286f88d9732c437c468b8d961bd43454ceb87da33a63638ce78e861b9a672c6a50e7e1a0233fc6f90ca619fc099462f8c1218ba671c6c70e861c42656c42d195a1c6a670c4d90a0d337e352873f0e9533760ed822099b7076c281816103fd336621785d299af10ec220852899ab10bc218852899a719643a74cd181321394665472b81f60c541de453f997a13bc3a6853f0caf195c3954ccf8ea61d12666c14f02a20b12665c1db040533262bc861284fb0b3413e4cc78d7233163a4867e8d2f1a3c17346458c8a1a5c0ec4cc385fa0bfc2054cc1815e059c1024cbf81c615c41db4cbd89de185265dc2311973076c16382c48d1f32c435c427d845a09f2297c7410d1d14b629684390a5d32de3ae86c185ce196e32d86c08e071914381842c8d431d543504cb587220eda659c53f0e5318543948cb18e921d1a3a9c7550ea532be16381fe995b1d043814cab85d632a63a987550d6d329e1678ca585d6328e0508ca18d7e327e09a86598cb21a1264ec0a1193704d464cc0cf192f19fc3a4866c992b325449780a31089325605080a9111d) (q (ReplayFast.packedGroup 6 0x12a2038c0711b7139fe34387510c291bfe37f80ec9cfb16e41eb46cf878e1b3a680cd010a0d39ee3bc83e30ee91e1e1d187869cf302a441a4e7780a60c8a73ac4d91a8139ce17c82fb068939c60d9807c9cdf06b403e4e6d8872142a325c3c50c961212735c18d031e33ea734c0a90269399e0c581ce9ccb03e40984e6389ee13f42254e6185fe0bec1ec4e5f8836170409383da8d770ba4354c6a90d75397630684df0815396e0a7814d043d396607d858f077104960908125004d395e20a86ae9cab07841124e5385f20bf41b84e51882a1b74727c007084539361a48343091e33ea725c18b1aaa073c15f854904411b7616a86dc9c9338f4723cced0845391671e8e4399da1092338c6710e0139062598325068138fe202840107b538f605081349c7701ac1f04e3988e205d271bc5b9044f10643184223844e0aec1114e3583160a32719c5230c6538c62e68e1e9c5f3594110463385c218ca716ccb1199d38ae654861e9c531a841074e2789360672712c1d51ac1388e1cc80e09c4301a40cd4e1f823a0a2a6edc0e31bb51cf639e86129c3b05e41074e1b8a22187270cc2b505620acc0c582210c460a2236ec4150db9385e279861699bf160466f4e158c6e148c2cd4e13832a3552708c64d0dd9383e2e285cb1c1b13fc27c844a9bc7105c6f14e0b8ae2184a704c2d10c3d1d1e14f87469c0f1d446674e058b02184a701c1db05c20892173c29f05cd38060e9827e9bff1c1c1464dfd8a2218826fdc23104cd37e634786129bef1ac43a74df58d2e184a6f9c2e70d1e18526f8c3b7080a0dda6f7c0f9076d337e66f86129bdb125c0ce4deb8a460b841108069044937a61ca80e09bcf06a45fc46e38d0e1b8a6f2ccb10c25378e2cf861e8c1f1b2c3074de189ca18526efc15d04c937761c883d89bb715c41334dd982f209ea6e8c069004d07ce0f982c5047a10cc6e844218e9e1ad42104d81892636026ebc3e7084d337e66f8252999f15dc3094759999e184a2fac5f50caa1d626eac5a90c3d1b762d0861e86c70d8c36e868282df11c40b74dd386a6102a1b2c74d0dba0d926e8c4410a092f060c5821e96ef119c0b74b7182de05b4217800d033d2dbe5e08b7100b601645b74b7197822ddc02b8b709783013c028805317811b3e028848900fa1b3c1914ceb874a00e467583069b9f119c6e6c03f02e1036e06d80269b9712240c24da580d236923a4c3a90e911c1e03487069b1f11fc2f88d32887710ec6c74dc98ace08f26e3c19f0d6606826e2c04908e209840b94dc388e6012c18b4dc18d720ba2270c4e103c919a6334807a9b67003c1a94249838236ca0adc24902b50c1622f830482b711740ad4d3d890600ac0648d3c9b7f03e41334dbd869a138a6ddc06d1b6536e624e819e863f120c029802b01920c7c3678078830f015c13881869b6f11c40b94db587ee0f6a366c2c71995044608880e08d17119c0b846518d9a19440ad415988be056434583069b6712442338db18342067c0b986b302e136be23981729b5b0aec1014dab88e605c26d4c321078e192e32586d299ef00fc0b6437b80a206c467b437586ea0fec1bd48a7914e22a41f188a29b4f14042ac4da5843a125c6824707843a1c1a6d1c5db1b430e6c2b580e08643016419042af8d3e0aba6cfc4230d5e1be26cec23104c5366e24d819e9b331d5c3104d9783c6112a6b6c47d08a635b26cac4e1011f023c0f24ce399c61292385c4930e1536362c783b29b0f0b741624d8199ae176a6b3c44f0a7612926b1c49519f5341e02b8d069a1f1b5c33e4d0981e603823aac4510bda12aa395c0350e551d2622d8306812302440594743891a17e46c8474190be226c150887a8e131c245ef44af876a10141b944ad895e10a425646f58bce1bd239fc41d02811ce61a780968e5b35d46bb472b86ba34d2386c6070ac61812385ccd70ba11c265f281af17b51c1e24b819e8dff19d400546fd8be219ea06fccc301bd0f7e24983de8deb11fc68746ad80b61ab2379c05b1b19165e2ef85968de3053468446ef85f2359a361c2f31ac5055e206872a8287050c0ab415b8286056a181c2f1060509f6149827c831305140c44185828a0612191c2f306451a1e36186868ce31b0c33846b18dfe1ac2324c6ff0c911ad637f86fc8cbb1ad432e464f8d6a193a34dc6f50d35193637a864c8dd71bd437546d58dea1b5233cc6f50cf11b7639686dc8d2b1cb434a466f8e5a19ba352c73f0d491abe3a486ae8d331d2434c46d78eaa1b5a02ec75500b91a9e3aa86a68cbf1ce432f469d8e821a72321c7410c8510b6386842c8ddb1c2c21646db8e1210b236cc70708590fd637983f48daf1bb41fa46b18de20fd2357c6ef07e90d2e36d834a8d3b1b5c1a5469b8db20d2a157c6b1055d1a6635782ae83b31a6c0ec465f8d32076232ec69d03b1017632e805c8c93197c02e400b8c92002a323c6470015190e321800a8c9b1934005464f8c9e002a02ac0550e8535de02d8d76834705340d14d5d8296357268cc60b1a3100de0da80368adf182c2b741e5829e0792318c6090c6118ce3048632833f05340cf419d829a06721a9c2fd06a505d60a5817482e7052c0b9416f829605ba0b8c14b02e1066e0a6819a862f0be418b44e38c1a138a11ec15104790e7617f839c82db052c0b6428580da0a12695c2dd1a55) (ReplayFast.packedGroup 6 0x3d3415f82b51ee9136e4a584db1ebe078c1a68f5d09c5184621b84311dfd11862668606860b2a544e883af188e0d5418286411ee2346c226830b0c223a9c63684611eed1846185844d06aa184268dc641188e149429383af0a0e346c2e2856318da3dde6268c2509de246c14d894c98db2acc510829b18da3b6c2bb8aa09ee3190474d446188da00ee230803a9ecf08d42b7461188e2118c01d4305952a27447b88623060a130c7b34305952a27447b886230a4a149c28783af060a3a9c30887290c053dd61328267009205c2394c4a1126e13bc394853c8c2315c42c3865109de18447b587510896196c3db8f73859a0baa328c7910f26112a182c5250a4e3d7c2c383af0c46180c26688e71d4e28846ff86b9198a3c5a01dcbe7184a30ac6248305007606d43284f7185c211d429285271a363db6261858d0c0d3dae76587909ebf205440b844a9a371fd43f8844a988f143c1d785090712136c1c18d1b125613bc61a44db94e635844a54475846a161c62343af9ebe0ebc05b8641058e02dc23a850309f61b7c1708609083a3c4466685fb0b6e0a0c17c8cc306d63c8223ac47509b53d8e17586b9196218ce705860289b7076c77682c705c218247888ccd0fea0a0a1d7cf5f0c6602dc32083af085e11ac23084da9ea31854775ceeb0ea1136e36f83891e410ebe7af8633016e1904282843909b602dc36f81db05c2182420e8f110d6617dc2fd83891e423dbc1d7826902ba3d32319cf5f03b60b1c7a88169040a18cc320858d1ec609a236fc5b90dbd18ce218842f086e10d421982e10c1218cc31784190d66175c77fc58d1dfd3d467af82e10c123db21a8c2e11e2217ec2db85b90506138c1a883891ea2009c05f8f6a9edf0e247908f51062d3db60ed82c719ba089436681ff029a0234034815d02ce36c465c843d1ed308cc013447582d2130c2c684749ebf3d7c0ed82c71ed2140c0b481fe9ed7107408981409ed3149429382e10c121fd47b24f678b1a180a7b0c41d1ec13d961638cb9199a08d42254f5f8a4a149c0ed82c705c218247af850508d205a413481fd1ec7010c170841d1a963d8609481409ebf076c16381ff029605a465c82350fea112a7aec4e51cfd3d6e20683091dc60eca73fce7f1c793d6627986150e9e19647344f57812a02341b94f559032206c731426b8ae209aa786c5cb1e193d4e0c680bf04453d46790800d00823d3e67d83469e9b08847a282249e970d341a781e49e9307841144d97999a365c1624f3b859e3cea7a3c91b12560b347784697929a246c49f82cd0d2e333a7a2c06903413d0e730844a9e830bb435c8cc51dde3cfe71e892a9e7b22d46b088d09e770b344b44f398046030279bc23505893cd6219842f0bad3cce762826a9e630b1466681df08953cbe03686f09e5b07740604f2b99420ba2794ccc502693a066a78e8100be353a793c56908953c961c48c3c9e47017c39f4f2186920d040328cfa9e3f018c0cd4f1d855a084278dc30906e13c6604981e49e2f38f44a54f1589263c4e0ef852a9e2310741718634997b32f445a4f0f8a4e112a786c5c508953c2e1528ef69e130a9414d89b10316231a783c18b1e0b021c0e74f038ae2180a780c1df1b793bfe303860109860a0a77ec2cd0d2d3bee3098ef981c615c41dc4ef799460bb277ac52309961562779c09902693bc617486b91ddf33147464eed8a4a36f26b0cd251ac21d441558eeb8cb60baa774c2db05893a560ae8e9504c53b9e0ef84e29dcb132c75d4ee3880a0dc2770c30902663b7e07183b89dbb13b430a4edb86123b6607c83b89daf0b346524ed582ca0742769c59d0c053b4673785569d9f08c408a828a88eb0c2c23a4ecd86120ee2765ccbd1d93334c71e4ec79a4e268a762c2bf04093b0e12a82049d83038c0994ebf8b6a16fc2254ebd8d421ada75dc08702ba074275cc2c702d23ade0ed81fe9cdf1474290844a830f12240c34db988fe36e2718c0511cdd36ee0e08dba9bfb0b5c6fe4ddf85ba38c26c7c1af1b1d37561638dde82b300ec0ac41d9828e076232ec1470cb919160a386448cbf051c32f434b85ea0d2a34dc2f50d351a7617a869c9b970b546ea430580760c123a4c05b1b9500e601c87488d87016436141f988da07e26d5c04b1b55373e0e28dce9abb012c6ae4eb585c2149c0c78cdc9d670ba46638e689d631d44757c65b1a4d376e6628cb10266376c3094ead831635526eac4171ba93aae20a84229d53063c2908cdc9d4f0b6c11881151d2e1cfc145821d0b763a9632080b69d47104c2114ea18a463a7e31b80b695ab2b542054dff85320bb237fc41d05c618d408a8dff0e7d022604480330dfd3a762118007800e187a5e0c2d917813a6e20e82e30c6137be2c78dee9d3334742124e97822a0b6c1434e95857e0acc0ae81fe9ba30884112808d1ba13a4e28082029d2301a46a94e8f9b7a0a0a746c0a302690a0e2db82829cef0b8c20e80b70c62147c1414d75986e2d4a39fc2e30e7d07e602281f902e90c1e018845308fa01f433386630cc233cc69b830707ca39da28bc4d10a2d338e2298d790bd6338a22fc03b08be0c1a0c3c3211aea061a39dc4950a51061639d81849d170d9c282401b803a006a744c18d043d33e667c86149d0f011423681f902e13a16249852a9d0717a43254e8180d60d1a6dcc44f0362))) (q (ReplayFast.packedGroup 6 0x3af616782171d7a349a79ec58d097a181a79cc1691e2f1634134459b8c6e166a78ace3d11ed3c4e71e891a9e170bac35c8eef998a3bba783c10d1bd13bbe71e89369daf3cec1754df98d4e1a840bc82991bf13b260ae81c884170ab4105827a9d77248c7658a509ce708cc65c4e2981e604ca623c0bf188d382e0b380f504d132f66058bd704e2318240ccba71c422fc234bc12d028111d603480c081e7334c309403b93a22a5401d80f3103211d2315c69f0d05165e05c873e88eb11d42cb8f3b05d61ae46628e3d0d2d165e3158597197937e66ec82ad041d37967468a029b173a344bd4cbd997a153479d82eb0d72346e66282c71ed532f6171841d1e221bc479d8ee505d61ae466286511d1a3c4a328c3871b4d165e79d82eb0d7232c466286b70d423b9416382e3083a14cc287851f1ede188c2a285490a96194439f80b90b2e37e410a81d31ec52ace0b38d4a8b2f2fc460d8c23178609dc2cb4651822e044c0968f4e8b2f165c309462b9dca18aa23ac2e3083a131c31b8475016e181c28d851f1ede15c42c68ab3058e09743288e3d0d0e1d4470b861709ca32f2663c087068d32f62638d2903923c4a559c6371d3616e405b851f05c611d42c6851b003633ec263841d0c12333455986ef028204b41a24ca1983e2fc4105867698a30b1c27f816904092ace31b80b70a3e146c73b801b1e7123861678d2703aa38a435b481984623a5c16e81150516172c39f8069033e132c75d85c5029a050c06080230126025404688e10f262acc6b08c51070e398c1ba8dbd10313146653897a956723dc69386b919623bbc667892b127e0e1c69648e18996146c68d8d4090330c2c78647939342329c4a647918b26099a0a1c4c70c6e16ec30240f381e6050c01d8a9513a2148c1708f110f221a5c3c98ed71ac2280c1c38e3d1cfe331427286b91dea0bb415288ca8f273b5c511469792362534166829b05d63d1c34b86b91bca3b6a3c8c1db19ba126c7728f4c8c5b0afc11040f3828600ec54a80f313a115f666382ea860b132c78340f381e63b24079857d060a08c46678e97031618b47058edb1e162382346c6b905d918b67a082a51e79189e18483748afb35842918f110b8a172c1188819103629d47aa83871d2e045439f82190ab23bb425f8f0c81e7148c78885c50b960c144a6857d01e624ac27e830b070e0dd477a8099116a0a9465082ec8afb15f43a786258cb23a322bec231199e184c49f85711d2e03e40c583ef84d20e766d583b8860b08c417086091971050e01d8ea1152903ce17086090f221e4c49586511cc60ebc776403b93a22a5407983050c8202dc3208f71073a3cec17586b91962189476e814300763dda0a1c625058e3cec17586b91962376c61281e71dba124c11a85d7077e310c7058c510bde288c53a83ef05323b6c37388e915461a340ae857d02862f9a312cf3b05d61ae46588cc51566333c5508e8d01f2184c53985711d990e767b8862d0c821824118839d0c4a189c3a8865b1a4e23dc6b084ef00763132313cc251dba00ec62684ef129a0a9466788b5127e021c08a8e6480771424670844d08da0c2c01d462584620b1c78a82c4873b267c69386b9198a3c5c1b7c2c71bb50c1607989d1152a0c1405b8f110c4e18942fd85b70b760e746c5836f010e1bc40e7436f9e760bac35c8cb1033a32f476588f706de246a6a8c40d19851bc66a886f100d21cfa6c5cf110b760b1c79d82eb0d72252e6588cc50c5337847b5439d9e760bac35c8cc51e2e3aec0ce839c8a7b382c303430581e60c141b6c42f1b150c1654a89d101e60c1431486230a1e0db44a58f3b05d61af432b8a911ce61284266853d1bda13bc47b891b06de22d27b7cda50de201b40a0494b8a1e08c4145828902ee125c036819f099a08443018e0b0ea2196c69387299d9623da108c94b133e0b3c0ea8d271d7a08421b6c6290c46143c30482c706da1ca479d82eb0d721af466286571ce6128429e84e51ed73d8c15f8dda9ec73bcc1014f13940625ec1b788d09ce73cec7b14df9917a0a644b44729858e08c41458289092e01b40cf815d1baa133413185870e5204ac7394729892e0534225861183be0b121b6c2c7133e349c35c8cb106da382c30184cd1bda0e721b6c2311bb50c1618284350c210c16182850f1d3616ec79d8a9105d61ae46588e0b0e52181a182c305096e13346fc836d1e763a9617586010d7237962b88de49bf316ec315cc25141a0a6446b439d933e2884473836f82f20a645f843058c0e161c302862d0c560c121b6c2c70c1208c416e8f1305890c162dc8493058e182466685710b1e0c14225879b1bf2349a182c2c70c1213640ef84df058a3dbc1198257073a0814205836f06da3c82079ca95060a03cc7524f5d95663b2c4a640f3860a2a544e880f31e213bfe1858f20875f0afc15a8d9681e702dc2dd85b70bf617dc31283af01e53a9e15f82b504c9311e05e8026875f0b841d78c471e9a346e0b28c6d810e0742623c437086a0afc15a81e104ce099402484db81de009a1d7c0bf188e0502079c5b10b6e02dc1d784db1ed603ca623c225057e0ad4094826686a30d1c1b3834481e716ec2db85fb0bee1b7c1708c471ea6021c67d8e73068e0d140798367071103ce14181e30b6e17ec2fb86df1b7a138c7b7840507f60d4407983b6988f) (q (ReplayFast.packedGroup 6 0x81610288d6876303ac099420580762e043948ca3136227dc17686b9198a32c47898de5026604d470286130c2a076c0718099142a15c410241bd998a32c478a417d927e290c1d88e3c80ef1b6432384a302fa01dc0de420589ca0812818c5b1050608f418980d90771337e0758cde99471ca48188ca29bdb248c6f68a52994700ec5c08a39126e328c802503180762e0440c8f1f8d72401451c4819998a32c440c4edd9d1a334c76e4f159c7a33244a64e93929e2adc6f6c57901e533462bb80f2903304d46688614841b0b4c40c80b904191ca601d8b810e5226c44b489f71e760ba465386b70d72246c6628cb11bc304cc09a86130c2a091404c84e50cee074c101472980762e047e9822d1bda3ff43788bf102f2267c4b987291e760ba435b86b90cee331465881d31bc137b67e9822d00762e04749817910322fc405c8f1f033a066c6f690130922005c00680b10ca202ca749c9731e760ba435b86b90cee33140e98e931e293f4e01d8b811376256c79d82e902f21ae440c8bf1198a02e478f8fd3026908168038205205f0c541898172a05b043411e502b9472298454082e50d723b866628ee0a05312342ed4daf809636ba813c6810d4a093a70dca21144a3f6470d5025998a32c4099824b0c251a1611681d51c7a0b4c342502380762742810c4630b29407e4b98f3b1bea25ca672c03b184a2e065c089b1053e27da5c0c295053226ea106c179052a08b45d38bf11702083433b425399ca094a80ec58b0895406e04c86178c2e04d280cc021002602ca557c2ff05f20eca50ccaaf14322892557caad156e168c5574aad8b4216a455650178142248a80ac21f09b2063c294501397263f4e7e98ba69e1f149478745f58b4217d2808c26700920992807c21f044a307c6a0500d827e330c623500b8baa31ba7f9c12f1fe50e0e1c18a90a0130c5407d8cfca00f10341bc840507753fce7f9803f04c5401616682e4a007167475e4ab5956a253a21cc4410872175a800c3911fff0c2467e4ffd8c7a30927fdc0b71e2217dc320450788d2141a7fcc16b04d13fde65b86209feb053c0a682209fe7098c7f581709fe3063c1114d7b8c1a35ea7f7c391081a0c241d941238246047c013406d96da01b410f4f3784623e02689c60b1e6d2db6112821f092e06825b5c40d1a25138604984e0818f2dac5b680c3018e2e5266cc56319b2164a7f6c177050d387e16d8e1e8faf1f5c3ec80269fd7098c23882669dd308c477441ef814a13cc0f74d05839207440318d049e973d2c162462b80ea03420f6c62b03d93e1e07a8f869fd3049c5d74fe78996073a708c2d105d506060c0817f1c213e7616987530d4e3e7433b4fe5822a3f8e2dd828a9fc3131c3034fdf8cee19f471e4fdd881a0dc27edc41b024e05027ecc2d305ae28927ebc49b0ba503ce0798e3c9f8713242af4e179c2e246a709c1b517f1185e34386169bcf02840654be59e320b1227bc51b09ed2f6e20383fd07692dce2458fc2836f06dc5f28de716fd06de5b981b1036e2f6a389c71d0e25046608c8e129fab0afc12b81fe9fa7030c5bc4b7396e606ac5ba4c45862e370c02381fc983f10f4221852897570b1c0b38baa970306746f68f1f09222e0460f81b91889327e09a8c9f1bc93d9e1cb85b30b0e3d9a791c65f0c8d3a4e09a8d8b193f02647494a199446167c50c4baf84620a1a5c1cb7916ea09cc5c1406180c23c8a5d4c099193d185e3a88616971b2ebc5c24b6d96da2e340648ba89fa32afc7e7cb1703722c825b5cb6d16d603145bd4fcd810e071a7e5c2631f9315c40718e289f8f13947aa4ba596ea2e940618b909f8b2c5c58281ad157d3f0e24686349f8317bc3094e0784ee2f0a0cfc49b00d2067a69cc2850e0e1cfa317c4cf1a7212343174c9782661a1c70340cb826a325c0654fbf85ae378a12ac25505893ef61188fbb8b760a2201dc03b14712eae01e81fc972f018c0d04b7d972e2df40618baa9f7307fc162860b1c193ede305844a9f6b07440e480631aa53ece308844b1d7e064c1444fb18b763a6a7d7c3a70c253eb616f8cb89d7313fc75c4fab85be148c2938f4c9c3f170470f4fa986be18527d3ce2719ea066c03683dc9f4b33742a181c884d704cc30980e304d537c62068df09f47103465a46f1883a0b8c3784fa18d72349a7cfc5cd0c693cfe7468f3e975f2e7c0618bae9f3b082c30e41bb82f206ea27bc4f71b793e6e2c78f9981f209a27cbc4930bb53b161638ec504c53e560ae82009f27131c1a34f918b1a05941344e77816e146c73b4f8f85b2045474b82c504321cfa7c6c2cf1f1715f47464f898b3a09ea7c3c16304d1149e170852704423dbe24d8f108de31bc47b78f109f0b0e246304c99814632627c1c3911cb93e060c58e969eff143c2ce8f109efb3314760436f8b3a180201dc36f1e1600ea55acecb1569385e7658a208237046c19383dc8e9b1d3470b4f7b87f210141bc4f798106311a785c2d11e153dde07c82331e0d3dd6096873e9ed705447b44f638a4602da7aac0991e9f185466981348c5332c466282c70c510dbe01d82d105d61ae41b782d105d61ae46588cc5058e0afc6f0403b80762a52308c60d0c213d1e16381690b1a099275ec4c70c0534fe0898d3e8423084475e87289d1f3a3c788403b847e186401d4f418afa04ca6f0cde11ec5) (ReplayFast.packedGroup 6 0x18cc1b789eb156e29546f6819c86df0dbc319803b05d61adc35c8753198a32c474685af138a27a430981331f7e333c2b880e313c23e8c4ed45af86de18cc17583eb8d7232c4672436f807626ec5298cc919a61d143a78a430ea619647df8e8d0266292c51680e3072210341db83b51aae16b20bdc03b0b5e18b40bd895b134625a44b9829305d21adc35c8753198a32c46e58d8b0762265c4c7840d048304cc30980e3048105ee2d7862d02fa00ec0bd8a2513d6207452a88211046207c116829305ca1adc35c86a7198a32c474683b114ee2a9409a81330cee026c04f80e503ae0dbc31e86130c2a132466f436f8e2613241b7417b8b5e18b451c817b0c7a132401d82eb0d6e1ae44e88cc5196205f41f58de5204a184c11685711da63e721f5ccc50a020ec43a985330bba28346e5822d05263e7460d8c1d183211ec22783eb0e2a129a0e9ccc5076105ee51c85af02f6132469381d30d710dbe28089870aad05ee316803b05d61adc35c8753196205ec4f386130a2215c41b7861c82f70bac35c8cb10d6e1d4c0bd82931ff905ee70d86130b3a05ea669c3b119a6381266fc4570ae215d40c08f890c05261e20686070c0a16142c584931ade337c22545af8b5e2a52389cf791ff916be7c189870c7a18cc2d746a382be020c0e845af89921c4c08a826f007616bc7cf82db137636648128fdb077a1a8c05c8f088b5f17745e18c1b1472349c35b86b90ea6331465886210c3a04cc309841708f603542b085af02091c4e28a85130e2600ec51c8f9f9a4e1ae481289d08e2713242ee817d183614cc0f38a391a4e1ae46628cb11d1a184c30a8457094e1c4c27a4d999376292c81284171b313e0e0be803b1f0613247ec8fd312b61e6c4b982d11f3e3e844cb8557082e143c80bc6210ebb1d5c3ae86c1a04a1b027efcc251f1e38427e9c4c90c663f646128fd30aae143c302859d0c3a1d5c3ae865b0076349c81289ba9fa714047e98fa09fb3052c0a681c89fa7008c00a87d90166028c5cf4fa189f213fc75f86049f3f17043024f8380763e0c4ad89731c223ff47c7d0250d713e0e01d8ffd1f0614442968c4e9f07279c5288f79a04a3e82129c0eb04a53d760af80af04013cfe01e80b29e1708dc1454f0982ee084a777c2d105420ba2763c293053627a275dc2a114453a4e20d8d689c970b341688a24837b0b640c581151d2e06f47254e39810e04c270bc1c91c72073a6f6ca5505422ada6f3c1150e7d337e20d8f82996b0a5c5494ab58ac6174a48dc2dd1f3d1e4e247844a855f0034060424785b63f6a121c24704860abc0f54633859e0b5c52a462d9fb225a416a89a2842308445e042418ae232d2108c2bf1d5906f615f82371ef2087a0bec8d702fa00ec1648211037a26ec48489e91c7a331465386b912b6384417682df1e1227ac14d86090a4618b44d841bd842206f43198241124518ce0de82110c6637b41508293144518ce0de82110c660b8c6f682a1022a1cfc05c8de700ea1e4c7258f62837b084448d8923037a1a32316c62d1f1d246e71e8cc50d720bb46f646339d2637b40de853d8d723842120c2a11299084601d89d1042214f448d80a11c7a1a0c34f8ab51d4218cc79d824105263f7c0ea8968956b084429e8ab51237246c1498922956b38f466286b914723844342c293144918ce4fb868512e514f61088eef0d7214f409a82ed0c6627da29ed0170142401448d42118a7a18dc108494f846e311a108c4c91dde0842390c2371d5914f62648fb103a6084635c82111fa6248c708894e842328e47088ec683a732c429e417d91ae1c840be8ded1eba0a84664868f05da3aea0bec72104223c2c01d82c9156a18241718ebb1c2e0b34176822d0d6e1ae466f8677198a32c40be81d302663cfc309840d058a038c2b883b7205f0e541c9823c9e173aec1498e1689c30b1410dc21b09c1084616d8115156a10742dd873f0c6a38d414680b91d76143c0bb8210956b2ad47858ebaa03f19f434186770d3e09027e9c18b1c7a1a0c34f80a10392073c0a9807503d6379c0e980b9178138e601f8e3884830ab412081ea9acb062c6b28e3502722f02791c0e501d2193a680c4691a011bfe2dd86fe9e3f065410f4f1583fe0114789c46702e5389e05780ad004e340c11b810f1bd133966648a92842f04bc1a44213842e0aac1094ca38b8204741de807107b924fe18990068e4300ec4848ecb13cd189e1c386268cbb3ffc2028d2c840b1a1c3a88cc882f715c4300407791ae2834102817b00762e041649023045a079c1048a39059a401435b86b90d7a19dc6628cb10d2a051c7468133026a184c30a80e501d2026c2ba857f09aa197432f872109ea1fcc03b46bb8d7609f23ccc58b0b0a3c3a319ccc51e3d083601f813082f7081401d82c902f633920cec2e50d1e33220bdc1e700762e0449f817b13ee3cec17286b9198a32c46f28133026a0ec430a861301c6026450a84e50ae2401c817820082f724fc01d8b81045a06743788bf1028a05ec0bc879912e63cec17286b70d7219dc6628cb1026604d430a80e501d2026c26a8f22833b00ec5c0893f045a337c31d8ca302f22fc41068e27033a1d142488632994725cc4c789a3203e3cec17285710d6e1ae43a98cc51b96362c0998997081a038c65a493f80763f4c4d84729849a184a251c58b0c0d)))) (q (q (ReplayFast.packedGroup 6 0x434222812f1fcd136666e81c10aad07ee0be80cd02c2052c08281db023e0b7c26481fb19fe087c0df8d311cd61fd4737870d0a960d1a0fdc17d020a011c159811f019a052c0af84c902c20b7c0fd8cdd039e1fd4623810d025e11120fdc105007605f402382b3019a052c0af81fb02a606fc10381390262038c4e8822d02661a04352824f052628e2103c0bf017a26c43db8c4719a628546818f0683f7076c5e08ead017a1fd409140cd820a05f408f804705be081c31d80cd04023e941008c6d0386153c0f9cb85173e032461e40cd80760acc0f981fb141a03341b74445888a39ba1b7c2d50c760b7c67f8d310a1e17545568c6f1d8e3662066c4cb019907ce0ed82df1d52062c5e08ead051233740e480bd024e150c2e887f5040211240f94207820a0b7c0be811f1d52011c26481c903160dbc10084d919fe15146988605040e181a26cc17d023e0414023836f040213240e4818b03a23f6416f8ea9056600ec041813f027204bc26c87a70f8e1edc730880f0a3b0b443ae8dca89b33834222cc47073603821b7c4c90392062c0e882df03f6033467f850f007602640968141082207e416a86211e521d5a0fcc9b10c5a27da066c1d1013201d40e480b9043a15641be80cd1e5219b208fc03b020a05f4023811f05660dbc0fc8a0c86df0b7c0c58ead05123374093870a83f33ff465a89d083e7062c38981231d59047e082817d008e0acc16f81db01b2057c08f81f319fe087c0c781c119ae07e20f9c10502fa011c31e82b301b2057c08f81f306de133409c81cf025e38e21b7c1f7007608740e0863d1ffa27446268c49189e0a4c29a8a50823f0dbc16f81db03162f047568cdd183e047c623436f85be10fc22285291fe907e631e8d310bb618120f9c03b13623f7c4fb40d9899a31b2023c10505be05f40ed803b03f2011c66581fd029605840af80d91d5218ec2ff89971c1a278426c856b188e1a3206cc17d020a076c0238ccb05be1ab401d817d020a07e431f81db008e07f40af814b06de265c0b082df188e034c26c81f301ba036438c81610296157c40f41f385be076c4f0818f0c663372023c09903f2041416f817d03b600ec31d81f31d52208c2ff8997008e33fc10f851d0e2a05846a089e10ad61a363468a0c8e2b0b7c01d85ff132e3aa40ed8eb71f72139470688210ad61a36698868c808f00ec41185ff132e0b7c0ed804702c2057c38a8987188d011e05e803b104617fc4cb81db05be3aa475b8fb91c1a140427c82c10ada159c6a58353008e010c09f840b0772103a410c9b1144615e430b45ff83b60b7c7548bc10fea17fc0b0815f129e27822ffc2df1d52076c75b8fb9047238320f9c1f90c76041416f817d03b620842ff89a31d6e1ab475b803b132e0b7c31d882103b607cc66d80af09f6311c26c855f0896337424581c8934700ec0be810503f218ec16f88210bfe265c0ed8161134633fc10f818f13c2335c1ef823d01ba050420d868d1419278616f8d7b1f6e0b124d1c17d02be00ec08281f90c760b7c41085ff132e076c38a8c4719ba034c31980dd01b21c6678281c502611a365568c528bff0b7c0c58cdd19aa0dbc0af80af0e323ada1b7c2df0316337460f81db178202fc05e836f004e034c319436f85be076c0c58bc1046e337460f8c4683f305f408282df03b600ec1b7899703f2332c0fe814b02be1a3475484c91c1a182c26c82c5188e15ac2b38cff0a8a17fa346c17d020a076c66582df0d1a1ab680a8cfe8d1b18f40be810503b607f4665881f03b60b7c0a5815f188e136431e81610abe13ec66e86ad089507e601d817d020a0dbc4cb868d104607e24cbc7a70f8e1edc168881905263702411c14b2032140475b41f98992076c1b782df007607e44118cff0a8a3adc0b08e6f0c160b142b585670c05208e16f81db017a02fc411816102be1c54013898799ba13647374823817a132475b85011e7e074238ac0bf017a0b7c0ed816102be02cc01384d90abd07e626482df1d52076c0fc468d820a0b7c0be803b0c7a208438a87a70f8e1edc40c82930d1920865958ccc8e2b18f438a881f87120e0c61e41f385be352c1c483830022057c5a981f31d6d1c5608282df02fa076c66d80af015a1c5467f821f19ae39d40c6900f1d6e009c6bd81bf01ba03640984715820a05f40ed80af19b618f416f8c4701a613642af8cdd0c66037406c8e388d5b12e424986048c670b7c6bd82c50a522c54249849502722da45a886ad1605157e0ed818f043a112c27d8dbc89b3182c11d82c486df0b7c0ed818b1782337405e87f50abe332c0fe84d9029605840af836e8abf076c5e080bd05be062c66e87130abe352c31e8cdb099214747ec836e8c5b0b4480b455f83b62f0405f80bd01720b7c0c58cdd01321c4c6a58cdb0c5a1324280855f039e0df403a80cd103219b2316cc1f19ae18cc316471382be00f40e34633887e1114294462d804e08dc7d9461d888e009411e45af803e004405941f98b5e38340fc8fb90ad6159c2ff45af899216bc16f81db1d6e155c0b0815f1cde02cc305801f058a37242b585fe8b5f0b7c0ed8cdb0a02332c76880af015a182c162823b188e3a24013436f9d7e048c71a417b882e2a22084ce05142904160bd88d6800b0424002810482f705ec01d836f12b6268c4d0897319921a3c777436f8076) (q (ReplayFast.packedGroup 6 0x136e02184da8fb3331473447c78c1208c46c347c5827204c23dbc7b717e22fe40dc8b748f6f1edc5bf81af16f11ede0d881ad18351aee35d8a4f07d229023dac11707b1019e0338069175d1e6e6668f6905891e4635a84248d1f1a3c176472980ce017c09847198ae21c5677586128e270b4c6ec46bb87ce0f8c52346ad84ce158c7f587908d531ad421343cd88260f322c2c58520391a462be8e688bb317640a0454f998a32c409a86150132153a129c57b04a518be2388594898b15e426245d981960b12140c21b0bb103765c088cb118e0a4c46740cb8502037203bc2cd0d75011e02381a501963a6c05b82e300ee34e45ff8c25034a069c0d78be70c5e312203bc0cb1f6201da157c00f055d01de02381a500ed18be233862e8c67330c793840a8c5b311c74240dd81ba16c62b5823c8adf0554467456d82f20a7478e8dd88a87043c3904383996e372a121c58f1b7d06f680f8243026d032e54a803b019627420c4c6910311032e06581bd008e0e241c18c61053e208a0dec047037a0a7c51c41bd86aa28e416882eb0d7232c466986130ae240aa065c047037a00ec528854305a20bac14f8cd30d722a846628cb1026604d430a86130196038c04c84e50ae2401c18a831302e62faa2a1ca5114e613761688f8a898b15dc4ed43eb89ba3c620dec1a5008d05f67028a80823f16cc2de8e628187126469d404791ae011c26280c302fa0b8430481bd07d619042918f111c06057c7fa8cdd0b3a05dc01d81f9023e27a44d890050d72331465888191d1a04cc30a8ccf0566271407184e513b63c1c2068f5d2019047e0ed803b09b2288c664874f0cb2327c6f282b30a023d7408f44d9845a0b3480286a904f50fae0be80470186131401d89d11d42107430483eb102e330c76e856f081a1f621f5c4d90c4635941f58ea1037a3ad4170803b0a863b742b785b10ada053472d87b501720a4c35645b187120e0c2d8456f99a62a022a1ccd30a4a20545108aa11ebe0a4c166879905d23464159879a89b3408c750841d0c12334c2a184d9102e3b743ec45439d423c442fd86a31c0602f40af81bd0076334c2a18389070602cc2b78edd0b63305c1498a028adf2884539829301462e822a1c2e11fea15b454041bd9d6a0b840ed8609007626ec3e387c50e26334c5168a430ade190452985231bd606f427b8501199215e47888e0313ee07e42a1874b0e9e02f411682b30d4a19646818f0704a204d46238153013218ca2b7c7c50f8e15b675a82e10ada1494311879907d6112c1c98d190e4a08ec7b080f7188d15b62b68ea1083a3c447018ffb1ea617ec05e856f0d46340c78380268adb0b840c5815f0b760a2470c823919b63c3a262d023008e030c7b18cd3083a182440f84d90fe205f402380c3147200ec05b8e9b0ada13141598f8103f230922b6c0b71d363ec42d883eb0e2a0b343da87b71e1d131617081db0c120b1466d856b1e1d0fae0b084c50392074410e8f74873713942b881c78e4a101441040c38186235a0cec2a10339042604a882081971ca409940c3807627440e3817d07360ac41598047018618dc0658a39007607e479d83eb05d1032e08a8e970516053451c863701961ae4693894f05d9032e6628cb11d1a04d46648615013229d440d84e50402058431640c3838e05f41cd80470c821c6437880c31e760bac35c8cc5196240942b68c2317e205f402380cb0266184c0718571130e2f0c13b8108930f04e409690128adb19042fd8f048187190438c86f10f8e1f144fb8713019628b44c3856d026a04cc0718e39027204b45d29013170609cc0618bac930f0ad431185b70bf634140b081f71d1d04266f28ecd02111c6615882b31fc9071e0e390228b2f058410041c7808e28e438c8f3b0e29032e04c81f5038e01d409685970195253e15089a090473b7451646bb85261aea410c40d06120de2407c16103910e6e51c804702fa00ec1cd89d1101e362c4bd8cc50d0e1ae43a88821104618dc76e899e90473ec476b482199922682407c2cf101d0e6e8118a39073605f479d880f85d61e6e35c8cb1198a378435b468d8992073a1cdc047147205f4407839b0f3618241718ccd19a6263c34685bb0c461904280862d09821942346c1150c120b8c6668f11051a0a2c0c882bf0472389c10185031ce90e6e16782eb0d6e1a8435c82e30c12045439f839b0172188c34690251942380433b480f9472011c38ccfb10e3226841508c248e330b3c38ac2eb1f1e3092389c03b13763a3434387511dba3324528863714a51c2e23685048d5b2fc45d38c230272381a129c25307610d4e04a835287371cfc05c839a8d1b0ab41158fed041d19b600f8019018118ce0418315009918b63118f011e190e6e788839b051918762dc8d688bff16ec31a456f881a18248179031069a102a2b6c6870ea2184c2b8855f899a180a2a7c4e50401150e66682c503fe18742b58161089513666a88806888b11a41bc439b82ee143c109436f8b9a35a2103c0af03f9011e0238a9483f715b41cc823c808f011c46b41f983f226ec76389b083f307e47638eba83f3294c14b89f682bf062c16c8cdc823f1ed4103410585a23fda066c39b0add011e082817d03b6047c02382b305be00ec066814b03ee05840af81fb0c76136428787f5088a2f041b78d3102f607e2222c21d188e) (ReplayFast.packedGroup 6 0x33aa085c3c50ce63a0a001cb1f01b6000c5a18b61196a2ccc2f7845b078e33ac0978ae680072c9c001810b163e11f42f584b70bcf06bc58b44b796120e8c6d4410b800604b457881af15e900061e280010c95000e00180db0c0612dc594400388fa2c7c02a828500060c84579400380aa126c5cb826f163e1b443698cf304da10ac02c8b191ad6000c085442b80aa0a14579410b878e042a06dc4670856036c34984b7880e0ff41d98403063216741eb8b19163e179c59340db88060c64203859d07ae119c02a860d0c160ff40a584b70896006c01180151e26036c58c8b1f078a20141d283a315be3714593442b8cd6119c02a860d0c160ff40a586c3096e112c00d8023002a3c4c06d8b19047e177403a8b290bf210ac1428b1f164e3f143c3442b963e2c9c579845b074610aa361cb19080e0ff4233869307660154306860b02962ca4246844b099e154c58f8b27074620342f78c248d2701543058dc517b6164a335c33f157d179e1d185e1078a2a7225cc05508120ff41b98e8706e102ae1918b2080131cbc39987030cd6002405544b581862d6a191c14b08ce12d202ac0551636179c25c8323038206940a5849d094e11b42388b210d26199c5914693806212b658b8b270bda12b458f86c70e21199e30686090a6614d42948b248bcf2c6402a8323029611cc2f3466388da2c8a2f3cb1b094f183430582fb14e90716294854b159901560e28abf064607045908323034a1834305847d094e0be42398c6f1a82126c58b80550cc617c42f38b5a8cc735c425685330aca18345918e8b1639159629c8b2480ab0c8c2538c6f09361834305847305f235043878d3716522c94361805515e604e456d44a7894e2c6459384530062014c0d2860b08e2159433386630bba33cc2c9839f0d25129e58c81a500a60c1c25386f28dab182c30486d48de711f43aa8b308dab126c2e844e989d20c0a367cb470bd62d02349c4531afd12ee330828f1a6e1c5c60e84ad077e17742ea4323838a073c25d814b08ce12d425c8b17064618343058c6f08961b3c59f8031034a182c30486930daa17ec5a8469396162d3c6a38693051e38c2367c6f31652133416082bd0512069430486cf0c121cb439d88250bd22c3239dc403080e16a42d083d710251cb616082bd0512100c304840707ae1ec2367c2730f761ee42cf86ce8de7133430586090dab174408e85d28d9f1cb460e44b9838a2afa25ac60d0c160bec3c944a78e2e0a3c2b244878c1a182439d43e1889e14d4253432385820af414381c5034a100c203814b039e119c65c86cf08ee12e425a848b091e0f841918acb16762c4c5808b4f0de62d6a191cb6f057a0b041438b1716360b0c15e82210c120c8c5788b1104ea0f2c57d8a1f0a22286a191c4870d261b541918af295f725b44b3859f12dd1b3e0a582c1057a0a1c0e281cf08ce32e4306860b18de1b3c22547b18f761ec42cf87b88d9f0bec16082bd050e06942668afb15822c1c57a8b31165e1b3c5964afb8806101c17d83e115f62bc45858b0d16260f1413a87b095f70bec201840707c233545808afb1b0a2be266ac2fb0c1209c43dd87b10f72167c5658b4f16922d6c367c0310d9d32e6306860b080618242468f430bb532862f285f1167507160e28ca1164132d60968afc994332840df8cb4996f179c2f28b30996b2c142978b171a0e04b45794ca1837e07140d2814b0e1e2c845828b1719422ca458f847f0eaa2c9c3068d8f0be22c6425686ef09260cec59285391639328623f85e7095a12ac2298b1918de0cec58f8b1d1b0a14e458d8c9f892a2c92637c60d0c16052c17c8473089531b622b83a306b60c0a228c45308a22d1a446c37f09da33e2277c4ef09e62232191c05907960c8a629c5f91ab1061623f81848bc70b442f14c4f8a220f52626c4ef19f11cc635c86bf0dcf331465886b519d2184a344c29b200910ae6d483c708560fb42c187310dcd14ae1638cb90c2214aa0adc68902b531260d38bfe983f09bc2978d76983b12246a2474984121d225fcc5810e292fd61688f40975b0f8c7514ba785a2105c7158e108f2310543c88e0887f710141fd83b294a310545284ba5881a0eca5d0cc6917da06cc5c44b83858e05747994b81882a109437b86f90ea632c470486130b3a3c0a2f1ceab10461be43808cb10cb6184c2f182e896ff08c46df4b7b89de3d425baca211bad2da620983e708452d4e16b88229607196c176430780a60c1a0bdc41502f52ade0788f0683c7078c77640cd84760332559cff51ba1257e16a895e95633ac469240db8b1e2abc72c8d8d01b60ee2556c2d1059e0b344b7439d81f2163c1ce8f9a822303bc088446f88de0c5a356c6ad05152aae37c84249543005c00680b094eb12742254a73880a0fec1db47918f221d6a528c0070849293e20a8e0894970ae41588264948310541688d209443347417649e7858e07fc559820293c30b441ea4233872a08ca40ac2351029268e68985d291970b1c0b38e0b1196098a285c46d0a1504461cc81108ccb199408149a196f606b45fa499f8b4216a452749979466028c442498785a21c524a7c6cb0c25232e1638fd4918f231c1f383e9153d231e55883e31555208e20a8e9c809b058c02642338466342240fc46d1b9904461198110902f10bc73648158b1234623f8c2c71e61))) (q (ReplayFast.packedGroup 6 0x144001847300560cc46e18c6f00ca126c30682f90c163504201840707ae159402a8dab0942194408340658006370c02884a100aa36ac03285650ca2236403dc5e71609019658f800300560cc4637849300a22c6c58b8b05038a2ca2028c02b00060cf4590402b957e00ac0018c6f00a2127458d4051805601440558b1a80a300ac58d800318de11cc17c860d0812100c1fe814b018612542b28b17160a014437a8b2880570c641be8003005631bc248834680572afc191805302e614cc032800318de01543048b23160a3a1c569802b057a2c842b28fcf00f6198429787490a590af62458b251f8a34f20b9c065000631bc02a8173157e2c8c5908e8709162b4c18f8b2482e70af455f84a10632000c637849f00ca015430480531f9e0c0c18e832300f600ac0b9432380ca01540648172863b198460f84ba8607019402a8b0f16223a1c69e8ad0857b2afc582800300a631bc2498b290dea2c5a032c065157e01540018dab09ca0b0c15b820308060af434b8055000636bc02582f90582101c0a58302860f0cc4001430380be023468a8d3f09b60382179c38114f10a1e20182bd0c120b04203812d050e0f642ea41c5835e3612032c4e500ca0df40018c6f038a0c8c24a8558838b000c63784b300ea036e1be834680cb01d41be800318de019405580db068e100c203848d07ae041e58f8b1b16520f1454540db8a6e2c842458b2480cb14ec25080551f9e236201cc2c3056e080a001c00300ea12ac191845a806b14dc6c14003800600d41918b1a806b12ac0328b21157e00d459182fb0c1a182c0a5846d193e112a01acb1908f200d429c805508a60714252871119e61cac0838cbb00720c1c6e280da820f0154204840307fa101c18e403988f200d429c8453038a12943888cf300720e8c181812f020d071617d803506fa12e4305814b0bba10ac0e285eb0bca2d8c5b3818705e6126470641c585f61834204840307fa052c5ab8b5908da177c25a406585f600d4306860b0296071422d806516862d7c24a844b08e22d845aa8c6d0d9219d4096812f15fa2b9c599824b1b25019658c814b08ce129c2388b270296119c2538471080e0ff41d9803506b60df425c806508fe0ea41d1812f15c911fe0a584a708e2015439b849d19f62c7c2f58d1714d5119e01a82fb0c1a182c0a58b25092a112c2388b0508fe2c9c58f8c6d0bd633cc3888d6688b700d41be8348838b00d429b850f09ca0df425c8b190ab20d6c531403589560c8c5908b1d0006116c01a8b3f168a121c2a58b4a806b116c58e803500062c6c3068609066a2b1c24a81c4806b00d42554185836201440c2403585f6116c58e80350c1a182c0a5846708ee112c23884a100ea3f4401886670959119e25080751fa200d4227846719e61c442548d710cce126461f446785f61834305814b164a2c7c24a8d79089611c4593445b963a00d422784a10a6a11e423384ab16322afc58b8fd1006212dc2548cf30e2e0a3c58f8ce3197638c45938055029611c46e2845a896f11e429a844f02961c4425484a51b7206e458384a708e22ce42f58b308957000c58d446780060cd458d445b894e2b7201ac00316360c8c59082fb0c1a182c304814b006a1254225852908da152c5b24035829600d422d8663094d116e58281b1066a2afa01acb19006a114c17d860d0812100c1fe814b164a2c8c23c846d0956030c228ccb7165100d602a871119e62c8c7438ad3006a34d41aa8429830e154459542f38c1a142a001c2f30c1a18240018429091614a42a48b2a8007000c59241878c1a1c2a001c00309722c640c3842980060c641a0418788ce18340c3850516460d6c29b8a62830f119c306860b029614cc214835b06ba2c8c02a8e87030d10a653187cd0966112a18ecb571d0e2b52183c05516c63a1c56b42f380062c720c3c54d15b105ce5698e871645041e02a835b06ba036e5748e87159d000e02a8b1f000610a423e81731b8a10ac2ee80db1a6619ec3878d37020e2bb42fb8aee820f11f418e40db82e611c43058b1f00aa3714214847d00060c643068403080e052c5718b2d01b60f6457b8059078e0c840c387890da62c24225826d0936041c13a8b4881b7036c0968319068905ce214847d00062c7c06d831908a205cc3678b4709561c3c69b832115ee0bcc1d38ae302560d12179cb47080e0ff41d98055056e0b041a2812b15c6116c59641738852000c58f830708fa05cc1d183a516722b2457585f1025634cc57f870f1a6e0c820b9c42908a22c7c20383fd076611f400180db0632015415b82c10f0a0d1401f84b70256099c0b988c308da0bcc59c86fd15d50bce23e82f31abe17ac2ba87110e1e19ec3818cf309d22ba225bc47d0632100c20383d911be0f1c57a85f1190635b2214c003163e036c18c805508060ff42038b4308520ecc5b083a3068a12dc09583d915fa0f1c46f44b796662d8415b82c115ce116e133824b118510a606d8b1f063201546e2842b08520d12215c4710d25000e06d8fd100aa000c6e28b1915be015406d8b1f000637142388693085211f465d86c51a6e10ac22d85f71679116e59d831d878a0c72215c05501b62c7c01f80031b8a11c43498db7047e10a42ee847d19761b1469b8321074a042c59481af085617dc58a44298bba2d0c57383a5025a2bf41e38da90852) (q (ReplayFast.packedGroup 6 0x9a004c0090b0500de22a8d11006d0ff64a78422863b105418e40438086356a0cdcd9b0516066a1ddc29320090ece2fb850d1aae0ed21d6c5fd2041070e24881c3172d0ea62be813487430e14690437b802a080c0ff808d1a150de615f82b504c50dce35a8ea286d70a9417643678b3e38221b1c4a10c050d8616884151a5d0d767558d1d00390d6e1c284268697170471a4343882a37f219dc38506730b5c627407b882a01ea183c709060e069c709432399920f9c21041e983d230d218fcb870352302a18ec6530c290c6600181fc860f2fc40d58c1a82ab05545c743039e521be217fc00305860adc0ff42fd859a348a0e2c2e103890bee3ec86f885f30b8c71b42ef800636c215ec2db1d9d0a3e1d886e307590a1e11e84e083a70a8417641c58a4608920dcc23105ba3f8a0c3c15d04d105ce676842682170b4441140e783a61be2061c29f05d902ae16e8fbc80f70e0421240658b1e3b6202ac59d149d01460288c2c80a717dc05b40258d521d3a011c07b1d19006e0a381490d3100563fa8015004a014c011801b05f21be46628cb100ca04cc09a86130c2a038c04c857109ca401c3f440538036014c37c8cc5196204d41b0861480a70054012c4250822104c17d82ff00a5008e00a8055004a1094208802280ab006c17c86f900ca0152011c2fb05fe109420984150faa39f43f1401b8046005417c810b003602ac37c80e70fe901ee05183628037030c00d810b0046005440387cf00f6109437c8cc51d1a1dd2061c01b0216008c00a82ff0186184c3a786590d6a04cc0718fff100e039e03d84248187006c2b887e9081a2aba00dc10b0046005417e82f919a605cc1aa80c300f6109437b86f9198a32c409981350c261854071803307420e9c073809909ca1b5c1bc808b09a60ff42b88443087a10d417d82ef088e0be463887710ebe0d2c3d18e490c9e1e3c02d82691706006c6034173873e042c011801505f2103c3fa807b084a1be46628cb10266184c1d38b411985042e00a82fd05f20fdc20887f5084a1bdc37c8cc5196204cc09a86130c2a0264272837902160e8436b83590f99042e17e82f9082200541fb87f5084a1be4658861509ca331409a809906f202ac3e780a30ee901ee17d82ff082610543f68e7d1001015605587ce8047005417c8c27004600543fa82fb05fe04d466286f9084a104420980538f6a1fb2012c4250822014c3ef40238ee202643fa802300aa028c0124055802a110c21a84e50aa2185428286390e9e0dac30486b5084a10446614025802a1fd40128055081a1ff403d842707d21fa203dc6f91962333c3f44055802a1fd401283f705f2103c3ef805301561be2029c2fb05fe375c3da87d4804b0bf417c83790fbe00940718c9702661f3c34387510c2615c4557402585f20bfc012874f0d6a109c1f483b50f9d009617c82ff0c26333c2b883bb0f9d008e17c8c2a803b0b44174401586fa0be417d83410216131c02a8435004a007400a84470046206c0b9880700a61f5c03d877b018602cc051803b0af216545d1417399a6030a085c37d00aa042c0618cd300a6201a085c7cd0ee23b743fc40c38ef600ec3d3405586fa0be417d83410186015437c8cc5196202ac08381350c26185404c84e506ea1f3c2bb87df098e061a061c37d05f20bec1a184110216104c3f6405586fa0be417d83410846015406184c702e6014c0e281b9102107161f1880903730e1473d417382e6061e3ee83850ed505ce1bf83810ef9030e02a842306fa05cc0618053030e1f7c1c08780830f0f9c3ea83810ef105ce5d683e91025030e40283e7101901561be82f905f60d0c061805507ee042e0968e60820f33146588fa90269030e3e683810ee102ae6628cb11df604ca03ec41b0f6901ee1ae835b1e9d01966628cb102660ea4309405585fa0be47298fc706e5014e17e82f905fe10341d98fdd06e615c4272901a80a331041e58bc88073013c0178e7080370534225801b002a36c2016c5f708d23562015c4990ddd000e0158b1d000611cc028860b00a617742c9802d00aa3714637833b06720cb4184806500722cf42a8818680cb000c19c8053005a17c4590405380060194196805280cb000c1b3842880a701940298b17005a01540018daf00a237140158c6f1b560b0c15b807b1b860da4101407b847e0adc30482c1073e163c03d88e911da10542128ddb0df101ee0dc81af15762b0c55e810b09362b2a032c33b0005014e0018339164100e63048ae1166a2ccc5608b2f1942124c24d8b37160e14d41bd81b1063900b602a80031b5600e402a80511b8a2b940018b3118de11dc19d8339065a2b145aa8b4d005a06e4029807d051e1c5c1c485330952113c5ab855116b900e61b483670071014600180551b560b0c15b80511b860da41b3820280a301540018daf056e0b046df402b80a2000c63780ab093601ec0328055000636bc30480c3015600ac2ea840707fa37ba015c00318de02ac24d85bf09320a1c01540c380a2030c58b85f1163d030e0018c6f015616f402a88da8157019402884a1000631bc02a8daf0806101c62f80ab01861144472832507ad030e055806500aa000c6d780510942317c6378403080e2c7c650807b093a0f5c54640ab963e02ac183802a815700ac05583c7078a04b458040ab969e0f240968af880cb) (ReplayFast.packedGroup 6 0xa0c06043638df21bec65886570c2615042b883628a9b18dc1718e370fd514de3e183e30f8113b60928e9289d314e432044cf85c634c2262c5eb199112e6291815e85e318f4023402385e20bd401144b7869a008225acd0f02650ed60958013062a0ed2257ccc905421a3a0fbc57b03ed129e6628ef2891708c470f44878462377a223c309088e15c47ad83fb09ca3d5469644858ae218542728f5a88ff0d3c095447785e20bdc2bb86e1199d11d620d8ddc88e7058426081d088bf0a0c0a0445d807621fa022c1db056608dc0ff8ccb008a004a22dcaa519a627aa22ac07b08a733b4746444b85a63872224c15d1f69111e2068e290c26038c3a78ba9095d110e26289e90b022a8a21fc21d011a11d221ec2d10bc60ba42f485ef0eb2293a21bc2cf1a4106b65c281ad17fd10d61e483c5179d10ae35f86b50d6e1d4c16884150a6e3d42210c4ed1ea106ce5e78bd5078a2f42000c00103650f7e0008630875b00042cd43a3800212da1bdc00109d10cf6000837a8057000401543378002129a190c0010c650c1e000848a8247000409142a38002121a08fc001023d0a56000847e8513000423b4283800211ca13bc00108b509960008454849b000422941a980020a0a0a8c0010895053e0008446829b0004221414b800210f2092c001024904ae000843480b70004215402780020f7a010c0010841004e01380018b7e053413b814b060e112400083ad002606a45ef8bf118420cdc19e86f31826306402d84890746117c3628d37064212145e18c23025617ec1dc857c80270934158814f029a09dc0a583070b7e0544152829f052a0a243d44001800209340a78277029a004c0a8814b00420b1c058866b01423a5c3c582990c5900060a7814d02a2000432882cd0bc900062df814f029a09dc0a5830708921d8c1d6829f03522f7c6108337067a11742bc85650b021bcc6098c190bf60004611424d8b7e093425c863c849b053413b814b060e131c2df84b90c75053e38482650e1212d42df814d04ee052c183814f08921e7c1d68fc703fe0ac412684370f921b4c15186ef17d110de0a682770296192a126c449029a09dc0a583070b7e0eb43cf81a5087e10dc12644b58b7e053413b814b060e069421f8437029e11240fe820105620b1c25a854d0f3e093631e84cf0d9e17ec14a87ab049a3082384c277002600843c680b10ece028433546fd81f21bd61b784051ffd16fe2df82768de709dc0a6814b17c22fcc0d38c148ddf09dc0a68bfb034e308213bc2770f051b8e2dc8f108da71f242bc879e8da30b345bd46cf829a05447dd46c9834e303a363cc6b180a06ac5f546c38702348a354c2cf033912ae1c28c4c88e308b434c41a9829a052c0d442ef9b5601241dc41c982ce12aa0d9c0bf017a009c091872082b713240e7803f0391018e031803f08e20bba01cc0390366056a01bc1b5006d16d638e8732898716d411c828a8947130c25146978a9618f2349c2d1082a405a305c2011b5e0dd208ec4190239166e31b859b0b76146c28f848b0c0107a60f48b948b0b0b4c6fc436f881a1612131c60b04c507c600181f086cf10541b3411d823a0dba1f0c47907c119ee0018dba8493000c12441218836048229cc2e10a71118e2318c5285870aec161418189f63c020a2c145030115b6169856c89b30a4c26c43af81ea232a105c2d304150b0e16183ae88b718dc22d4631883213a4318467385c20b12338c4151c850a5614a879f05321e72335c14d02962e3c5c881a71725199e64c8e8c885b15fc2ba842c8cc70a64174462d859a40143168df48cc30b6c7f4465384a633141548dc08ca3052c327c2eb0c5a1c52325c4c7060d18e61678b7a84cb0b1c132462d8ae21ae47be8268849b05340a58bdf04ea09340948bb28c3b0a4c2f8cefd0c250f962bb83e50e7917ae3658b688bcf0f8c69745e59d2e1d922efc3e90845170620a8620897318241718ccc84ef05340a58fcc84eb170413a84b9178509d613b827517e117066118275179516fe0a6814b17ce31246124585870e3c6a132c1510296099229bc6210a6e10922bec57d0f4a15dc3d442898bf60a220d4cbdf16f206a45f8457d8af2160440545658efe15e43b14295852a0a7c3d543bd823a0ef229dc4190c3914e629186348a6b0e1449c44ef89de20ec276884281a3034433786fb084909967e58264816708947fa8472802f005c00680b28a5f06fc5cb4529976e2ec41e38bb48a17118c67345058ce20342090c39902420f6a274c5c90b861082270cca90039136e05081ed1c7909066628cb1048112ee6628cb1026632fc309428f8af20a8439e41f781d60a3a0f8c1f103ee0b1213ac27504e22ff225ccbcb04e62efa25bc0850102009a25ac2c707590b061ba8d5d17c50226099808902690ade6348c9104e63032131c2c1056e000c1318598895b158c2fb85d6802b00543f844ab802a3daa253c0150c59127e00a879a891700542c24123802a048a243c0151a7d047e00a811e88ff00547874477802a1e62239c015188d11b600a8f6488cf00546cb43af802a0eba22dc0151ced115600a8f0c88a700547074451802a2aca141c0150505112e00a8e0c888f00547374443802a3b4221ec0151d7d049600a8124886b0054681442b802a398a1efc01507bd10a600a8d48884300542254027802a))))) (q (q (q (ReplayFast.packedGroup 6 0x28f41f48a348c8b29941f48a5c8c670e0451445ef87d2109a2f4c38114c9179614e87128b6b0e442068dee8b43223c1bf88aa8a8710a4162447f852620aa1b7c2a10ca638f2124c249044509b6313836f0dea2a8423f400b84da002a29ec2d11949130624d85da831b063403f868c8973132435144938b422522244c4570db111b6812801c838f13947bd41bb862a0ee201ac5710c0d00165448a37006a225400281c708da06ea0e3c1c708db0b4454741c78e2a0bac7a08f8b0ae21ae40718819058e1a5452f8ecd14fd062681282ec800b28dc01a8895083a001475085230a7206240dd82cd038e282c08a82970b961cfc02d80bd03c60994546846d11aa0a9477b893488db13042a18e66838f19f409a85e5198a1a1c35c86f90ea20bb430985ef0bd2109a0c4c41d0a72148c750860905be076c13f82250a4e0b1c05c818909ee1bcc17682eb059a11b425c81c7095e0a7c47241c793c60a9446241898dde0e043334005912a16d4304803505be28dc10481c7059a14f43208e9b016e124c17a852508da045439f821d17fe30bc5e6805709120624002446d943a3cd4257846d135d14f650583ed822a1bfc2dd8e34838f22547a8871505d613942b886b90d7e331435a8a8b06b610847a0813514be038c1d38099038d00d65448a370c96225401a86e10377329449a4035912a00d416582d1059e0b344ce89670376050c38141bb822a1cfc30482c71dd2019c796403583ce1c547a882eb0ae2139435c8cc519623e2c7a0813501c602640dd8645006a14f417586b9198a04d404c8f4101c63d4427287150ae217741f6840d14e618cc1be837687db0bac34a86bf0d6a1adc3a98f510e2a115c4c68a9f1006276420a8eab0c4215d41f685150a261bac362469599a61cc420a89e48c8b14f413b89cf14be334c49f8a7e8377079c7c58f5109ca0bac35c8cb11e82038c38487150ae20b1c6fd8cc5026a02647ca809b0d7a1a5435b84570a66376c327822b02a619dc26a84f50e3619143198a0b11aa032414c81ba806b00d4376470994be1c245468ccf0dfa29fa384cf3904ed1c162b085150a261b6636c8d828e072564257899a8de71ae4658853c8ddf270c2578a6e8c97192c51b46ed948229c2325c64b0dc30b3c4c2464b912a192c38a8f511e820bac2b884e501c61ae435f8cc50d6a04d404c8a8b06b60e9c0e3c1c714fd192e3258f8d14bd09ee0a2827a89db13b421246cb8d361b1217dc2fb0849114e22984248b43251c2d089188cbf197c36541b9822a06e233ec0a3014224a22c1c5830e6a19f236dc4f50db31c7436546d384ca3a6a216c2c70405008e011842c8113008c04446cf80463c8a0a2c0230289191e01186468017008c00546438046190a365c0230db11b1601186ec8d1f008c382467d80461b6a335c0230e051936011864c8ca312c47a6464b93323b744bc463585be140416381db1d721b3468982ff015e053c73980b28ad70d0424c8f20806b008c1c0897914e21f441678d27082a261c7a886b708ae1d4c310861f0a2a144c01a8561195909fe0ed82df0c12107475085390a46149c1628cdd0ad609fc2eb463394822a3a316c6f90e02409458145eb8992317a2f4c38114bd17964a38f5914dd16d65458ecb126915361be84468a7b2a3466489ce8a6f360c2da8582890b121430944ed90321be2047c08f0589011616f81150986065c14581510089112626484490c0912d61688cab1bf910ae2158d2685df333c36585de85d3053c112416f8d6e1bdc3a282e91f82108a0b6c16d02de0bba23bc42b1c210cae18a900685ef0c34726416b86223932011c7f302d6008c1f387eb0ede179417b811d0722008c3df87ad0d120a6c16686b91de233143e5813301c63ffa17bc7f302d617a4011c0230ff50bd624c832a82d7008c3fd87f305ee0bd46cf85e50fe612d43df84770fce05ac3d6868905360b3435c86bf1be617c47958cc519621ad42728571013204cc21380e306fa3ea43e5900718fe0c4c18a834d069e0dec276416b8bca173409383db0fcd008e29e87ff00461f9c17185371a6216e478885ad072e04843df854d19a6349c3ca87a105060a5407a816b1e2d09d613786f104e914de2f580230a9a1fcc17b82f5096a367c36b85370cfa1bdc3a2861319d23dcc3d745eb896a15342dd80230fe60bdc17a8d9f0dae14dc33e86f70e8a045437f86131c6a33a46938796896b17ac3f940238fe60bdc17a853b096a18b401184130dae18c633e86f70e8a04d47d484248047008c3bb44b58fe617ac3f982f705ea1b5c25a867d0dee1d140718135084a184c30a809906fa15c42728df08c5b1fcc17b82f50fa6104c36b84b50dee1d1407184250c2615c41dc830f04ee1f6c1c287688a9b18b435f86b50d7232c466286b70fe60bdc17a861302661b5c209854d0fce1fdc3b783a706b518b635b87f305ee0bd429d86d70bd7104c3f540238fe60e0401145e987d21f9a2f2c53d0ffd17862b88ebc8a7b1efc3f982f705ea395c29e432b99f60cac035873e8b6716f42d980208b7f078409144b585ee0bd425a429785ba171431a4253845a0a5c12943db872210741ed459b8b9a14e229dc1170a7516062f086128afb19040234417882e04122a1c0830a8601fc009457b883604940a0411f898e181408f8d288acb1cfc23a806b012a) (q (ReplayFast.packedGroup 6 0x33147468a5d0d0e299a215c43f0856189c30e83e90dda38b437c461d952e2a6c2f7c385148110ae21f842b00aa133c30e848708d617bc37c8701198a196c7468a650d1227fa2f7c0b9084e199c322443f885601542f786710dda1bec380866f0cb619cc1c2843e8ce3122c31386710ce60e141758a41059a284a339ce11153119c635c8cc519623ebc0994627950e11dc54145ef80aa0b1c0ed84cf0ce602fc05e81c9195e3f1c0fe442b80aa0b1c2f7862708561be43808cc50cb604cc07181170ce208c416d86ac8ce32ab4175442b885619c437683e905d60b4454d46ed86b63aac54c442b950e260c2158a828ce31ae437683850ce11bb635c8cb1199e2ae4343c4150e6119c6662813319621e0a313c055090e189c380865b05d618ae16682cf12c5189e02a85ef090e189c315835b152e1a24507462780aa17bc35c8cc5026a026416386411d3602dc2e484de8bdf01542458625155a0bac02a86250bde18f47b386b9198a04cc071852d0302045c79c85b30042181424783dc8c4b015424ac4cf085b0abc33685b91e22045c1ee811b092a03042148d7d011a10b22f7c6250bde189c37c8cc51d1a11ac53189770672299a313c62705d60b4416787630dda0fa44d346278d72331474686268bdf189402a84870bde1be43808cc50cb63a3433886891a4e2582338cd2712fd17be02a84870c4a17bc315842706b60e041798689140918ae17582cd059e25941f4896c8bdf189435c8cc51d1a11ac52e85ef14c9189602a848b0c4a2ab468f8055091618945568f8b0c4f1a1c533462580aa0b1c26782af1a9619b42dc8f110eea0c9c24a84291afa080a30ec2df03b60b1c30484cf0ce639cc05f80bd05060724103443f85be044408b8d31050602e407a862b02610d8e2bb871482e706041bd405580aa21ec02a83630e82226c42f8173072215e430e8df50b5a21b416885cd11390d8e02a885f02e60e4472f877d10da0ef41668293110e3cac1af8df282e7015442f8cd3112501561b1817300aa10fc51e8cc9077a1d3c3128a28887f0ef451484551dba28fc3bc8a3a86c705cc02a8cd3146905ce4dc805580aa05cc1b1843f095e0ef42f4443f895e1e021b1c05502e60e141c089c113aa274c280843f0d720d8c66289cd026a0264313443f82e60e144e9805513aa1a244d58247087e143670889d686c738b435c417380aa0d8c28681730ce21e1466483bd0e9e18945334671953611541de8a6482e719c43c28173150d1e1620a8e991ddd19c65428a9b0ce20ec20b9c3b107d205ca286c36300aa143408e8785199215e41de874f0c3a18944ff478594220ef416682931de22992286c41b0a1a1e043c285cd1a56246c32085490a9630e23c2ccd30af21874504478199a62a121b1c3631482275a1b1c05513aa00944e683bd023a27044d580a3059a0a6c7954025999e0fa4012405586c61e141c0838506fa1e1c1c8853b0f020b443ae80550b591e061c2837d0dd61e0454c478799a6297454187790a022a1c16886930eba143c5278181022e16741ee872d0b5a38fc192839706e20c2c010478587020e141be89d313821de43c089d7139a10543988e108f03140420d83911eb60c2420686d91c820c1a1decfef1f9240021b1c36314820ef41c88e5f0a76284c166861d052615c47788fef14cd0ef61de8cd3150d0ef62dc84cf0ef23c4405c850f19a62a0c76e8c9b1966297404c84e5022e16b41ee8e3f0e5a3dec196837686c71e041b186f9084a10544eb85b9099e3c44693895705d6087416683bd13550d8e6628cb11d1a04cc4e086130ae23fbc4e687830dee1d4c309857106c6275c20a82d10c3e167439943638b721de478889d30a1e0d8a3c1cfaf084d1e0635c86bf198a32c435a8e8d0266109c4e086130ae20e9c7f789cc8eff0e4472f477d99a6224c1c88e5f10da0eec35f86b50a7610943bdc4151139166e20c859a8d8b02bc34a45bd9d2616f4362443f89f2045c20d85cd1236377c14682b3087d1de631b82f88eef190461e477582720f72003c415000d1bce22a8a2a800f109437980068ee3292466989be8ed31da4452460b815e3d74305476f86220d123b5c3b110b51da666988688ecf0ac46d647658b7218f23b1ca6d14923e344ca46958d2a02b4009475f91320dfc443475982a200840b48ec489bf3a146be84de8ce718240ed867288ff1d6423f88288eb30a7c14c88588e0f154c3db44df83be080a1a9c4df06a50bce1c282f2887f0afc21f820285231c1c1484125840608040ee816902ce008409284290af60e5c71d4755870a0e0451744f985c613e427f837b07be1d462a28f108e93146c271451191321444427473d91260fa444d473b90ea0fa44374735874604c2399c6030c02131c31e472f915e0fa4452472d87f236d2395c8af199e2292390c4e300411c4e15f8ec28e1f05a47538c50852308c414844fb8a0613ec01046958d2a004a385c2310b9e0052282c505084d11ae1c2838114c5119618b8dc308ca11ac74047098bee099a12ac00304a91c0e2a882028deb0b44379c2d712bd1bbe1bc81fc8ddb109c1ad838114f51bae1c08a6688bf0b7c22f46e1864e0d042fd83dc8db339740c046c587220c1c2d9831317491a5621487388d0f105403d8425070a298a33ec41b017a0a0c1cc8dd28ca728f436e89f28c97) (ReplayFast.packedGroup 6 0x33ba14cc0290102024402a411b82220b1c698869505763302048c1171c7e1cb42808111024a0e1c08d837701221a52092c2c702ce02bc07a86ee810305640148031057201540158117083614b40c0831f0c7e0ccc1ec83970216173c27d85cf0a5a06040888081027a019c196410b8b3a33642e9810b0e5e0adc39d879105320a6c1be8831010e0492040c117048e0c947eb808100e50cce0ac8055005200ac01882b90a5a060418f863f0b3a1264193832d0a0613ec67382350b8e042c15b873b05320a6c6ea8830865b04441638325027a0abc6a7842902d2344c01043259a621a540578766863f1d947b685b28217042c64788a50aee22ba15cc11700aa044416385ad07ba0e5c2968181064a046c27d802102d20c2c6a786c51ef506c62d68397022e0f7431e86010c0a163424780210a5a0602018c0550052133c01881df09f206c410b837a83bf077c27b4217870e0b1c0b4830b097e353c0308348836313e408b872d1c7e046c1c38377012302b4060403180aa00a424a82e3022e04441638f710b86172427d8641063e077c10181ff015a095439a4029822e0154088841b005203e4018845f001e1cd2018c117083600a41c883d91ad2015403280f90062024431d862700e219842204091805200c408b841b1ad216740ac875f057100c602a861d099e045c20d8d6907220f6424c8065058e0abc3208d4b09be02da014c11700aa044420d82c7012200a401881db1d720b7c22f8d311a2603d44f3814f0b2613e466e8f871bf61cdc7eb83dc81ab0b1c74a407980aa04442678f11055e352c28f8078806300a4048815900aa03541be8ee5042e00c42ce8791113a013e304801589f20052018c37d0a66045c74d85ad07ba0e5c19a832d06660c94038815106a632445c48bd918ea322c6068c8d009e1164018847b036219a21a9ca410e5d085e014805501aa0df40488159186e15442a582170b3a005415cc79111390ade39784e1149d005616384cf05c6170c2e482af13ce353415f81690029085e788863a81ab00a4048811702b2015406a8ee5042e0adc2ce873d18d2042c45782a510650ade1ee8071051a1cf415b88750bc621da10bc055058e182426780b71d360abc232840f0a360d4c1bd83d3097e0d0206ac0290122015461b80d50c75049624c848d068d035608882c7099e0b8c27c82af1a96119472080790b86035421884bf042e1d6206ac5c30c460b1c1bd801503be1c4c0fe84e30e5202540e4407989f20b8c20d82c71e22146c0924029812205641c482b90ebe015408b81110836117c07a802902b20efc3208bbb17ae03540428b87009e199403c42b981220564320875f19020ae4296872f0a22321a15cc75f022e015424386f1197a1cea048c11700aa044420d849b00aa10b4215848b02b22ab415c837d012211242638fe1093a15c42ce8613170232c41e8883281230df402a82c70aa21a5c1d78d4d02d212742d981df09c6024438142b980aa122c2158aad085a0ae42aec7191fc10f463ab86b9149e198c43b42b980aa045c216842b081e3d9c16382b907ba1ccc19285710b1a0544010861303be1d3c5d482028573131c08b811108360b1c2fb8e0b057234c46a584650e1e1b841a085b300260f44306809508150ae62fb82b914961c246e18216893b0154772848b1ece045c0ac83dd0e6638fc19285710b1a054401081df09c6143c4f0887710660a646fa442d80aa045c088841b085a126e0ed82df08be34c407a8bab0f8910b61c48055085605643af852d085a321c288889c885b015431e842b9ece18243bc85b9099e103c788842d052a149433e80f51e71056602a842b005605620b9c62302e5056602a842b02b20e44163841b0aba076c75c82df1a26053c112822113ce0f5e0a8849b093a0f5a2aec42b02b2177c298c055072203e408b85ad08ea189c038861d0c7611041188e96888312642e98ab508820ee4298832f065a157230ec3910b5a045c23a849902220b1c26784f90b860abc0358d4f085215940b48749004105662158159066f0154015c40d0722106c36c839101f2045c2d68cfd0e4a00ac23a431f899e3a6c05b866d055e0cda0acc5df0856187402a846b05be0e246ba8e7308360e441cf81e70c82045c2d68d3108ea117c05f84990c4e059c18880851b8e2f8c639831f02b118762ef861d0c7e11ac7924627810e399230ec4cf0bbe015416386411d3602dc2e482af1a96137a2efc42b00aa019607c8065022e11d42c2c33102610fc61f885de887f0e9c38a442b80aa10ac21f82df03b60b1c6898eb9029e088431a822513ce054424e849b0ee910fe215853303ce189c2c2864505d6191421f83550d72331430e81328c8b0b44167898a8c3b1afc35a86b9196218747d78eab06c62a6a2c2c627085601542678487017218ac17584f90d6e1ae46628cb1026a04cc04c8f950b0a3ebc66786f11312284446d817917ed161635089831412234c0bc85851efe084a313c42b00aa122c3bc8aad05d61de42458aad087e14041aa853303ce1ae435f8cc519621ad409a813301323e5430e87830d72331409a80990d6e1d4c2458aad087e0df43138a4f0b3a045c71f872d06ed189e4c58a1311ba1cc414c8179083e3e9c601461d8d7232c435b87530fca2a1c4c186130c2a10543108a4f08ae1c1221fc2eb0d72))) (q (ReplayFast.packedGroup 6 0x1ae466286b70ea60b3c20a8621149e1db428a856119d2160a0abc15707e7349c35c8cc51c7a24120abc15707ba349c35c8cc51c7a24e21eec2770c6e3cf20abc1570c7a349c35c8cc507ba38f44a843dd9a4e1adc3a982cf149e1674752415782ae329c49e415787ba00140ab8415059e349c69086b70d720e043a98cc51b96293c2ce82bd07bf38f44894157859e349c35b86bf0ea61ad46e58a4f175a167415e8ca7122e193c2c7815718be17ac34543dd8836045c69386b70ea6293c2ce8d69082a0b3c6978d270d7233146538133087e24ca1ebc5e10e290e5e2e585c500b60e5a1dac40d07690f465b887b6875f35f42178ce0874b0b742dd810f1e150e5e1ba8c7f062612da1c1c69f0e990c1e183855e86ff02dc78885fb0c810dee16482c486db10ec1b6859886ef175455a849908e908de11b80f11bd10d961ba8377062a0d3c009435785a20e0a1a9c49106890d2e16e85fe868303bc07a801284f308b40728575049615fc34c827903ae05120a4c68513d5051e0a381490ced059e0b3801286733ea41ab8df6837b0b3c3314103815206f4759400b8016040a028c0510a520e945e283c91851099e31b8e9a82d308c40b482c704cd02ae2dd8f110156125c11882dd0c1214aa18fc88f1c7a24ba18cc1e100250ab61188266852339a441f426b88723a12133ccb1198a09aa0b4c15d0c120b1c77481dd05ba08c4308816902ce09940918f1105221cfa127c1e1063d084616381db06323eb20c5c2bf056a099a0adc2ad049d00060c5815b00022f042df8210866f39a441c4333933e167c4fd432d88262a3a0b7c2d1082a178c21e816f0d721d4c6588581149d0c9e695859b0c8107b627881ec824f049c1a542ab882a28fa0f6c691055607b2192c5211fe10c7e16c8d4286170c3c1dc42fb8bea1b720f6ce69015207b217ccd25108d03ee2c880fb1ff10bce0518e788577028c0548846856f18cc43d429985e6168212dc46b0ebd095612d8254807303dc0dd402f805e00e2031c1bf00c509c60038004849317e428540b385be02ca113c6eb1139085e7348924840f26046b088fc84070bec69284f307e60d920fdc87b1452389449041df910e13cc41e41258832246c2e68124836b129c37c40658e0e01920d6c1ad184906c62d88542835f118c1a241ab8a5a3a1411341a793a6066e6698a82824b0874146411b87ee35ca048c2bf01c210a200fc4191235004600f80110cda15ea033cf15040501964d08c168083010423740558d8e01540d781b517b9017e02f81b5034e302202fcc5d0356300202ac6c917dd013e034805f039d00ae1858340805333d46a983dc804b101c0fd82c4802b13244074007802a01540158025002a0e440038055058e106c01481db1d720b7c689814f02360f5c66e4029805200542988024805301540328014804b00a443d8015066e06c200ac015005221ea00ac04f004a140400a802900aa18d40488067147a28fc4f9864b1ca1019e1638231024e0b6c1238fe900ce066c0ae8d4e812301540278025000e077c26782e307be18d42808216809f00a43198025002a001c02a82c7009e0494048841509d9013e0148299004a001c02a804f1d350096014887b0362009402a81db058e044409e8167040d06c60148159000e3c92012c02910f600a40ac80550222001c0148015058e192c2138b5d0dee1d4c01280910ca63ba416d824700ce0abc2144025800e00a408b80150c962f6469586f1181a31a413889f5004a27ea048ca49004a296a00ac01500aa01e616f8111027a34c407a80850f89005602a8007002a00a417c8079091602442ce82bb188501e6014887b00aa00a42158298802b015400a84950a5a060418f81b0802b00a43128015109a2204442887906fe0ce200ac0290c4a09245338edd14b1001e02a8007056e3ae400a863b083214e40b98078802b01540328014856f190400a853b0c7901e60ed8079038900560038055056e18d400a863b000e076c02a82b71d720b1c6228f67029e0c944f382df04490c962a88e4102a10ade00a863c827b106c08b845e802b001c0ed80550832005475c8539038a05cc03cc4f913cd00563208055000e1b7c7b3829502d2076c163842b0a0607fa003c02910f6015400a80f900520b1c03c863b0b6a163c3198dfb0e661674003407980aa005430e813c802b0adc31d813d00aa005428084cf0122085c0b94015827a0adc61b8055002a01e215bc055027a18dc15b80291dca328c048859d057625c45a98a3e8577001c20f8a3512e228fc16b861f05731d5c373875a800f001c51f42b7805221ec09e863700520a6651f82498c6610542298a2882b30e1451d413d8c82015424a863c824b1064719411b83b60b1c36681ff13ce155c00b81670491042e1fc8ee2810303e48004071859a0b3c42540318b120542014c03100aa076c16381170222106c22f8167040e00a2018c0290102140401880550056045c20d81590532049415c83871dca01c41ec83f9080a101c1cb837102160c2c15b407182220b1c24c8071064e046c09e82af1fd210a44d142b9824a00c431d42b785b61c2a092c29900520204018805509162ab42ae8501022e044420d85fb024a0f641fc8405070e0d1c1bb80ad0745049628081250222045c1638327023610a4009813d1a9e02b41a782550b0a) (q (ReplayFast.packedGroup 6 0x1a9c3de89f3119a168c2f2820b045e02ec044403181f2057476480d51f322dcc018433387ba07ec0028a3d0d76104c21186f91962333c51a42758102002413a81fb066600120cfc231022a0af43e38e970e7e024c0cf819101810cce43d8413147612ac4904275801202040fd800507ba28f41f3841310f6392449041fb84ea133c08b8111000e107430482af066615945b581fa866728f451a887b19a2248213ac487022e001c3bc85b904ea21ac4888ecb13f109ae25f8efe82d310741718609016e3a6c0b4826a838f04d430a8099038d03ce72489328103002407980808357104c1f38e490355020643d808106be28fa040c08110f5082e35386a1053a15b4105844a810328fc16b8081000e09c41c7859d057a0cca1c7c1451046294435d837d0702111c518414587ce05121b0c9fb12220fa47244081882a0d844908a3d000a391472482b707d2020451a4373975a224a1b1c3e31c9103ce00480f3147e0d7c43d40f3801228fc00480f3000a0d8c0a5887b05ae10544f985a91b9611545288757057228a41be8cb1090a28d21b1c87b06c3105449081d51c92391426d83e3056e139437e8a3481e721ec00382d7082a07ec49085b501e628d42b882b92006187a119c13904650d7e19d8a3a86b710247a5433d870e111a17dc4570db50ab6163823485170a6c17d41ab8bba124c2d1891c82d32dac1a681aa81db0ea47a8835f1a4100ce0ee8738801300cc4ab80090066213a004c033001226240768271055a0f9c20984230df21c0432d836b0d1232c430985710c2a13946628169026604d445d80e301322e0a076c0ed11ea38f46528cc50c561be4243828a81db03b419e43439c7a23ea156c3e7058e3a8c37b86f90e021d4c32d836706d61a2445f896f02ba0ab219ec16f11f900ce019885f006600244ea83f31a4e09c435f83e706e50a2e5b48004848732541d441458b3e208a083c4151279035e4228ab1111d00ce0048243059e00cc1388007020d00ce16782eb0e2a1ae435f857119621ad444d816f06c615cc5b48005022e0a2c39f848701720b3c17586b9198a1adc38a8f5108ae15c47a0813501c600cc19e883f10de0754275809d11c219dc06b8144867b0e4439281de859718ec805410788260bac38a8d2f1a421ae42b883e7114e041c76d888e85171cac17c80f907221c944484243859e0024121827108261c546918d2f0ae20e041f383e314ca3b6c5424243859e002417586b9198a090c1b1828b1c7a24ca145c2cf05d61afc35a86b9198a090c5b48005022e1c542b880f90772189c6d58f98848738f449d422b9c7a2512103ce3d12a5055e2098e4481db19146524009801203b410382710826055c424888d059e34bc21b885d07c60df4223886082af104c1c2815708ee348c67c895d05960b3427289550b76045437f83a505161cfc14682b3057e01a419e4207801203b410388370c722122103c00901da081c76588ee840f0b3c5bd890481db03b40a5820700e20bac31486b8840f09c42098385037b33e421284e51a361be20dcc2cd0741055e209815681db03b40de81b9040e20d40388b7a840f03b40dc81bd070a081c00284131a4612ac16688f0840f121c08b85b90dc609d4287853f11e106f607682cf16f606f40028413074220f20dec487022e16e413a891482af0e1421b40ed81da11dc47e8ecb10ad03b616782eb0d6e1afc3a986b506862dec2108715108e24c47a0838506b60e9c6918945077a0012055c2d106c229041f1838102ad0026004895701da052c055885300e20f741158856815703b40a5800704e202ac1ee896b059a104c7c58d2f1a421c547a8897d07c60df42b884e51eb62642055c413058e02ac4d2863d12d608d46e582b9132102ae55680ab08263e2c6978d210e2a3d444c083e306fa15c42728f5b1329052e16382db04620af47a38611029503b6076885311f2329416882cd134a06e44b540ed909e0f740768005082606f410388fd1c9239fc1f184e50dfa26520dec2d1015503b62458aad0156329447e40ab8e2a38442b886b70ea6400c5274009801209c4055885f08260b3c0768d230e2a3d44697837d070215c427283e3138e3d6c4ee40ed8bba03b413b84ff08260b3c69187151a5e0df41c0857107c627047ad89cc81db104c0f382cf1a461c547a88d2f06fa0e042b884e507c6055c4ef8f5b139502ae00482cf01da0e3c12180ab10e606f40ae864e837b0b1c417894b0d7206f2121c2c7000e09c4456863d046a22841f18360846b163c1218b7f0c0e180411a9028871f03b4004827108260b3c1ee838f07f2179c45243f9858e09c420982cf1f36163c5bf815d10ee20cc6ff86b91a42041c1be844711210e3e167822b84e21c545d385712005055e20982eb0e2a3d440ab86b681db0024076827082af1d4c0ab40ed858e079c69386b9198a0b3c2098d2f07c61c547a884571a460e0435f86b71e82376c09a822b013e026c33b81d709ea1c6c38f869d0cea1ac41c780ec82af115c5d386210b4a14da004c15710be055c004889887ef104c1758d2f0d6e0f8c3a988a51b9621ba004c3dd059e177417586b70d721afc3a98cc519621ad41fb8761108e1c547a88f41026a3aac20a8621149e290422b8033074e145428985611f5200221fbc2cf1ea213ac38a845705d6177444e86bf0d6a) (ReplayFast.packedGroup 6 0x18ec00281990996010402680510c7600140cc87c5064a04c40898cfb065a000c06d842480a3045c0bc8110800718ec020804d016a0b7c0e88ed5039e000c12e8257031e08642338b8d0b120d7a020c16b00f201041ee8041009a05ac05a80510c0e131c0d04051808201340b58079073a02d416f863d00a203bc07a81290506117c1d284011d4e025c1a080550a92194202ac63d05be180c1c7831706920d142a583291e99014616f87c50262062c0364041809a05ac03c839d0b1a161c039812d00823734028800500aa131c3a1833f04b606aa02ac32d000a1814260856b00aa0df4139842480a305ac039812f0b1a37341ce804d008204b403c80050b0e177431e85f70bfa053c02880d5044e0adc16883c507ed01461be833500a2085a039c16b0b0e163416f80df01de03d4094825f04b20a0c22f8d7b0806008416281e106820ca403940df82d61634026839d00f2103c16f87c50262098c09d80df035a06d206ac21707c603520d6c2df04ba095c0b88d7b1b6505ae0b58206834314240df416b8c7601342b8816b0222068407c812f04c20f7c1fd8ba105150686026816b022218ec002819905be06b40f983fb0b2216241198171029e0de411481a1172e070c40b855483431cdc0988347022612cc0d041ad809a05ac088863b000a066419682df06fa10941b883610b2216241198171029e0de4112416b8c76013407a820d000a0cb40d681f307f60214006816a835b18ec1be842506e20d8418881ac841b045c14841f3800a32041138367056d06fe12d8389190a07cc277404d809a0b7c180820d071a3e1c0c6812d025e09a46e781bf0c0e180c31e818b0442087c2908da3050506362308f87041a0b7c31e868d031a132473581d107de09540f0834087df18f416f81310f8a0a8c72a854b1f250e360268301041a0e341eec12f04d200fc1d2438d809a0e74180820d000a0e341ee83e3074a234c753826901de0e9439983ef1fc20fe405943ef8c7a17ec1c381b70e6e3e4a1eec38d009a0c04106832d08461be466283a51d8209a21d2c1710d160e3c301438d860203d420482df02621f1403642738df2331437b875307ba38f445c8dcb1161058e26681d102c60b7c001825d1a1a09841394301809a163c2b88079000a0c041a9c3e3063222944c3887c863328d4181ca870a7a24ca180c0790ae20cb41fe41b586f201b2026c301009a3e1c0888edb01e50446088813c809b0c0403c832d06323ddc07c804d046601fc0da842506fa0d4a03fcf770546004c03f8e64836b06d41d3404d81f20cb40068083062a013404c8303084a0df417b431980f20cb42b883fb07f90c06180820780f20c64079c32d000a18ec1fd80f30846323c37b86f90ea633142bb8206863303e41f74207840e372c508430186320df41808f7701f20e941a9c3091ffe19741ff8aa11c9a04b4042845e86030c641be857100f2001419683fb01e6108c1c686f90c1e0c0466284e51de60dd218cc429074a03e47bb8005065a0dc431d82df06123ffc1ff81ad08be0a0c0898318835b108404281ad0e6e0d4a1b8c37108490e967bb83a5027910a631d8079084f0fec6214421801a02140d081ac8523021409842178826109437c8cc5042e0a421d5ca331b9627c2148c2911111085e20984250dee1be43808753198a196c1d58dcb11c637fc10b420d8836045c088845f01ea083413443678826107c7278366883f0e04724892687bf001420983fb08461bdc37c870106e20d7c3a98cc50cb60e0420f8dcb07bd0d86380865b0df2331437b875308260d7c20f8dcb075629041b0441f840e0dac10bc21714650d7e37c8cc50dee1d4c209833706ce0d7c44843679b960d9c43a43ab9d1a28021b8c7010cb61be466286f70ea60f7471e837081e703cc451886f1ca222921c6cbad071a0eaa1fdc005118e1aec1f383e305a2229c652894285170a2c4638a410d750f161c08ca5124d0cde19b887886e322cc4588689116d0a2e21386f9198a1bdc3a9828b1c7a20c441986dd10550a2e45988b911620a2c45b41998baa096c1c48c89033233c463b83c5190109ce16281e1054604c20ccc5d51912302c6308273033106ae5eb8c8907923202039c12f00e60d020ccca110b3e06ac43b4073833201ca02dc40d174a0fec1b8839300b50cb620a832c846708cc14143bd8b1a0ef414a80b6883332045eb83c718ed102615f82b52021101e260860487f3360430043bd8b1a161c2fb83bc85570aac068887c87e72db418c82bf20210c6618c8b6c87bb20ac6e58832877b0a5478843a9843a3dbc7a24219817e02f416f81d1039e08640b1849e840f081c457406f80de02021d3c1e10e710e961c89008873f2a641c2889c871f10cc21785da86bf211c3978e471cd108ae11588a4866712ec37c429d8992181a13ac93b07d224ca117c88f05de2222105c0071eb220e20fdc2ef145506f65bd883c833f2234514417981ea04c2018c38108a50026018800912e100c60188009137105761c289d281ab2f8c63e8c5b18f62ee423c803681030bd46b18f10806309d40048081006221ec0fd8005082605640de40bb87c628d2044c6f9175900c6004808103f6001413a82c707ba067c378833300620f9c51e403185c610740188a3d011221ac4168179053a300a044c39f0826108c37c8cc50dee)))) (q (q (ReplayFast.packedGroup 6 0x1de026825b0826109437c8cc5066e04d452082bb112101362098077013a002c08a8237014e02cc061804d01a228ec29e853514810346255833b0bde23ca026c45f07fe013451d853d05a214d4690404d881a0e1402640c3873e391449e40b3913a226443d82d10379029e07b8290813b21b450784ab122901de2098077013a029c1cf851d02b1029e72284250e02196c1dd8920813b01dc209809d084a0e7c28e887a813b1bdc38087530cb6372c1dd888480ef000c06882d50b52294402ac15d10bd00960958ffe803f0e0452e400b818628d402a80c301660094069800b126600246538ef70542264a005c4cf01720efc004883f0ee6228c42882a1059e349c0ea8f2b1e821adc053809d01ca1a8410a820f0a1e3c4400f859d10de01dc0bf800a804b0154059800301a6009426740d380aa030c002893301a6329c4c140d390a2349c35f86b506e501560618a35018602cc0018055099e037c44989331dee27341508a8480ab030c00180050826034c02a80db120e13144a140db8826016472440558006218402a88a301b63a8a069c0c301660fb475080d301de245c0dc894081df329425582cd142d034e750883f10de1b4445040c38166000c06184cf01de034c07980f9004a28f207cc4cf0006037c51e40ef818602cc267800301de002401283b1198a1ae40798d27131103d6693885481e70ec466286f907d203e2077c0c3022e02cc267800301be03bc07983b1198a1be407a893b04ea03e61f881f681eb0ec466286b907760dbc0928a1081e7000c079859b120a329416689aa81e702e4001815d193a000c48240ef822e03541d88cc50d720eec17682a1024a21d206fc2c901bd038637c8701198a196c1768d2705420d0a012c2e30b721de437182c90b5a086c1b680250abe1bfa06fc2e307da1b7c2dc821b004a16b206dc2a11441030e06d800508262eb437c8cc50762030a06dc0db0166000c002841307c62eb437c8cc50762392406f82ef1219037e004800307da3a8447f81b91215036e0018895175a1be4662876b112a2eb437c8cc501b60ec400440db912a2eb4380865b0df2331420980b300060ec47b9885907da0bbc43340b381b602cc51a40db81660c0c44980b38166334c069c0031371030e001800510b60d8c48040b3816600240758bf500120ec466286b91a4e262a059c0d301b6000c05980d1198a1ae437c8bad000a037c49e80c306de23740938a9a81bf2eb4002877b0846030c39781271065034e06980db85a22fe4168800301aa329448240d58006217a069c0030166331435c80d10776284a068c00313ad02ce1d888691c7a243a041c43b050d000e11f8003001101fe2a6842480f320e4746891e80eb096c21240738c6e38ca036c2d11a5d018e3658e5680b30f8c1f38a8480ab00141f388a680a32f8c37481e9116d01361998424807f08c408c824f068100be01788b680070b7c001803f07da010402680bd017e0d04134818b00a2373c30186070b6e188c297822080a300fc0018059009b01041f682df0e7e044c094826903162db47c88225043e14940e081a90c0501062c383bc807f000c0288f750006014403080bd068200fc08b8040807f000c0288061017a0d0401b803f1e6e020c79a82a3050601fc6d08ce70bae062c293403f8006014403080bd068200dc01f8f351b9a09a41bc85630a4e175a01fc00300a2018405e8341006e08c408a8d550b8a087405b8641007e3ddc1d1403f800a08c420980b9010a0e8c6ad80e1007e09a42b88593049211a42ac837d129e109201fc41300ea373c40f8dab1ef615641be84250df21bec662866f009a034401f4051800600dc02a80511e6a016439f812900c601b40398641016e0a542c485691f0e062c3928a73054602d404b4073864a3d8c0e284ad031501b602c873f0252044c01b805500a23cd416f8ce71f0e09a40c582a3038a190405b8d6300da19ec10f406d868a0d1c6e18369074d018e00180590e7e04a4028803700aa3cd416f828500da062c2b182950445016605e80bf06821f1202ac231022a046439f87c5017a0d02026c04d063e01547ac884480ab028c067404d8826013419b8e8d03f501361528b74807f209c7ac822e806f10742748e9a805f38f44184003800608c411f81151aaa065c15e859d1f0209bc16f802f00ea04bc7f982b5009a177470f839d000a0cb401b82691b5600fc6e78dcd1e42181c226837d0d2e18f421280b3044a14cc1c386f70df2034c07080b90ea61b946628cb1071601541f182ab0f2208aa02ac3cd079e016408086790e2e1aac02a850505f2224202ac61b149e120c15384a518c500de00182311f0200bc026839d022a355470f8cf10bba04bc0cb82bd0ae217dc03185f9006e0d4c002403798d231e45f68c8b177a11f401b404d84623e0409781151aaa065c15e804d04d200fc6e681111b1101360978231022a35540cb82bd1b2201061488110805f000c11881151f0200bc70f839d000a04c4071867f175a0c641b9402f800608c408a8d55032e3e0415e863b00a204c42e88d9101f203d421983fb02e231a45c48bd9191e00bc5f640038082021c0208003031a01047c38111000a013416f863b0baa03cc0cc80f91f322054119818b02ca0ba2001c0410006163c0b140038c76014400180f9084d000e020804d00a2) (q (ReplayFast.packedGroup 6 0x12ea029c37d088e096a028d02518d101361c08e42805f056c0f5402d89ae146434d8726804b039c5d64011821e08da007c59d02ee1362005c025009a0b8c20e86090016000c00784cf022e04741c883d900220f6c03585b10182024c1bd400f804a0024007804d0016000c0028413059200bc12d82b7005a19b402f8051098a035c42a402d801e00bc15b825b06fa013400280b500163dd439f811501de031c016402f801e013400280030592104c01280090016014c017866d00be109402d86f9198a32c47468e3d199224ba02fc15704cd00be026800500a6003c20980b5004a0024171841d00163dd439f81151e5e109437c8cc501de016c0638b7d171a0f9c0328553039e00ba02dc413084a1c0432d86f9198a034c19b8d2705e604d2029c0030592003c05a8025009a0b8c30483890a1230d46188c3d172a13bc02980b90cda016c02f8623010630ec08a83c9178d017e1bf8c3280b7028c64e892c80a73dd406340518bd20f9c20f402d81aa131450882cd048500960268051004a002c05e802d010a021c1d182a3156e08dc15f8faa80a3002c007804d0712096c028853b0eed0146007825b0712009405f800b017a04ac02682e3000a02040168085010e0e8c1518ab7046e08ec20c82bf0c82149c7a6805106160a52016c0bf0059014602982891e2100b605e812b0f89009600182c9009a0b8c20e86090016133c39f81150252009429c8ea10bb23cd46ac81e107720c441514025809a133c39f806f02523dd40078003059202d4171860900160e240128311061e0d1c151837f03c20a5404b82c50ace29ca012c4cf01ee1cfa007c00b009a000c007853b004a133a007c04d05c610740058003001e0df405380ef061209b427e802d0ad635645b9805a805b1d4474d400f80060b2402682e30c12002c01680a701de0144007873f0cda0abc6ad813b070e0e5a007c00300160134164802d014e01440778009011e0014209840d05c610743048115021a032c79784391e6a04ec1ad82c51eea0c840f28b73001e05d40db81cd119a0384212405181de1034171841d0c123a6c788854b0a3615142a480790e7e19b41578d5b06ca0dd4160806100d2357402f81cb00a1029e016804d000a002c001810105ea029c3208169185e310c08a83c71799029e001800b009a040416482e30c1216ec053873f0cda0abc6ad85b106b60b141f58820814f0c24094812d035e3b32016c00305920134171841d0c12002c06180a700e63d8c092873f017a02fc0958131005a09b2053c0c305ea0b24171841d0c12041c39f80bd017e04ac09880531aae34040ac80a71ab5014e14480528187103420e8f11006e0a2401c80c307720edc18983930529030e078812908bd023e06180da80f3103408a8113021a01e41b2902f011d036e002841301f2044406d41599ef633f20abc2e30c120eb41408e9e81df09dc31b84a281b7002402684250e02196c43d80db0b7603ba09dc4390b622f92088c04d01f20bd400182c9000a104c005840d05c61074304811100e63d8c092873f017a02fc09584250df2331409a809902620ecc6ab802d1ef504c620683b707720e54093c31508bd049608a811301963cd41628d5903c204ac0dd82a28223000c1648413009a0b8c20e86090016041c39f80bd017e04ac21286f91e5202641848ecd1ffe3dec231839507460d42083c113021a032c03c8d7b058a10140f0812b05460c541dc84630a0e208401e834481f3013400284130016000c74d8f1101f204042a2826c82033c4474d82c905c6182432083af08760404083873f0cda0abc11e8d5b0dfe0a344108193069a0c1a083c11520590406162835b1b2a208207cc04d1e22002c01b8289084a3b8437c40f7822604b472640f5825203dc078845e81df074c07a40db80e2348203cc40d08160d3c1da404d80160134002841b022e35a407780db01f201e41c086330a7a249a03cc59d082a10943c886f9198a391403c40f981de002c02680050836045c6b4859d01b603e415b8a4f0eae32c40ef861481f303bc005804d000a106c08b8d690b3a036c3c8820b10f1009601283910836045c1ec806b018203e47f7834f011a340441040f9804a0e4420d811707b2103403580c106120e1c7ab40258722106c08b83d905be34c403580bd0049036e0778227113a03e408380da81f302841018a6681df002c02680ef081a000c002841b022e0e441ec8d6901f2091c11b806b06123ffc7f783b5008635641a7844481f3002c02680050836045c6b480ef01e70ddc7f740ef800a037e206841b022e0e441ec8d690b7a18341a683d280ef17a431983e70b3e0a3a026c04d00ee037c41e8381124d037e03b804d01be03bc1c0853d145103be0268f59110d037e03b804d044d02ce1dd887680ef01dc026841301b6104c00180df01de290405940ef90721094068c6f901a21c0206fc90308aa20da06dc84708a624c2069c4130646223a03bc4131c8a013421286f9198a0cdc7348a4111210136005854d082601dc21286f91962331437b80d3001610341aa804d0a6604d404d86150c2612ec22b838b0dae134c27a869d0e35034e061815700ed034632d846c80ef01dc061c54d001501de44e8a4110f50136026825b082601dc72284250df2331404e80b31d1a17bc49640b388aa247a04ece8d14cd) (ReplayFast.packedGroup 6 0x2b2031c01b0826036a02cc01b08260144013806300fd014600a8a5b1572042445740278826039c01380d10073005405b88ae8067009402c801a804b0094028801b1d461bdc3a980391b961be4662813301c632c40058009204a184c1ae857110d60ee4087831500661c9201cc01b1d461be4662813301c61c0432d8cb10826002c00486130ae20174746806d0e4a00e4019c3ff072a00cc098406d802a01341dd8a0680bb0054059888480a30094005801b1d461be4028805d082a01b402e802500363a8c37c8cc50266038c09a80991962002400581db00220b6418e84c50c2613940888571200e0c541418f1f0d29018e06884c51105011605e804480bb0094005801b1d461be402e805180a20024662813319624094309854f0ae2091400080d480a3006c75186f9002a18f4028405d80363a8c380865b0df2005402e818914b50176262801a804b009402e841508461bdc37c87010ea6331432d801b0762372c812801d13e9009602e841508460344005805d082a108c37c8cc5026a02646588009004a0c748128cc909ca022403180010a9e36bc1c3837480c7005431e8c6880bb005400d8ea30c5a1dc2012c107000a104c211802501a2041c002841308461be46628107000a0174012c02500e5017608080250de5009e0538a308013002400dc27100150026031805d01920b4400d841301ee002200dc01b004e01ea064c01b12e101ee00d884e80c7006c00a898a80bb006c00480251305006e064805d082a0024032800b04e2018c25a8d270d7e1ad403d801a80c7002c13887bd08aa00945148a35081a153403140c990f6002402e82d7082a002c13880c9004a03dc44940c985ae10540768886818f045414640c5801609c4012887c80bb002c138806500ba002403882cf01f2002c1388413047e005407b876880bb002400a8107000a0194209804d059e031c693843707421adc35c865b1ea21c546978381198a15d42bf87e11e8204d407480e5048a026c06480c50cee075c27a871b0c8619ac34e818306360fd41e1805c818f005444e40b7802a041c0028413006229f2026c015009a2212039c015020e00142098a6d00621da2038c015147d013600a89971466013409a401b85ae05142098d27174e34bc05586b90b4a169c1e086931cae144c6588cc5026a184c30a801b0136115c365406385ae105421283d514a21be428a85130b4a331465884bb026a184c1c5809b0afe018a020c6f9198a32c4099813501c60264309839b0c2900fe662813300361b3a01ac0151552002c1f18270804f11544bb401f802a224444688ac802b007c00a802700060b1c003827f0011009e01a801f002a002420e852300e6002c00381db1c0609fc6f582b3004e14044ea800b04e2104c0048b6905de1be43808cb10cb6184c344857101de26b41b5815f1185009e00582710826009c43380311391009e005827108262da4380865b0d12009c4d4803110b1009e005827116d21c0432d84130012057c42f836b0062230200fc609003e0b8403880031ce60b1c0ed8007007e107468980270082382c141845f022604a40c383f2804f190401b80b71e6a009a01fc2c7049e00fc1188d9d0232059a038c00b002a01c4138803500aa031c17e89b2818f007c00a807104e2104c4328031138e00d402a84250df232c430a84e503c6331409a80990e02196c1f6864113da0804369836b02c22322038c00b006a00541388413003e015421286f91962184c380865b0df6195c69182ed059a01c41f689aa80e3005402a8641016e143c2a085ed13a900ce1418033054500d600a89b8803f002400ac0f10016001c138812b0c6e09dc0a18ea10de2005409680350946009420980c7084a035c00f4035897a08fc038847f006a37d2063c7011d5e031a096c0f104ee002c31b8271004a128c51a412b8256002c138841302ae04b40cd4157801609c420980250212224c096c053021904ae51d812b001609c4209812d0277103402d412d801609c4209819e8257002c1388025146904261c2810c811b00cc0468108824b22040188a2e823b223443c4111820e00142098883006228c2044ca4700160ec41388cc50111043e74689f0820f001c00541018ed621f2078c00b000e0014262841301e2041c08085e9021b18b4212410781e2002c0038005004a1314542800b000e0014316807f882601fa07cc2cf0d8603e2080c00b000e0014262889a81f3104c1678d2707421adc35c86bf1ea21c546918d2f198a15fc2ba8f41026a051c07480e5048a026c06480c50d32075c27a871b0d3a19ac32186d70636060c1e1864881ef023c03f40f18016001c00284c5147903be05e8ab702560a0c057832a81cf104c5b4829908490386169827881b70e14212805f8df2331402f40d5847e054c6d78edf01a900ae25f83870055035e217838704d50356813813281a7107405b834b0c81032e52283e31499031e37c808f198a0b341d8896481871bd44ba82d313f902b60478424814f223452b4093812627b204bcdaf1df1024e53c844719a62a9a047c6f90d821c02042c4a10edd020e16c8e2e80f30ea4710406f8012256a032c1e7001500ce056803280c30b4c13d405f861204cc09a80e30132017c766846902b1016e223830906fa109437c8cc51962016a02fcecd1ffe0e4c2ca405b838e))) (q (ReplayFast.packedGroup 6 0x32c008828300e2025c35980fb01120a5413282c31eb2034c27b80ec80e30f94065857919921d2c32a85f307460212033c3ed064d017600a8e8d040a023a017c0ab1eb2029a016c05d005a3bdc047402d80ba3bdc0f3805d014a00b401780eb017605b40f38355016a00b40528b8e805f00bc09b405d814a079c00a807300ba00b403381370d061a7c0f7406784960e0c0f7405d80e60a7c02e81ed00cd01760398015053e037402e81271c2a13740384073802a39a466286b9011e037409386ff0a19017600a805d0152023a02ec1e706aa02d4052805d00e6055467b8b7707a1017602e81d5059e040a02ec07700de0a7c02e40a9806a0a7c02840a1814202a4076405b8c8a017416b805a8277043c610412d811e035405d8253015903267468133014e03ac064412b9d1a035a094c43518b1048e3ae861f0902261c1758f510afe1ae4268866b198a12ec38d8135071613d41ac86ae81f3048c7858012805f1a0c340869f0d4a00ba005c1070016041c07c8107002a018a07cc29b002a03e2093c11d006600941508034824b18ec2ab411d802a009a048c3991c46024415981fe82331344244400180020522088c00105e1043e0008442821b000422d40478002011a06ec00101b904260008e4a820f00040fc410180021eca07cc00110e103de00088f681e3000440e40ed8002222a073c00112d1036e00089b081af000450140d5800227da068c001144503360008a248197000444f40c9800229a2062c001142902ee0008a42816f00044c740b3800228b2056c00114a502ae0008908814f00044e240978002218a049c00113b5023e00089ba811700044f4408980022102041c001125501fe000892280f700044a64077800222f203ac001116901ce00088ce80e30004475406d80022342033c00111cd019600087ee80c70004454405f800225ea02ec00112e5016e0008a5480b3000453b405589fe165a029c2d11e55014600088d6809b000449b404580022a42020c03519a600ee0008a8080730004530403580022742019c001152500c6000817d13a100b600089230ade26ea013c001112d00867738020804b000451c401f800215f200dc4c9053a385c3868406802b000401d400b80021172004c0011419001e0008a1880072a54000c0090002000c16381db05be344c0038eb90c6a053c66e822500d2279c05e84e51eaa076c1638211039207f2003c0010006006c20981e7047e007c00a82d102de001c1d080aa800f005400f82d10036001c6558dca800f0004001800903b6001c16f800b10d9005600f80010006001c00d80150c7a009401382d50b5205145288823070a032c1568a56804f0004001800903b6001c16f800b13e5009600080030012076c00382df0016006c20982c7002a21ac16a8dcb028a0ae4441823510f9007e000801b0826000c00380150c7a01c400f8025059a34bc1d083e7006a0ab455c4025802a000400180090c7a01c400f81db000e0b7c005801b08260b1c0168a26803f0004001800903b6001c16f800b0036104c00a8877059a34bc1f183e7114a0ab4457400b858e052c7748115057a1b545d74001804e019400d801f001614cc00080330049002e00d84130002002c37b8631175a217409d88608017000400f885b02de219c168801b0826009c004800b03b61d4c6e58e090b8221642ce850f05b2020c0228224805b20641c28aaa804f0004032801b005a00c401389bd006705bc0554027805a00c422a801b0826009c00083850bde109402089b6806300b400d8413004e000442d8865148222341be844710b900b600d8413004e0004004801510d227bc4df8031070a33e41d089cb084a139416686f9136a33146588011022a04cc09a861301c602642b88821200e10040934027803e000402a8027034e17bc4dc4027803e0004520885a804b00044dc401f802a275c000c025004e000400f801b0826002400581db005a140401982d10d261d74047861f0a1e10942ce818106fa156c3058da7099212c425e85fd00ce3c4c01082b104020334228403380660092016c02d00360f8c209803305a217bc047842500a62a0a019c0330176006a016c01b07c6006c209800b005a0b44349808f0a1e10941be84770072131c6d3403980662282016c0330189007e000801f08aa009c00d84130012002c0ed802d00720b4428e86930eba187c287859d05be337411289ff008b06540224039801600240128001003e00b422a801b07c6104c00a86f30c66109437b86f90ea63314658854f075604cc3098305012d00b600d8413002a18f401c801b08261d5421286f9204a3e1200fc009003e14cc01280270002006c2098209098e21ec168869317021d7430f850f06fa12041e0855909ca18547a7874506721b5c045802c803f000400d8413003e00e6168808f00e9007e08e81248003000400f8033881a006c209805a803f009400d83e3002a2a1a000c01b08260004026801b08260054375810c8003006c209802507c601cc0058027003e104c00a8009009a089c21286f90e02023c65890250a9e196c154861300ba00042b880d4804f00cc012801b07ce009c01c805100be01fa028c01b07ce104c08882d100a2023c03b842480a30f9c44d4039867a00e2013c02500360f9c2098033004e0d54028805900c6295c04982d106fa) (q (ReplayFast.packedGroup 6 0x14745d384170b4e16940808e8d1c7a185408c86128033001c001800d0012005406e82e500221ae46628e8d0482103401c4013801a00441d6800d00120054003801101ba0b9435c8cc504ee162c746813301c60ee418980388013002416782cd1d42004a004c0030211001e0038025001a18dc00181090a66329400a84c905d63e2c7a887150d6e1ae422b85710d4e051c6628603026a167404f809b001200d400bccc50266039423884d904fa135402b84f50e3a191a003c00d00220a742c78571000e139400184a304ee185c00b82df00ee006c08f801e802f000c00c87150049001e00884a30022003413b8003001a132438686051f86155c00380df1f2d00360128015006a000c0048047001a00140228293200a1ae46588cc50d6e1a9c166822d0c2618547658133026a051c34c85750afe139c07480e50136005c07f803f0c9a008c0ec85ab00c1005e074857f0aea08b4166869904fa03842d5865e800f001c1c4401381ce000e001802480230474020400d8c820044088400380260034001804d05a232940134013804e0034001811d006a0b4403281e70222334c29982eb00163e2c38a803b0d7200e42ba877f204a10340bd81230209003608e800d0017002c01a400d804a050c02280270022001408e83ed0b760b747658edd1bce3c4408a80c70172018c2878497098605dc0348013059e003407b805f19a613ec04080b680270bac38a86b70d721a846628213026601bc125803c801f184c30a8e3d05f5002e0388024800f0e1c01c8027014604740038027070e002c009800f00da00b403a401380fe00b4059400f823a0e1c00380270016012c05a829f1725002e003838706fa01440058025023a009c007866f019e02e4009803105ce00d2009c62b1bce016a007c6830d7a3a34053874700bd002e013837d19360e1c01c80271d1a331435c81db017207140128e110005001e08e8007070e009c05a84cb034a002c007857108c200942ee801f0a96154431b8b9d17362e6400184d108f2113c1f0871105a200bc70885750d6e051c347400f804a002c0078637130e000a005c007004e0e1c00580130049002e0038387004e007c05a84cb034a14cc1048b99173e152c2a8863b173a2e6c30c800a8027004c6b08038802701ec05586a901ed003e0038387016a009c00f8b9e800f047400b800f004e021c26581cf0026014c00386f08027132c04381cf1b4a0e1c0138e9f00263a4400c83d70049004e00e8024801f005c04384cb060a0b6c08a866d055e11cc02781cf03a2004c0c9813f012a00842a5800f184a016c01281270e321182010c0210472130c14b81f1024900860a88020802f009c04384cb070e005c18282db048e04546f3800508e6073c351814100b6064c0c884010822009417586b70d721d4c662809d0c42187c6f1850f0b3a00cc01584c303ba05443904017804e021c1c384cb0052151c2a582ff171a005c2d78087184a073c0e886a3024e125c0fa8605034606c2014c027010e132c1c3804900aa014c004868d004a000402183572026001400b81170051015637881ce80930b7c67f400f8a361b4a005c479089e145c39184a8800f0c14029841d1ec614e400780ad00ba02cc005800700aa05ca007c1db023a014c0e28deb024e003c06d800d200a17c47788df30d7215c4087803909ca206415980ee801f0474029805903b6071405e81391bd610740938579001e01246fa8cc901ea0aa43a5874f0d4a1964128812b02a60214005405981a2003c045405380e600ca00ec11d060a010c08e8ea1060a0004084801d00a63bc435c801f01ae029c66288190972147406482b3000a2adc09e4001821201640008ef08093036c66980c4808700d40048293004900f60d9803d18aa0f2c633403d878e04a2018c6b9198a3a3401c402b85b603e200ccaad0185004629d811d0b720b8c69881210022006407e82af0092019c06c80dc8033045c1488e390506328c06e4011804a047417686b9196200c2006c2cd059e036c008806e8017009c00a808d083a14e479a800d00fa049c0028d59001610740938f75027204bc098810f18ae31941e38bd280170e1c72683090275001e04c800709ca3d3a003c099070e0b7c0038d310016045c08e802b0a463bd403c8cdd0032010c148402b80d60434029812c800f00ac1c38533041233c403e85d5007a046c0038331065e312c31d8b8b1822324c2278184807b00ac678838705be00346b18cdd003200f417b401985be02c46ad8f48801b0064006811308bd01f620e82f50a7100ae044807d0056009c00a81070106107429c8d591f56076c136813a811b049c041407d870e0234186810b00f9023603e8399027902261c384cb198d02162808201015e02440094083800e0b2a040c08d018101de264829d1d521c342c58151029901ce0138073002a036c06a8109033901ce013801500e615e401a40738bba049c2f8802480d7106c0798d6880c701ac6b1404b814e00b40554037802a00d2007c2e303b600dc291800f0441007e05180a10105004601283ed006e17142ce8063024e007c20e801500ce0014038808b07ca3bdc04980ab05da004407a827f049a1ae41418cc50a9e3a340fa804b0c5e401c0534071895e00ca031c0bf00ce02040028609017a0fb4093803700c616742e585c507ca) (ReplayFast.packedGroup 2 0x9c00a800b004a00dc0038003001a14cc004801501ba0b9435c8cb1198a1adc35380130022006407880cd00023a3409981351c7a185430980df08e203a404d84570aea001426a80170b56003a00cc037000e000c00685330012005406e82e50d7232c46628019000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24215 : (runProg 6 (evenMask 217) (s24215,get4 s24215 0) p24215).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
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
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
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
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4629 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h39 h62 h64 h76 h79 h80 h88 h92 h100 h103 h108 h126
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u72 := (R u80 (R u79 (R u76 Z808 76) 79) 80)
  have u96 := (R u80 (R u79 (R u76 Z809 76) 79) 80)
  have u112 := (R u80 (R u79 (R u76 Z810 76) 79) 80)
  have u29 := Z1466
  have u93 := Z1467
  have u30 := (R u62 (R u29 (R u14 Z1510 14) 29) 62)
  have u36 := (R u100 Z1818 100)
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u62 (R u45 (R u14 Z2339 14) 45) 62)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s24215 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4648 u39 39) u103 103),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1144 u88 88),Z5673,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u109 Z2319 109),(R Z7580 u92 92),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R (R Z3101 u92 92) u108 108)⟩,⟨⟨(R u100 (R u76 Z176 76) 100),(R (R Z4855 u72 72) u96 96),(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,⟨Z1402,(R (R (R Z5818 u39 39) u103 103) u112 112),Z1402,Z1402⟩,⟨(R u49 Z2586 49),(R (R Z7802 u64 64) u108 108),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3454⟩,⟨⟨(R (R Z533 u12 12) u15 15),(R Z5432 u96 96),(R (R Z533 u12 12) u15 15),(R (R Z533 u12 12) u15 15)⟩,⟨Z1712,Z6288,Z1712,Z1712⟩,Z2776,Z3764⟩,⟨⟨Z954,Z5558,Z954,Z954⟩,⟨Z2045,(R (R Z6825 u24 24) u88 88),Z2045,Z2045⟩,(R u62 Z2965 62),(R Z4040 u72 72)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4707 u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1196 u88 88),(R Z5698 u112 112),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R (R Z2456 u46 46) u64 64),(R (R (R Z7640 u24 24) u88 88) u92 92),(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u14 Z261 14),(R Z4885 u72 72),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1426,(R Z5843 u112 112),Z1426,Z1426⟩,Z2628,Z3536⟩,⟨⟨(R u79 Z551 79),(R (R (R Z5456 u39 39) u96 96) u103 103),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1789 u36 36),(R (R Z6472 u24 24) u88 88),(R Z1789 u36 36),(R Z1789 u36 36)⟩,Z2820,Z3817⟩,⟨⟨Z986,(R Z5578 u112 112),Z986,Z986⟩,⟨Z2146,(R Z6984 u92 92),Z2146,Z2146⟩,Z3006,(R (R Z4439 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4808 u72 72) u112 112),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1309,(R Z5732 u96 96),Z1309,Z1309⟩,⟨(R u113 Z2515 113),(R (R (R Z7671 u24 24) u88 88) u108 108),(R u113 Z2515 113),(R u113 Z2515 113)⟩,(R (R (R Z3316 u96 96) u112 112) u126 126)⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z5343,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u93 Z1495 93),(R Z5988 u92 92),(R u93 Z1495 93),(R u93 Z1495 93)⟩,Z2667,Z3619⟩,⟨⟨(R u79 (R Z776 u77 77) 79),Z5490,(R u79 (R Z776 u77 77) 79),(R u79 (R Z776 u77 77) 79)⟩,⟨(R (R u100 Z1865 100) u108 108),(R Z6544 u108 108),(R (R u100 Z1865 100) u108 108),(R (R u100 Z1865 100) u108 108)⟩,(R (R Z2865 u24 24) u64 64),Z3866⟩,⟨⟨Z1019,(R (R Z5617 u39 39) u103 103),Z1019,Z1019⟩,⟨Z2192,Z7323,Z2192,Z2192⟩,Z3035,(R Z4527 u96 96)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4831 u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1353,(R (R (R Z5791 u39 39) u103 103) u112 112),Z1353,Z1353⟩,⟨(R u113 Z2549 113),(R (R Z7711 u64 64) u92 92),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3351⟩,⟨⟨(R Z455 u77 77),(R Z5398 u112 112),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u93 Z1594 93),(R Z6192 u92 92),(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u113 Z2720 113),Z3710⟩,⟨⟨Z922,Z5523,Z922,Z922⟩,⟨Z1943,Z6664,Z1943,Z1943⟩,(R u49 Z2895 49),(R Z3989 u72 72)⟩,⟨⟨(R u93 Z1082 93),(R Z5638 u112 112),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2241,(R (R Z7503 u24 24) u88 88),Z2241,Z2241⟩,Z3055,Z4617⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4660,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1148,(R (R Z5680 u39 39) u103 103),Z1148,Z1148⟩,⟨(R u109 Z2325 109),Z7606,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u1 Z195 1),(R Z4869 u72 72),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1408 u92 92),(R (R (R Z5823 u39 39) u103 103) u112 112),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u49 Z2591 49),(R Z7817 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3489⟩,⟨⟨(R (R Z537 u12 12) u15 15),(R Z5438 u112 112),(R (R Z537 u12 12) u15 15),(R (R Z537 u12 12) u15 15)⟩,⟨(R u100 Z1749 100),Z6412,(R u100 Z1749 100),(R u100 Z1749 100)⟩,(R Z2784 u126 126),Z3771⟩,⟨⟨Z962,(R (R Z5563 u39 39) u103 103),Z962,Z962⟩,⟨(R (R (R Z2080 u72 72) u103 103) u112 112),(R (R Z6868 u64 64) u108 108),(R (R (R Z2080 u72 72) u103 103) u112 112),(R (R (R Z2080 u72 72) u103 103) u112 112)⟩,Z2982,Z4292⟩⟩,⟨⟨⟨Z35,(R Z4786 u72 72),Z35,Z35⟩,⟨Z1200,(R (R (R Z5717 u39 39) u96 96) u103 103),Z1200,Z1200⟩,⟨(R u49 Z2490 49),(R (R Z7650 u24 24) u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3246⟩,⟨⟨(R u14 Z267 14),(R (R Z4895 u72 72) u112 112),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u29 Z1473 29),Z5849,(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R Z2651 u36 36),Z3575⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z5475,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u100 Z1801 100),(R (R Z6488 u24 24) u88 88),(R u100 Z1801 100),(R u100 Z1801 100)⟩,(R Z2834 u103 103),Z3827⟩,⟨⟨Z992,Z5589,Z992,Z992⟩,⟨Z2156,(R (R Z7110 u24 24) u88 88),Z2156,Z2156⟩,Z3018,Z4458⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4813 u72 72),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1322,(R Z5737 u96 96),Z1322,Z1322⟩,⟨(R u113 Z2519 113),(R (R (R Z7677 u24 24) u64 64) u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3323⟩,⟨⟨Z366,Z5348,Z366,Z366⟩,⟨(R (R (R Z1552 u78 78) u96 96) u126 126),Z6020,(R (R (R Z1552 u78 78) u96 96) u126 126),(R (R (R Z1552 u78 78) u96 96) u126 126)⟩,Z2672,Z3637⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5498,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R u100 Z1870 100) u108 108),Z6564,(R (R u100 Z1870 100) u108 108),(R (R u100 Z1870 100) u108 108)⟩,Z2871,Z3875⟩,⟨⟨(R (R Z1037 u88 88) u92 92),Z5622,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z2199,(R (R (R Z7336 u24 24) u88 88) u108 108),Z2199,Z2199⟩,Z3042,(R Z4542 u96 96)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4837 u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1357 u92 92),(R Z5797 u112 112),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u113 Z2553 113),(R (R (R Z7717 u64 64) u92 92) u108 108),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3359⟩,⟨⟨(R u14 Z476 14),(R Z5409 u112 112),(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R (R (R Z1629 u16 16) u30 30) u64 64),Z6216,(R (R (R Z1629 u16 16) u30 30) u64 64),(R (R (R Z1629 u16 16) u30 30) u64 64)⟩,(R u62 Z2742 62),Z3729⟩,⟨⟨Z927,(R Z5527 u112 112),Z927,Z927⟩,⟨Z1963,(R Z6712 u64 64),Z1963,Z1963⟩,(R u113 Z2933 113),(R Z4015 u72 72)⟩,⟨⟨Z1114,(R Z5644 u112 112),Z1114,Z1114⟩,⟨Z2254,(R Z7519 u92 92),Z2254,Z2254⟩,Z3062,(R (R Z4624 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4680,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1170 u24 24),(R (R Z5684 u39 39) u103 103),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2382,(R Z7632 u64 64),Z2382,Z2382⟩,(R (R u62 (R (R Z3180 u30 30) u61 61) 62) u64 64)⟩,⟨⟨(R u65 Z227 65),(R Z4875 u72 72),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1412,(R (R (R Z5828 u39 39) u103 103) u112 112),Z1412,Z1412⟩,⟨(R u113 Z2605 113),(R (R Z7832 u64 64) u108 108),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3503⟩,⟨⟨(R u76 Z542 76),(R Z5443 u96 96),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u100 Z1753 100),Z6436,(R u100 Z1753 100),(R u100 Z1753 100)⟩,Z2796,Z3794⟩,⟨⟨Z970,Z5568,Z970,Z970⟩,⟨(R u109 Z2110 109),(R (R Z6959 u24 24) u88 88),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z2992,(R Z4350 u112 112)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4796 u72 72),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1281 93),(R Z5722 u96 96),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u113 Z2507 113),(R (R (R Z7660 u24 24) u88 88) u108 108),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3260⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z5315,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R u93 Z1484 93),Z5861,(R u93 Z1484 93),(R u93 Z1484 93)⟩,Z2659,Z3594⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z5480,(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R u100 Z1848 100),(R (R Z6508 u92 92) u108 108),(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R Z2839 u103 103),Z3843⟩,⟨⟨Z999,(R Z5593 u112 112),Z999,Z999⟩,⟨Z2180,(R (R Z7176 u24 24) u88 88),Z2180,Z2180⟩,Z3026,Z4492⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4819 u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1329 u30 30),(R (R Z5743 u96 96) u112 112),(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨(R u49 Z2524 49),(R (R (R Z7686 u24 24) u64 64) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3328⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z5385 u112 112),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u29 Z1557 29),Z6052,(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u49 Z2682 49),Z3644⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5505,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u109 Z1917 109),(R Z6600 u64 64),(R u109 Z1917 109),(R u109 Z1917 109)⟩,Z2880,Z3879⟩,⟨⟨(R (R Z1041 u88 88) u92 92),(R (R (R Z5627 u39 39) u103 103) u112 112),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z2229,(R (R Z7346 u92 92) u108 108),Z2229,Z2229⟩,Z3046,Z4597⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4844 u72 72) u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1368,Z5806,Z1368,Z1368⟩,⟨(R u113 Z2557 113),(R Z7734 u108 108),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3399⟩,⟨⟨(R u76 Z489 76),Z5419,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6244,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2750,Z3739⟩,⟨⟨Z932,(R (R (R Z5534 u39 39) u96 96) u103 103),Z932,Z932⟩,⟨Z1971,Z6770,Z1971,Z1971⟩,Z2946,(R (R (R Z4020 u39 39) u72 72) u103 103)⟩,⟨⟨Z1128,(R Z5654 u96 96),Z1128,Z1128⟩,⟨(R u45 Z2302 45),(R (R (R Z7567 u24 24) u88 88) u92 92),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3072,(R (R (R Z4630 u39 39) u103 103) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4698 u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1186,(R Z5693 u112 112),Z1186,Z1186⟩,⟨(R u109 Z2420 109),(R (R (R (R Z7636 u24 24) u88 88) u92 92) u108 108),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3211⟩,⟨⟨Z247,(R (R (R Z4879 u39 39) u72 72) u103 103),Z247,Z247⟩,⟨Z1418,(R (R Z5834 u39 39) u103 103),Z1418,Z1418⟩,(R u113 Z2615 113),Z3521⟩,⟨⟨(R u76 Z546 76),Z5448,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨Z1765,(R (R Z6456 u24 24) u88 88),Z1765,Z1765⟩,(R Z2810 u39 39),Z3800⟩,⟨⟨Z981,Z5573,Z981,Z981⟩,⟨(R u109 Z2122 109),(R (R Z6976 u24 24) u88 88),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R Z2997 u126 126),(R Z4403 u112 112)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4802 u72 72) u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1293 93),(R (R (R (R Z5727 u39 39) u96 96) u103 103) u112 112),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u113 Z2511 113),(R (R Z7664 u24 24) u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,(R (R Z3311 u112 112) u126 126)⟩,⟨⟨Z300,Z5326,Z300,Z300⟩,⟨(R u93 Z1489 93),Z5870,(R u93 Z1489 93),(R u93 Z1489 93)⟩,Z2663,Z3615⟩,⟨⟨(R u80 (R u79 Z755 79) 80),(R (R Z5484 u39 39) u103 103),(R u80 (R u79 Z755 79) 80),(R u80 (R u79 Z755 79) 80)⟩,⟨(R u100 Z1856 100),(R Z6524 u92 92),(R u100 Z1856 100),(R u100 Z1856 100)⟩,Z2846,Z3854⟩,⟨⟨Z1009,(R (R (R Z5600 u39 39) u96 96) u103 103),Z1009,Z1009⟩,⟨(R Z2186 u108 108),(R Z7265 u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3031,Z4504⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4826 u72 72),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1343,(R Z5749 u96 96),Z1343,Z1343⟩,⟨(R u49 Z2528 49),(R Z7703 u92 92),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3337⟩,⟨⟨(R u65 Z440 65),(R (R Z5393 u39 39) u103 103),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1590 93),(R Z6100 u64 64),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u113 Z2708 113),Z3668⟩,⟨⟨Z906,Z5515,Z906,Z906⟩,⟨Z1934,(R Z6644 u108 108),Z1934,Z1934⟩,(R Z2889 u88 88),Z3883⟩,⟨⟨Z1065,Z5632,Z1065,Z1065⟩,⟨(R Z2237 u108 108),(R (R Z7382 u64 64) u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3050,(R Z4604 u112 112)⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R (R Z4850 u72 72) u96 96),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1381,Z5811,Z1381,Z1381⟩,⟨(R u49 Z2576 49),(R (R Z7781 u64 64) u108 108),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3428⟩,⟨⟨(R u76 Z501 76),Z5427,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6260,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2764,Z3759⟩,⟨⟨Z941,Z5553,Z941,Z941⟩,⟨Z1975,(R (R (R Z6818 u24 24) u88 88) u92 92),Z1975,Z1975⟩,(R u62 Z2959 62),(R Z4028 u72 72)⟩,⟨⟨Z1140,(R Z5659 u96 96),Z1140,Z1140⟩,⟨(R u109 Z2314 109),(R (R Z7572 u24 24) u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3080,(R (R Z4636 u39 39) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4649,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1145 u88 88),(R Z5675 u112 112),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u109 Z2320 109),(R (R Z7581 u92 92) u108 108),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R (R Z3102 u92 92) u108 108)⟩,⟨⟨(R u76 Z181 76),(R (R Z4856 u72 72) u96 96),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1404,(R (R Z5819 u39 39) u103 103),Z1404,Z1404⟩,⟨(R u49 Z2587 49),Z7806,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3455⟩,⟨⟨(R (R Z534 u12 12) u15 15),Z5434,(R (R Z534 u12 12) u15 15),(R (R Z534 u12 12) u15 15)⟩,⟨(R Z1733 u36 36),(R Z6292 u64 64),(R Z1733 u36 36),(R Z1733 u36 36)⟩,Z2779,Z3765⟩,⟨⟨Z955,(R (R Z5559 u39 39) u103 103),Z955,Z955⟩,⟨Z2046,(R (R Z6827 u24 24) u88 88),Z2046,Z2046⟩,Z2970,(R (R Z4282 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4708 u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1197 u88 88),(R Z5699 u112 112),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z7641 u24 24) u88 88) u92 92),(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,Z3242⟩,⟨⟨(R u14 Z262 14),(R Z4886 u72 72),(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1428,(R Z5844 u112 112),Z1428,Z1428⟩,Z2635,Z3538⟩,⟨⟨(R u79 Z555 79),(R (R Z5459 u96 96) u112 112),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1791 u39 39),(R (R Z6476 u24 24) u88 88),(R Z1791 u39 39),(R Z1791 u39 39)⟩,Z2822,Z3818⟩,⟨⟨Z988,(R Z5580 u112 112),Z988,Z988⟩,⟨Z2150,Z6998,Z2150,Z2150⟩,Z3009,(R (R Z4440 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4809 u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1310,(R (R Z5733 u96 96) u112 112),Z1310,Z1310⟩,⟨(R u113 Z2516 113),(R (R (R (R Z7672 u24 24) u64 64) u88 88) u108 108),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3317⟩,⟨⟨Z354,Z5345,Z354,Z354⟩,⟨(R u93 Z1497 93),Z5996,(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u100 Z2668 100),Z3620⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5491,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R u100 Z1866 100) u108 108),Z6548,(R (R u100 Z1866 100) u108 108),(R (R u100 Z1866 100) u108 108)⟩,Z2867,Z3868⟩,⟨⟨Z1025,Z5619,Z1025,Z1025⟩,⟨Z2193,(R (R (R Z7332 u24 24) u88 88) u92 92),Z2193,Z2193⟩,Z3037,(R Z4531 u96 96)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4833 u72 72) u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1354 u92 92),(R (R Z5792 u39 39) u103 103),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u113 Z2550 113),(R (R Z7712 u92 92) u108 108),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3352⟩,⟨⟨Z459,Z5402,Z459,Z459⟩,⟨(R u93 (R u79 Z1595 79) 93),Z6196,(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,Z2731,Z3715⟩,⟨⟨Z923,(R (R Z5524 u39 39) u103 103),Z923,Z923⟩,⟨(R Z1946 u46 46),Z6680,(R Z1946 u46 46),(R Z1946 u46 46)⟩,(R u113 Z2921 113),(R Z3998 u72 72)⟩,⟨⟨(R u93 Z1083 93),Z5640,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2243,(R (R Z7504 u24 24) u88 88),Z2243,Z2243⟩,Z3056,Z4620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4662,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1161,(R (R Z5681 u39 39) u103 103),Z1161,Z1161⟩,⟨(R u109 (R Z2328 u77 77) 109),(R Z7611 u64 64),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u1 Z201 1),(R (R Z4871 u72 72) u112 112),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1409 u92 92),(R (R Z5824 u39 39) u103 103),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u113 Z2602 113),(R (R Z7822 u64 64) u108 108),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3495⟩,⟨⟨(R Z538 u15 15),Z5439,(R Z538 u15 15),(R Z538 u15 15)⟩,⟨(R u100 Z1750 100),Z6416,(R u100 Z1750 100),(R u100 Z1750 100)⟩,(R Z2785 u126 126),Z3773⟩,⟨⟨Z967,(R (R Z5565 u39 39) u103 103),Z967,Z967⟩,⟨Z2083,(R Z6883 u64 64),Z2083,Z2083⟩,Z2986,Z4322⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4787 u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1254,(R Z5718 u96 96),Z1254,Z1254⟩,⟨(R u49 Z2496 49),(R (R (R Z7651 u24 24) u64 64) u88 88),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3254⟩,⟨⟨Z270,(R Z4898 u72 72),Z270,Z270⟩,⟨(R u29 Z1474 29),Z5851,(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R Z2652 u36 36),Z3586⟩,⟨⟨(R u76 Z593 76),(R Z5476 u112 112),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R Z1817 u103 103),(R (R (R Z6492 u24 24) u64 64) u88 88),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R Z2836 u103 103),Z3829⟩,⟨⟨Z993,(R (R Z5590 u39 39) u103 103),Z993,Z993⟩,⟨(R Z2157 u46 46),(R (R (R Z7111 u24 24) u88 88) u108 108),(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3019,(R Z4470 u96 96)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4814 u72 72),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1323,(R (R Z5738 u96 96) u112 112),Z1323,Z1323⟩,⟨(R u113 Z2521 113),(R (R Z7680 u24 24) u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3324⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R Z5358 u112 112),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1553,Z6024,Z1553,Z1553⟩,(R u100 Z2673 100),Z3639⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5499 u112 112),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1894 u39 39),(R Z6568 u64 64),(R Z1894 u39 39),(R Z1894 u39 39)⟩,Z2874,Z3876⟩,⟨⟨(R Z1038 u88 88),Z5624,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2209,(R (R Z7341 u24 24) u88 88),Z2209,Z2209⟩,Z3043,(R (R Z4591 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4838 u72 72) u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1358,Z5799,Z1358,Z1358⟩,⟨(R u113 Z2554 113),(R (R Z7722 u64 64) u92 92),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3375⟩,⟨⟨(R u14 Z478 14),(R Z5411 u112 112),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R (R (R (R Z1630 u16 16) u24 24) u30 30) u64 64),Z6224,(R (R (R (R Z1630 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1630 u16 16) u24 24) u30 30) u64 64)⟩,(R u62 Z2743 62),Z3730⟩,⟨⟨Z929,Z5528,Z929,Z929⟩,⟨Z1964,(R (R Z6719 u24 24) u88 88),Z1964,Z1964⟩,(R u113 Z2934 113),(R Z4016 u72 72)⟩,⟨⟨(R (R Z1116 u24 24) u30 30),(R Z5646 u112 112),(R (R Z1116 u24 24) u30 30),(R (R Z1116 u24 24) u30 30)⟩,⟨(R Z2265 u12 12),(R (R Z7521 u64 64) u92 92),(R Z2265 u12 12),(R Z2265 u12 12)⟩,Z3066,(R (R Z4627 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4684,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1171 u24 24),(R (R Z5686 u39 39) u103 103),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u45 Z2383 45),(R (R (R Z7633 u24 24) u88 88) u92 92),(R u45 Z2383 45),(R u45 Z2383 45)⟩,(R (R u62 (R (R (R Z3181 u30 30) u46 46) u61 61) 62) u64 64)⟩,⟨⟨(R u65 Z232 65),(R (R (R Z4876 u39 39) u72 72) u103 103),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1414,(R (R (R Z5829 u39 39) u103 103) u112 112),Z1414,Z1414⟩,⟨(R u113 Z2612 113),(R Z7842 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3505⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z5445,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1755,Z6444,Z1755,Z1755⟩,Z2802,Z3795⟩,⟨⟨Z971,Z5569,Z971,Z971⟩,⟨(R u109 Z2115 109),(R (R (R Z6971 u24 24) u88 88) u92 92),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R Z2993 u126 126),(R Z4352 u112 112)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4798 u72 72),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 Z1286 93),(R Z5724 u96 96),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u113 Z2508 113),(R (R Z7661 u24 24) u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3261⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R Z5316 u96 96),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨(R u93 Z1485 93),(R Z5863 u112 112),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u100 Z2660 100),Z3595⟩,⟨⟨(R (R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30) u46 46),(R (R Z5481 u39 39) u103 103),(R (R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30) u46 46),(R (R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30) u46 46)⟩,⟨(R u100 Z1850 100),(R Z6512 u92 92),(R u100 Z1850 100),(R u100 Z1850 100)⟩,Z2840,Z3845⟩,⟨⟨Z1003,Z5594,Z1003,Z1003⟩,⟨(R Z2183 u108 108),(R (R (R Z7227 u24 24) u88 88) u92 92),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3028,(R Z4493 u112 112)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4822 u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1330 u30 30),(R (R Z5744 u96 96) u112 112),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u49 Z2525 49),(R (R (R Z7687 u24 24) u64 64) u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3331⟩,⟨⟨Z406,(R (R Z5390 u39 39) u103 103),Z406,Z406⟩,⟨(R u29 Z1564 29),(R (R Z6056 u24 24) u88 88),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u49 Z2687 49),Z3647⟩,⟨⟨Z883,Z5507,Z883,Z883⟩,⟨(R Z1920 u103 103),(R Z6628 u64 64),(R Z1920 u103 103),(R Z1920 u103 103)⟩,Z2883,Z3880⟩,⟨⟨Z1042,(R (R Z5628 u39 39) u103 103),Z1042,Z1042⟩,⟨Z2232,(R Z7350 u92 92),Z2232,Z2232⟩,Z3047,Z4599⟩⟩,⟨⟨⟨Z139,(R Z4845 u72 72),Z139,Z139⟩,⟨Z1369,(R Z5807 u112 112),Z1369,Z1369⟩,⟨(R u113 Z2558 113),(R Z7747 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3413⟩,⟨⟨Z495,(R Z5420 u96 96),Z495,Z495⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6248 u24 24) u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u62 Z2754 62),Z3741⟩,⟨⟨Z933,(R (R Z5537 u96 96) u112 112),Z933,Z933⟩,⟨Z1972,(R (R Z6794 u24 24) u88 88),Z1972,Z1972⟩,(R u62 Z2947 62),(R Z4021 u72 72)⟩,⟨⟨Z1131,(R (R (R Z5655 u39 39) u96 96) u103 103),Z1131,Z1131⟩,⟨(R u45 Z2303 45),(R (R Z7569 u24 24) u88 88),(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R Z3074 u64 64),(R (R (R Z4631 u39 39) u103 103) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4700 u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1190,Z5694,Z1190,Z1190⟩,⟨(R u109 (R u79 Z2421 79) 109),(R (R (R Z7637 u24 24) u88 88) u92 92),(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u14 Z249 14),(R (R (R Z4880 u39 39) u72 72) u103 103),(R u14 Z249 14),(R u14 Z249 14)⟩,⟨Z1420,(R (R Z5836 u39 39) u103 103),Z1420,Z1420⟩,(R u113 Z2616 113),Z3524⟩,⟨⟨(R u76 Z547 76),(R Z5449 u112 112),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨Z1785,(R (R Z6460 u24 24) u88 88),Z1785,Z1785⟩,Z2815,Z3810⟩,⟨⟨Z983,Z5574,Z983,Z983⟩,⟨(R u109 Z2128 109),(R (R Z6977 u24 24) u88 88),(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R Z2998 u126 126),(R Z4404 u112 112)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4804 u72 72),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1299 93),(R (R (R Z5728 u39 39) u96 96) u103 103),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u113 Z2512 113),(R (R Z7665 u24 24) u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,(R (R (R Z3313 u96 96) u112 112) u126 126)⟩,⟨⟨Z306,Z5328,Z306,Z306⟩,⟨(R u93 Z1490 93),Z5964,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u100 Z2664 100),Z3616⟩,⟨⟨(R u80 (R u79 Z757 79) 80),(R (R Z5485 u39 39) u103 103),(R u80 (R u79 Z757 79) 80),(R u80 (R u79 Z757 79) 80)⟩,⟨(R u100 Z1857 100),(R Z6528 u92 92),(R u100 Z1857 100),(R u100 Z1857 100)⟩,Z2852,Z3857⟩,⟨⟨(R Z1010 u24 24),(R (R Z5603 u96 96) u112 112),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z2187,(R Z7271 u64 64),Z2187,Z2187⟩,Z3032,Z4512⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4827 u72 72) u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1350,(R Z5751 u96 96),Z1350,Z1350⟩,⟨(R u49 Z2530 49),(R (R Z7705 u92 92) u108 108),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3339⟩,⟨⟨(R u65 Z441 65),(R (R Z5394 u39 39) u103 103),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 (R u79 Z1591 79) 93),(R (R Z6124 u24 24) u88 88),(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,(R u113 Z2713 113),Z3670⟩,⟨⟨Z907,(R Z5516 u112 112),Z907,Z907⟩,⟨Z1936,(R Z6648 u108 108),Z1936,Z1936⟩,(R Z2890 u88 88),Z3885⟩,⟨⟨(R u93 Z1070 93),(R Z5633 u112 112),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z2238 u108 108),(R (R Z7489 u24 24) u88 88),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3051,Z4607⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R (R (R Z4851 u39 39) u72 72) u96 96) u103 103),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1382,Z5813,Z1382,Z1382⟩,⟨(R u49 Z2577 49),(R Z7797 u108 108),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3430⟩,⟨⟨Z505,Z5428,Z505,Z505⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6268 u108 108),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2770,Z3761⟩,⟨⟨Z944,(R Z5554 u112 112),Z944,Z944⟩,⟨Z1976,(R (R Z6821 u24 24) u88 88),Z1976,Z1976⟩,Z2962,(R (R Z4032 u72 72) u112 112)⟩,⟨⟨Z1141,(R Z5660 u96 96),Z1141,Z1141⟩,⟨(R u109 Z2315 109),(R (R Z7575 u24 24) u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3083,(R (R Z4639 u39 39) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4652,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1146,Z5676,Z1146,Z1146⟩,⟨(R u109 Z2322 109),(R (R Z7587 u64 64) u92 92),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R (R Z3103 u92 92) u108 108)⟩,⟨⟨(R u100 (R u76 Z182 76) 100),(R (R Z4858 u72 72) u96 96),(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨Z1406,(R (R Z5820 u39 39) u103 103),Z1406,Z1406⟩,⟨(R u49 Z2589 49),(R Z7811 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3456⟩,⟨⟨(R (R Z535 u12 12) u15 15),(R (R Z5435 u39 39) u103 103),(R (R Z535 u12 12) u15 15),(R (R Z535 u12 12) u15 15)⟩,⟨(R Z1735 u36 36),(R (R Z6404 u24 24) u88 88),(R Z1735 u36 36),(R Z1735 u36 36)⟩,(R Z2781 u126 126),Z3767⟩,⟨⟨Z959,(R (R Z5560 u39 39) u103 103),Z959,Z959⟩,⟨Z2050,(R (R (R Z6828 u24 24) u64 64) u88 88),Z2050,Z2050⟩,Z2975,Z4285⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4728,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1198 u88 88),(R Z5701 u112 112),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R (R Z7642 u24 24) u64 64) u88 88) u92 92),(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,Z3243⟩,⟨⟨Z263,(R Z4888 u72 72),Z263,Z263⟩,⟨Z1431,(R Z5846 u112 112),Z1431,Z1431⟩,(R Z2649 u36 36),Z3566⟩,⟨⟨(R u79 Z556 79),(R Z5463 u96 96),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u100 Z1799 100),(R (R Z6480 u24 24) u88 88),(R u100 Z1799 100),(R u100 Z1799 100)⟩,Z2828,Z3823⟩,⟨⟨Z989,Z5583,Z989,Z989⟩,⟨Z2151,(R (R Z7095 u24 24) u88 88),Z2151,Z2151⟩,Z3011,Z4442⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4810 u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1317,(R Z5734 u96 96),Z1317,Z1317⟩,⟨(R u113 Z2517 113),(R (R Z7674 u24 24) u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3318⟩,⟨⟨Z357,Z5346,Z357,Z357⟩,⟨(R u93 (R Z1499 u77 77) 93),(R Z6004 u108 108),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,Z2669,Z3632⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5493,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R u100 Z1868 100) u108 108),Z6556,(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,Z2868,Z3873⟩,⟨⟨Z1031,(R Z5620 u112 112),Z1031,Z1031⟩,⟨Z2197,(R (R Z7333 u24 24) u88 88),Z2197,Z2197⟩,Z3038,(R (R Z4534 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4834 u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1355 u92 92),(R (R Z5793 u39 39) u103 103),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u113 Z2551 113),(R (R Z7715 u92 92) u108 108),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3355⟩,⟨⟨(R u14 Z465 14),Z5405,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R (R (R Z1627 u16 16) u24 24) u30 30),(R Z6208 u108 108),(R (R (R Z1627 u16 16) u24 24) u30 30),(R (R (R Z1627 u16 16) u24 24) u30 30)⟩,Z2734,Z3716⟩,⟨⟨Z924,Z5525,Z924,Z924⟩,⟨(R Z1948 u46 46),(R Z6688 u64 64),(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u113 Z2927 113),(R Z4002 u72 72)⟩,⟨⟨Z1091,Z5642,Z1091,Z1091⟩,⟨Z2245,(R (R Z7506 u24 24) u88 88),Z2245,Z2245⟩,Z3060,(R (R Z4621 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4664,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1164,(R (R (R Z5682 u39 39) u103 103) u112 112),Z1164,Z1164⟩,⟨(R u109 Z2360 109),(R (R Z7617 u64 64) u108 108),(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u65 Z221 65),(R Z4872 u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1410 u92 92),(R (R Z5825 u39 39) u103 103),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u113 Z2603 113),(R (R Z7826 u64 64) u108 108),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3496⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z5440,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u100 Z1751 100),(R Z6424 u108 108),(R u100 Z1751 100),(R u100 Z1751 100)⟩,(R Z2786 u126 126),Z3774⟩,⟨⟨Z968,Z5566,Z968,Z968⟩,⟨(R u45 Z2084 45),(R (R Z6889 u24 24) u88 88),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z2987,(R Z4326 u96 96)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4788 u72 72) u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u29 Z1255 29),(R (R Z5720 u96 96) u112 112),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u49 Z2505 49),(R (R (R Z7653 u24 24) u88 88) u108 108),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3255⟩,⟨⟨Z283,(R Z4900 u72 72),Z283,Z283⟩,⟨(R u29 Z1477 29),(R Z5854 u112 112),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R Z2653 u36 36),Z3589⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z5477,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u100 Z1845 100),(R Z6496 u92 92),(R u100 Z1845 100),(R u100 Z1845 100)⟩,(R Z2837 u103 103),Z3830⟩,⟨⟨Z997,Z5591,Z997,Z997⟩,⟨(R Z2159 u46 46),(R (R Z7116 u24 24) u88 88),(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3021,(R (R Z4483 u39 39) u103 103)⟩⟩,⟨⟨⟨Z87,(R (R Z4815 u72 72) u96 96),Z87,Z87⟩,⟨Z1327,(R Z5739 u96 96),Z1327,Z1327⟩,⟨Z2522,(R (R (R Z7681 u24 24) u64 64) u88 88),Z2522,Z2522⟩,Z3325⟩,⟨⟨(R Z375 u16 16),(R (R (R Z5365 u39 39) u96 96) u103 103),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u29 Z1554 29),(R Z6028 u64 64),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u100 Z2674 100),Z3641⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5500 u112 112),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u109 Z1905 109),(R Z6576 u108 108),(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2877,Z3877⟩,⟨⟨(R Z1039 u92 92),(R (R Z5625 u39 39) u103 103),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z2210,(R (R (R Z7342 u24 24) u64 64) u88 88),Z2210,Z2210⟩,Z3044,(R (R Z4592 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z4841 u39 39) u72 72) u103 103),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1359 u92 92),Z5801,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u113 Z2555 113),(R (R Z7731 u64 64) u92 92),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3393⟩,⟨⟨(R Z483 u12 12),Z5416,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R (R (R (R Z1632 u16 16) u24 24) u30 30) u64 64),Z6228,(R (R (R (R Z1632 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u24 24) u30 30) u64 64)⟩,(R u62 Z2748 62),Z3733⟩,⟨⟨Z930,Z5529,Z930,Z930⟩,⟨Z1965,(R (R Z6736 u24 24) u88 88),Z1965,Z1965⟩,(R u113 Z2939 113),(R (R (R Z4017 u39 39) u72 72) u103 103)⟩,⟨⟨(R (R Z1119 u24 24) u30 30),Z5647,(R (R Z1119 u24 24) u30 30),(R (R Z1119 u24 24) u30 30)⟩,⟨(R (R Z2266 u12 12) u36 36),(R (R Z7551 u64 64) u108 108),(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,Z3067,(R (R Z4628 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4694 u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1172 u24 24),(R Z5688 u112 112),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u45 Z2385 45),(R (R (R Z7634 u24 24) u88 88) u92 92),(R u45 Z2385 45),(R u45 Z2385 45)⟩,(R (R u62 (R (R (R Z3182 u30 30) u46 46) u61 61) 62) u64 64)⟩,⟨⟨(R u65 Z233 65),(R (R (R Z4877 u39 39) u72 72) u103 103),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1415,(R (R (R Z5831 u39 39) u103 103) u112 112),Z1415,Z1415⟩,(R u113 Z2613 113),Z3512⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R (R Z5446 u39 39) u103 103),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1756,(R Z6448 u64 64),Z1756,Z1756⟩,Z2805,Z3797⟩,⟨⟨Z979,Z5571,Z979,Z979⟩,⟨(R u109 Z2116 109),(R (R Z6974 u24 24) u88 88),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R Z2994 u126 126),(R (R Z4391 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4799 u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1287 93),(R (R (R Z5725 u39 39) u96 96) u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u113 Z2509 113),(R (R Z7662 u24 24) u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3263⟩,⟨⟨(R (R Z297 u72 72) u78 78),(R Z5322 u112 112),(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨(R u93 Z1486 93),(R Z5865 u112 112),(R u93 Z1486 93),(R u93 Z1486 93)⟩,Z2661,Z3613⟩,⟨⟨(R (R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30) u46 46),(R (R Z5482 u39 39) u103 103),(R (R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30) u46 46),(R (R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30) u46 46)⟩,⟨(R u100 Z1851 100),(R Z6516 u92 92),(R u100 Z1851 100),(R u100 Z1851 100)⟩,Z2841,Z3847⟩,⟨⟨Z1004,Z5597,Z1004,Z1004⟩,⟨(R Z2184 u108 108),(R (R Z7229 u24 24) u88 88),(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3029,(R Z4494 u112 112)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4823 u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1341,(R (R Z5746 u96 96) u112 112),Z1341,Z1341⟩,⟨(R u49 Z2526 49),(R (R Z7698 u92 92) u108 108),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3333⟩,⟨⟨(R u1 Z408 1),(R (R Z5391 u39 39) u103 103),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1566 29),(R Z6076 u108 108),(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u49 Z2688 49),Z3649⟩,⟨⟨Z894,Z5509,Z894,Z894⟩,⟨Z1924,(R Z6632 u108 108),Z1924,Z1924⟩,Z2887,Z3881⟩,⟨⟨(R u29 Z1044 29),(R (R Z5629 u39 39) u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2235,(R Z7351 u92 92),Z2235,Z2235⟩,Z3048,Z4600⟩⟩,⟨⟨⟨Z141,(R Z4846 u72 72),Z141,Z141⟩,⟨Z1370,(R Z5808 u112 112),Z1370,Z1370⟩,⟨Z2574,(R (R Z7753 u64 64) u108 108),Z2574,Z2574⟩,Z3417⟩,⟨⟨(R u76 Z499 76),(R (R Z5423 u39 39) u103 103),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6252 u92 92),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2757,Z3756⟩,⟨⟨Z934,(R Z5541 u96 96),Z934,Z934⟩,⟨Z1973,(R (R Z6806 u24 24) u88 88),Z1973,Z1973⟩,(R u62 Z2953 62),(R Z4024 u72 72)⟩,⟨⟨Z1138,(R Z5656 u96 96),Z1138,Z1138⟩,⟨(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61),(R (R Z7570 u24 24) u88 88),(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61),(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61)⟩,(R Z3075 u64 64),(R (R (R Z4632 u39 39) u103 103) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4705 u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1193,Z5695,Z1193,Z1193⟩,⟨(R u109 (R u79 Z2424 79) 109),(R (R (R Z7638 u24 24) u88 88) u92 92),(R u109 (R u79 Z2424 79) 109),(R u109 (R u79 Z2424 79) 109)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u14 Z255 14),(R (R (R Z4882 u39 39) u72 72) u103 103),(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1422,Z5840,Z1422,Z1422⟩,(R u113 Z2617 113),Z3525⟩,⟨⟨(R u76 Z548 76),Z5453,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R (R Z1786 u36 36) u39 39),(R (R Z6464 u24 24) u88 88),(R (R Z1786 u36 36) u39 39),(R (R Z1786 u36 36) u39 39)⟩,Z2817,Z3813⟩,⟨⟨Z984,Z5576,Z984,Z984⟩,⟨Z2133,(R (R Z6978 u24 24) u88 88),Z2133,Z2133⟩,Z2999,Z4422⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4805 u39 39) u72 72) u103 103),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1304,(R (R (R Z5729 u39 39) u96 96) u103 103),Z1304,Z1304⟩,⟨(R u113 Z2513 113),(R (R (R Z7666 u24 24) u64 64) u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,(R (R (R Z3314 u96 96) u112 112) u126 126)⟩,⟨⟨(R u79 Z340 79),(R Z5335 u112 112),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u93 Z1492 93),Z5980,(R u93 Z1492 93),(R u93 Z1492 93)⟩,Z2665,Z3617⟩,⟨⟨(R u80 (R u79 Z758 79) 80),(R (R Z5487 u39 39) u103 103),(R u80 (R u79 Z758 79) 80),(R u80 (R u79 Z758 79) 80)⟩,⟨(R u100 Z1860 100),(R (R Z6532 u64 64) u92 92),(R u100 Z1860 100),(R u100 Z1860 100)⟩,(R (R Z2862 u24 24) u64 64),Z3860⟩,⟨⟨(R Z1014 u24 24),(R Z5604 u96 96),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R Z2188 u108 108),(R (R Z7277 u64 64) u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3033,(R (R (R Z4521 u39 39) u96 96) u103 103)⟩⟩,⟨⟨⟨Z113,(R Z4829 u72 72),Z113,Z113⟩,⟨Z1351,(R (R Z5789 u39 39) u103 103),Z1351,Z1351⟩,⟨(R u49 Z2531 49),(R Z7706 u92 92),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3340⟩,⟨⟨(R u65 Z446 65),(R (R Z5396 u39 39) u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1592 93),Z6184,(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u113 Z2714 113),Z3675⟩,⟨⟨Z920,Z5520,Z920,Z920⟩,⟨Z1937,(R (R Z6652 u64 64) u108 108),Z1937,Z1937⟩,(R Z2891 u88 88),Z3886⟩,⟨⟨(R u93 Z1076 93),Z5634,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z2239 u108 108),(R Z7500 u64 64),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3052,Z4608⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),(R (R Z4852 u72 72) u96 96),(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨Z1383,Z5815,Z1383,Z1383⟩,⟨(R u49 Z2578 49),(R Z7799 u108 108),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3451⟩,⟨⟨(R Z510 u78 78),Z5430,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6272,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2772,Z3762⟩,⟨⟨Z945,Z5555,Z945,Z945⟩,⟨Z2030,(R (R (R Z6822 u24 24) u88 88) u108 108),Z2030,Z2030⟩,(R u62 Z2963 62),(R Z4036 u72 72)⟩,⟨⟨(R Z1142 u88 88),(R Z5662 u96 96),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u109 Z2316 109),(R (R Z7576 u24 24) u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3089,(R (R Z4640 u39 39) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4656 u112 112),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1147 u88 88),Z5679,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 Z2323 109),(R Z7590 u108 108),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R (R Z3104 u92 92) u108 108)⟩,⟨⟨(R u100 (R u76 Z187 76) 100),(R (R (R Z4868 u39 39) u72 72) u103 103),(R u100 (R u76 Z187 76) 100),(R u100 (R u76 Z187 76) 100)⟩,⟨(R Z1407 u92 92),(R (R Z5822 u39 39) u103 103),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u49 Z2590 49),(R Z7814 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3458⟩,⟨⟨(R Z536 u12 12),Z5436,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R Z1736 u36 36),(R Z6408 u92 92),(R Z1736 u36 36),(R Z1736 u36 36)⟩,(R Z2782 u126 126),Z3769⟩,⟨⟨Z960,(R (R (R Z5561 u39 39) u103 103) u112 112),Z960,Z960⟩,⟨(R u100 Z2068 100),(R Z6862 u64 64),(R u100 Z2068 100),(R u100 Z2068 100)⟩,Z2976,Z4288⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4784 u72 72),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1199 u88 88),Z5704,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R Z7644 u24 24) u88 88),(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64)⟩,Z3244⟩,⟨⟨(R u14 Z264 14),(R Z4891 u72 72),(R u14 Z264 14),(R u14 Z264 14)⟩,⟨(R Z1436 u12 12),Z5847,(R Z1436 u12 12),(R Z1436 u12 12)⟩,Z2650,Z3572⟩,⟨⟨(R u79 Z557 79),(R (R Z5473 u39 39) u103 103),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u100 Z1800 100),(R (R Z6484 u24 24) u88 88),(R u100 Z1800 100),(R u100 Z1800 100)⟩,Z2831,Z3824⟩,⟨⟨Z991,Z5585,Z991,Z991⟩,⟨Z2152,(R (R (R Z7107 u24 24) u88 88) u92 92),Z2152,Z2152⟩,Z3016,(R Z4452 u112 112)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4812 u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1321,(R Z5735 u96 96),Z1321,Z1321⟩,⟨(R u113 Z2518 113),(R (R Z7676 u24 24) u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3321⟩,⟨⟨Z360,(R Z5347 u112 112),Z360,Z360⟩,⟨(R u93 Z1531 93),Z6016,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u100 Z2671 100),Z3633⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5496,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R u100 Z1869 100) u108 108),Z6560,(R (R u100 Z1869 100) u108 108),(R (R u100 Z1869 100) u108 108)⟩,Z2869,Z3874⟩,⟨⟨(R (R Z1036 u88 88) u92 92),Z5621,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z2198,(R (R Z7335 u24 24) u88 88),Z2198,Z2198⟩,Z3041,(R (R Z4536 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4835 u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1356 u92 92),(R (R Z5795 u39 39) u103 103),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u113 Z2552 113),(R (R Z7716 u92 92) u108 108),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3357⟩,⟨⟨(R u14 Z466 14),(R Z5408 u112 112),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R (R (R Z1628 u24 24) u30 30) u64 64),Z6212,(R (R (R Z1628 u24 24) u30 30) u64 64),(R (R (R Z1628 u24 24) u30 30) u64 64)⟩,(R u62 Z2736 62),Z3726⟩,⟨⟨Z926,Z5526,Z926,Z926⟩,⟨Z1962,Z6704,Z1962,Z1962⟩,(R u113 Z2928 113),(R (R Z4006 u72 72) u96 96)⟩,⟨⟨Z1095,(R Z5643 u112 112),Z1095,Z1095⟩,⟨Z2248,(R (R (R Z7511 u24 24) u64 64) u88 88),Z2248,Z2248⟩,Z3061,(R (R Z4623 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4676 u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1169 u24 24),(R (R Z5683 u39 39) u103 103),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R (R (R Z2381 u78 78) u112 112) u126 126),(R Z7622 u64 64),(R (R (R Z2381 u78 78) u112 112) u126 126),(R (R (R Z2381 u78 78) u112 112) u126 126)⟩,(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64)⟩,⟨⟨(R u65 Z226 65),(R Z4873 u72 72),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1411 u92 92),(R (R Z5827 u39 39) u103 103),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u113 Z2604 113),(R (R Z7831 u64 64) u108 108),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3498⟩,⟨⟨(R u76 Z541 76),Z5442,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u100 Z1752 100),Z6432,(R u100 Z1752 100),(R u100 Z1752 100)⟩,Z2787,Z3793⟩,⟨⟨Z969,(R Z5567 u112 112),Z969,Z969⟩,⟨(R u45 Z2096 45),(R (R Z6947 u24 24) u88 88),(R u45 Z2096 45),(R u45 Z2096 45)⟩,Z2988,(R (R Z4340 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4795 u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u29 Z1266 29),(R Z5721 u96 96),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u113 Z2506 113),(R (R (R Z7659 u24 24) u64 64) u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3259⟩,⟨⟨Z292,(R Z4902 u72 72),Z292,Z292⟩,⟨(R (R (R u29 (R Z1483 u13 13) 29) u30 30) u61 61),(R Z5856 u112 112),(R (R (R u29 (R Z1483 u13 13) 29) u30 30) u61 61),(R (R (R u29 (R Z1483 u13 13) 29) u30 30) u61 61)⟩,(R Z2654 u36 36),Z3591⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z5478,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u100 Z1847 100),(R Z6500 u92 92),(R u100 Z1847 100),(R u100 Z1847 100)⟩,(R Z2838 u103 103),Z3842⟩,⟨⟨Z998,Z5592,Z998,Z998⟩,⟨Z2171,(R (R (R Z7117 u24 24) u64 64) u88 88),Z2171,Z2171⟩,Z3023,Z4487⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R Z4818 u39 39) u72 72) u103 103),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1328 u30 30),(R Z5740 u96 96),(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨(R u49 Z2523 49),(R (R (R Z7684 u24 24) u64 64) u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3327⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R Z5368 u96 96) u112 112),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u29 Z1555 29),Z6036,(R u29 Z1555 29),(R u29 Z1555 29)⟩,Z2676,Z3642⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5502 u112 112),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u109 Z1906 109),Z6596,(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2878,Z3878⟩,⟨⟨(R (R Z1040 u88 88) u92 92),(R (R Z5626 u39 39) u103 103),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z2212,(R Z7344 u92 92),Z2212,Z2212⟩,Z3045,Z4596⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4842 u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1360,Z5804,Z1360,Z1360⟩,⟨(R u113 Z2556 113),(R (R Z7732 u64 64) u92 92),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3395⟩,⟨⟨(R u76 Z488 76),Z5418,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1659,(R Z6232 u64 64),Z1659,Z1659⟩,(R u62 Z2749 62),Z3735⟩,⟨⟨Z931,Z5531,Z931,Z931⟩,⟨Z1968,Z6766,Z1968,Z1968⟩,Z2942,(R (R (R Z4019 u39 39) u72 72) u103 103)⟩,⟨⟨(R (R Z1121 u24 24) u30 30),Z5649,(R (R Z1121 u24 24) u30 30),(R (R Z1121 u24 24) u30 30)⟩,⟨(R (R Z2267 u12 12) u36 36),(R Z7556 u64 64),(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,Z3068,(R (R (R Z4629 u39 39) u103 103) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4696 u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1173 u24 24),Z5689,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u45 Z2394 45),(R (R (R Z7635 u24 24) u88 88) u92 92),(R u45 Z2394 45),(R u45 Z2394 45)⟩,(R u62 (R (R (R Z3183 u30 30) u46 46) u61 61) 62)⟩,⟨⟨(R Z244 u77 77),(R (R (R (R Z4878 u39 39) u72 72) u103 103) u112 112),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1417,(R (R Z5832 u39 39) u103 103),Z1417,Z1417⟩,(R u113 Z2614 113),Z3517⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z5447,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1763,(R (R (R Z6452 u24 24) u88 88) u92 92),Z1763,Z1763⟩,Z2809,Z3799⟩,⟨⟨Z980,(R Z5572 u112 112),Z980,Z980⟩,⟨(R u109 Z2121 109),(R (R (R Z6975 u24 24) u88 88) u108 108),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R Z2995 u126 126),Z4395⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4800 u72 72),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1292 93),(R (R (R Z5726 u39 39) u96 96) u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u113 Z2510 113),(R (R Z7663 u24 24) u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3295⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z5324,(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨(R u93 Z1488 93),(R Z5867 u112 112),(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u100 Z2662 100),Z3614⟩,⟨⟨(R (R (R u14 (R Z696 u13 13) 14) u30 30) u46 46),(R (R (R Z5483 u39 39) u103 103) u112 112),(R (R (R u14 (R Z696 u13 13) 14) u30 30) u46 46),(R (R (R u14 (R Z696 u13 13) 14) u30 30) u46 46)⟩,⟨(R u100 Z1854 100),(R Z6520 u92 92),(R u100 Z1854 100),(R u100 Z1854 100)⟩,Z2843,Z3850⟩,⟨⟨Z1005,(R Z5599 u96 96),Z1005,Z1005⟩,⟨(R Z2185 u108 108),(R (R (R Z7231 u24 24) u88 88) u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3030,(R Z4496 u112 112)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4825 u72 72),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1342,(R Z5747 u96 96),Z1342,Z1342⟩,⟨(R u49 Z2527 49),(R Z7702 u92 92),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3335⟩,⟨⟨(R u1 Z414 1),(R (R (R Z5392 u39 39) u103 103) u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u29 Z1568 29),Z6092,(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u49 Z2693 49),Z3661⟩,⟨⟨Z905,(R (R Z5513 u39 39) u103 103),Z905,Z905⟩,⟨Z1928,(R Z6636 u108 108),Z1928,Z1928⟩,(R Z2888 u88 88),Z3882⟩,⟨⟨(R u29 Z1057 29),(R (R Z5631 u39 39) u103 103),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R Z2236 u108 108),(R Z7376 u64 64),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3049,(R Z4602 u112 112)⟩⟩,⟨⟨⟨Z147,(R Z4848 u72 72),Z147,Z147⟩,⟨Z1380,(R Z5810 u112 112),Z1380,Z1380⟩,⟨Z2575,(R Z7775 u64 64),Z2575,Z2575⟩,Z3427⟩,⟨⟨(R u76 Z500 76),(R Z5426 u112 112),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6256,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2763,Z3758⟩,⟨⟨Z936,(R (R Z5551 u39 39) u103 103),Z936,Z936⟩,⟨Z1974,Z6809,Z1974,Z1974⟩,(R u62 Z2958 62),(R Z4027 u72 72)⟩,⟨⟨Z1139,(R (R Z5658 u96 96) u112 112),Z1139,Z1139⟩,⟨(R u109 Z2313 109),(R (R (R Z7571 u24 24) u88 88) u108 108),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3079,(R (R Z4635 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4706 u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1195 u88 88),Z5697,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2440,(R (R (R Z7639 u24 24) u88 88) u92 92),Z2440,Z2440⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u14 Z258 14),(R (R Z4884 u72 72) u112 112),(R u14 Z258 14),(R u14 Z258 14)⟩,⟨Z1424,Z5842,Z1424,Z1424⟩,Z2626,Z3531⟩,⟨⟨(R u79 Z550 79),(R Z5455 u96 96),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R Z1788 u36 36) u39 39),(R (R (R Z6468 u24 24) u88 88) u108 108),(R (R Z1788 u36 36) u39 39),(R (R Z1788 u36 36) u39 39)⟩,Z2818,Z3814⟩,⟨⟨Z985,(R Z5577 u112 112),Z985,Z985⟩,⟨Z2136,(R (R (R Z6981 u24 24) u64 64) u88 88),Z2136,Z2136⟩,Z3005,(R Z4426 u96 96)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4806 u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1307,(R (R (R Z5731 u39 39) u96 96) u103 103),Z1307,Z1307⟩,⟨(R u113 Z2514 113),(R (R (R Z7667 u24 24) u88 88) u108 108),(R u113 Z2514 113),(R u113 Z2514 113)⟩,(R (R Z3315 u96 96) u112 112)⟩,⟨⟨(R u79 Z343 79),Z5339,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u93 Z1493 93),(R (R Z5984 u24 24) u88 88),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u100 Z2666 100),Z3618⟩,⟨⟨(R u80 (R u79 Z759 79) 80),(R Z5489 u112 112),(R u80 (R u79 Z759 79) 80),(R u80 (R u79 Z759 79) 80)⟩,⟨(R u100 Z1863 100),Z6536,(R u100 Z1863 100),(R u100 Z1863 100)⟩,(R (R Z2864 u24 24) u64 64),Z3861⟩,⟨⟨Z1018,(R Z5607 u96 96),Z1018,Z1018⟩,⟨Z2189,(R (R Z7320 u24 24) u88 88),Z2189,Z2189⟩,Z3034,(R (R (R Z4523 u39 39) u96 96) u103 103)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z4830 u39 39) u72 72) u103 103),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1352,(R (R Z5790 u39 39) u103 103),Z1352,Z1352⟩,⟨(R u49 Z2532 49),(R Z7710 u92 92),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3347⟩,⟨⟨(R u65 Z447 65),Z5397,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 (R u79 Z1593 79) 93),(R (R Z6188 u24 24) u88 88),(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,(R u113 Z2719 113),Z3708⟩,⟨⟨Z921,(R Z5521 u96 96),Z921,Z921⟩,⟨Z1940,Z6660,Z1940,Z1940⟩,(R Z2892 u88 88),(R (R Z3942 u39 39) u103 103)⟩,⟨⟨(R u93 Z1077 93),Z5637,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z2240 u108 108),(R (R (R Z7501 u24 24) u88 88) u92 92),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3054,Z4612⟩⟩,⟨⟨⟨(R u76 Z175 76),(R (R (R Z4854 u72 72) u96 96) u112 112),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1401,(R (R Z5817 u39 39) u103 103),Z1401,Z1401⟩,⟨(R u49 Z2579 49),(R Z7801 u108 108),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3452⟩,⟨⟨Z532,Z5431,Z532,Z532⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6284,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2773,Z3763⟩,⟨⟨Z953,Z5556,Z953,Z953⟩,⟨Z2044,(R (R Z6823 u24 24) u88 88),Z2044,Z2044⟩,(R u62 Z2964 62),(R Z4038 u72 72)⟩,⟨⟨(R Z1143 u88 88),(R (R Z5672 u39 39) u103 103),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 Z2318 109),(R (R (R Z7577 u24 24) u64 64) u88 88),(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R Z3100 u92 92),(R (R Z4647 u39 39) u103 103)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24215 ok24215)
