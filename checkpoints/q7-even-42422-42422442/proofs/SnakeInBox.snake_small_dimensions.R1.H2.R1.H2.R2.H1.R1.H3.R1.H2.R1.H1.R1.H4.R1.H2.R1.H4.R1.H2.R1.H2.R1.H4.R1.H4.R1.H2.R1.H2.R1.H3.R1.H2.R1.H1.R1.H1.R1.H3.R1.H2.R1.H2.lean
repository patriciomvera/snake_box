import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s31209 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141304224686305) (lf 1153035866970128452) (lf 57349)) (node (lf 15637733513) (lf 98966985883700) (lf 15637733513) (lf 15637733513)) (node (lf 1646665) (lf 1134993975838097438) (lf 1646665) (lf 1646665)) (node (lf 16443547845) (lf 16846225512) (lf 16443547845) (lf 16443547845))) (node (node (lf 9740205138888510980100) (lf 3522861) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1974445) (lf 6641611572038928285712) (lf 1974445) (lf 1974445)) (node (lf 61028197523471) (lf 8265096207105371308084) (lf 61028197523471) (lf 61028197523471)) (node (lf 62129722466349) (lf 8781713103371979554824) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1187983) (lf 3211625) (lf 1187983) (lf 1187983)) (node (lf 66524816023605) (lf 112161729380396) (lf 66524816023605) (lf 66524816023605)) (node (lf 134704470204565) (lf 9150666041026793046100) (lf 134704470204565) (lf 134704470204565)) (node (lf 141303419347153) (lf 9076626824669780443150) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1302683) (lf 11678277678) (lf 1302683) (lf 1302683)) (node (lf 516151) (lf 14227767374) (lf 516151) (lf 516151)) (node (lf 6510338079) (lf 1130494776001740822) (lf 6510338079) (lf 6510338079)) (node (lf 7986667575) (lf 134150485868566) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1335435) (lf 3293443) (lf 129755660517446) (lf 1335435)) (node (lf 11745452171) (lf 1008916278633300040) (lf 11745452171) (lf 11745452171)) (node (lf 128106595147913) (lf 1135001672419491884) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638257863) (lf 140754334629998) (lf 15638257863) (lf 15638257863))) (node (node (lf 9597722763) (lf 3375425) (lf 9597722763) (lf 9597722763)) (node (lf 16308920467) (lf 9297969740255699828752) (lf 16308920467) (lf 16308920467)) (node (lf 53331750395977) (lf 9150503894947532996662) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104396091597) (lf 1153012773467504652) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 7748434236364146507923) (lf 3195253) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16711622837) (lf 123156980039726) (lf 16711622837) (lf 16711622837)) (node (lf 135804653068487) (lf 936833943771676680) (lf 135804653068487) (lf 135804653068487)) (node (lf 16577880243) (lf 130851414065166) (lf 16577880243) (lf 16577880243))) (node (node (lf 1843359) (lf 13690830915) (lf 1843359) (lf 1843359)) (node (lf 175926223011896) (lf 136354475212896) (lf 175926223011896) (lf 175926223011896)) (node (lf 193520556802128) (lf 16845668388) (lf 193520556802128) (lf 193520556802128)) (node (lf 66528440393833) (lf 134151425392676) (lf 66528440393833) (lf 66528440393833)))) (node (node (node (lf 13221568645) (lf 3408145) (lf 9003083079038570184784) (lf 13221568645)) (node (lf 15906218155) (lf 1135024766928781398) (lf 15906218155) (lf 15906218155)) (node (lf 15772246155) (lf 918829986730311726) (lf 15772246155) (lf 15772246155)) (node (lf 136905372803303) (lf 7305649318299359805448) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 918828891648401546) (lf 3391821) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 134702859460773) (lf 7822338300747308433424) (lf 134702859460773) (lf 134702859460773)) (node (lf 132505178579089) (lf 963875879145553984) (lf 132505178579089) (lf 132505178579089)) (node (lf 7584210991) (lf 17181016076) (lf 7584210991) (lf 7584210991))) (node (node (lf 47832447049751) (lf 3359103) (lf 47832447049751) (lf 47832447049751)) (node (lf 2056381) (lf 109963377180726) (lf 2056381) (lf 2056381)) (node (lf 1810643) (lf 10403020812) (lf 1810643) (lf 1810643)) (node (lf 112434676543674628493180980) (lf 134150351650836) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 29140078338053) (lf 15033983072) (lf 29140078338053) (lf 29140078338053)) (node (lf 1613893) (lf 7895990176750040891422) (lf 1613893) (lf 1613893)) (node (lf 1892581) (lf 1130538757541249062) (lf 1892581) (lf 1892581)) (node (lf 1153058410315284712) (lf 135251071254566) (lf 1153058410315284712) (lf 1153058410315284712)))) (node (node (node (lf 2617434119) (lf 3178789) (lf 9003074085033454960744) (lf 2617434119)) (node (lf 11745419407) (lf 136349106503696) (lf 11745419407) (lf 11745419407)) (node (lf 114912724033677) (lf 7527136372163099492404) (lf 114912724033677) (lf 114912724033677)) (node (lf 1925227) (lf 9002902895471056437256) (lf 1925227) (lf 1925227))) (node (node (lf 783705509597364358) (lf 3490139) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 65425170161703) (lf 100066161770526) (lf 65425170161703) (lf 65425170161703)) (node (lf 16309215443) (lf 1117004865827618892) (lf 16309215443) (lf 16309215443)) (node (lf 62129856946257) (lf 8559964868217642598414) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 100615985488007) (lf 810737552788455440) (lf 100615985488007) (lf 100615985488007)) (node (lf 4094074925) (lf 138551351017536) (lf 4094074925) (lf 4094074925)) (node (lf 6510321741) (lf 1130517865209397262) (lf 6510321741) (lf 6510321741)) (node (lf 139104664330421) (lf 7674728322658879438870) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10847144907794593103878) (lf 963877533244899358) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7822338331541218279556) (lf 7822284265248361283614) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7315726437) (lf 1130538759554515012) (lf 7315726437) (lf 7315726437)) (node (lf 141304224653533) (lf 134152767569976) (lf 141304224653533) (lf 141304224653533))))) (node (node (node (node (lf 548871) (lf 141303956250817) (lf 134153572876356) (lf 548871)) (node (lf 15637717129) (lf 900827140072210486) (lf 15637717129) (lf 15637717129)) (node (lf 57729796874311) (lf 9150666011339979096094) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449944167) (lf 16846323828) (lf 7449944167) (lf 7449944167))) (node (node (lf 1122439) (lf 3506479) (lf 1122439) (lf 1122439)) (node (lf 1974465) (lf 7527055287578597376016) (lf 1974465) (lf 1974465)) (node (lf 100949364644900102929432590) (lf 9298276004821570879540) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 110016382146554406048989228) (lf 1153055654153191432) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 14026940557) (lf 3342697) (lf 14026940557) (lf 14026940557)) (node (lf 106115288719541) (lf 123156845821996) (lf 106115288719541) (lf 106115288719541)) (node (lf 1098995421161226388) (lf 9298276037806919712880) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 17248952553) (lf 7674737325460087685134) (lf 17248952553) (lf 17248952553))) (node (node (lf 10551816850382935736334) (lf 13087703092) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12953575607) (lf 16643981390) (lf 12953575607) (lf 12953575607)) (node (lf 778319) (lf 1130517865746268182) (lf 778319) (lf 778319)) (node (lf 136905775440087) (lf 1153055655092715542) (lf 136905775440087) (lf 136905775440087)))) (node (node (node (lf 872488965) (lf 3449251) (lf 17181491270) (lf 872488965)) (node (lf 1417261) (lf 112163272900684) (lf 1417261) (lf 1417261)) (node (lf 128107132035209) (lf 8855256906177794457646) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040911015) (lf 6789032397843495747592) (lf 16040911015) (lf 16040911015))) (node (node (lf 13624270987) (lf 3506497) (lf 13624270987) (lf 13624270987)) (node (lf 64324987412501) (lf 8855256889685120040976) (lf 64324987412501) (lf 64324987412501)) (node (lf 53331750395921) (lf 1116992771199713334) (lf 53331750395921) (lf 53331750395921)) (node (lf 139104127590573) (lf 1153022669072302092) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1243022085866012676) (lf 3342711) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 516157) (lf 100067638165556) (lf 516157) (lf 516157)) (node (lf 999917328870719638) (lf 16845438984) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 66528306159669) (lf 1153049057485979662) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 1843345) (lf 639043) (lf 1843345) (lf 1843345)) (node (lf 17248559289) (lf 138555109113976) (lf 17248559289) (lf 17248559289)) (node (lf 141302345474257) (lf 1130537657895387172) (lf 141302345474257) (lf 141302345474257)) (node (lf 1693419988264583224) (lf 1153055656032239652) (lf 1693419988264583224) (lf 1693419988264583224)))) (node (node (node (lf 11074183301) (lf 3277077) (lf 129757942218856) (lf 11074183301)) (node (lf 15906349229) (lf 94567664025616) (lf 15906349229) (lf 15906349229)) (node (lf 44535388872717) (lf 954858784151945262) (lf 44535388872717) (lf 44535388872717)) (node (lf 16712016103) (lf 8707610875103090622472) (lf 16712016103) (lf 16712016103))) (node (node (lf 17043571204103) (lf 3359055) (lf 17043571204103) (lf 17043571204103)) (node (lf 9002857885867424759972) (lf 1080943082922950672) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 132506252353681) (lf 8855392024062220468288) (lf 132506252353681) (lf 132506252353681)) (node (lf 7449927727) (lf 1153051256375050252) (lf 7449927727) (lf 7449927727))) (node (node (lf 10671546515) (lf 3473791) (lf 10671546515) (lf 10671546515)) (node (lf 2056383) (lf 123157516910646) (lf 2056383) (lf 2056383)) (node (lf 1827027) (lf 1130537656284774412) (lf 1827027) (lf 1827027)) (node (lf 136905641320629) (lf 7305649325995941199894) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10773348927598900822020) (lf 16644333688) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 97926681079912863791333380) (lf 9297942726354516951070) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876131) (lf 936849882931986459) (lf 1876131) (lf 1876131)) (node (lf 1153058410315186360) (lf 107764488110136) (lf 1153058410315186360) (lf 1153058410315186360)))) (node (node (node (lf 13355786375) (lf 3309861) (lf 9003083094431732973676) (lf 13355786375)) (node (lf 16040452239) (lf 7084261372214724771856) (lf 16040452239) (lf 16040452239)) (node (lf 130305886822541) (lf 9298023803242437673012) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040960235) (lf 8707800026287440527368) (lf 16040960235) (lf 16040960235))) (node (node (lf 9346855575561) (lf 3408225) (lf 9346855575561) (lf 9346855575561)) (node (lf 135802505322663) (lf 10603839518) (lf 135802505322663) (lf 135802505322663)) (node (lf 1744981) (lf 8265105227498765598796) (lf 1744981) (lf 1744981)) (node (lf 1657386792662171728) (lf 1153003977508569102) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 1237141) (lf 918841536031588368) (lf 1237141) (lf 1237141)) (node (lf 16980123837) (lf 117661166649416) (lf 16980123837) (lf 16980123837)) (node (lf 8389369933) (lf 1130534357884059662) (lf 8389369933) (lf 8389369933)) (node (lf 9150688575524852891828) (lf 8781532967083465801750) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 15503581351) (lf 783720904101576748) (lf 15503581351) (lf 15503581351)) (node (lf 1630279) (lf 9298023791147809767454) (lf 1630279) (lf 1630279)) (node (lf 7852630117) (lf 1130531063107223622) (lf 7852630117) (lf 7852630117)) (node (lf 9445872513900345000124) (lf 8781695115361749106744) (lf 9445872513900345000124) (lf 9445872513900345000124))))) (node (node (node (node (lf 1204357) (lf 1157563659344150720) (lf 9003074065242245660740) (lf 1204357)) (node (lf 15637880969) (lf 900825483422752832) (lf 15637880969) (lf 15637880969)) (node (lf 44535120437257) (lf 810742496161595436) (lf 44535120437257) (lf 44535120437257)) (node (lf 7986864231) (lf 2097403) (lf 7986864231) (lf 7986864231))) (node (node (lf 13490004101) (lf 3424567) (lf 13490004101) (lf 13490004101)) (node (lf 3691421747) (lf 9150368766067990708240) (lf 3691421747) (lf 3691421747)) (node (lf 62127843434573) (lf 8855301946572114755638) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507057873101) (lf 8781289767206029213708) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 14026940553) (lf 3244399) (lf 14026940553) (lf 14026940553)) (node (lf 12953526455) (lf 98967723868206) (lf 12953526455) (lf 12953526455)) (node (lf 65426781003847) (lf 1130480481410842632) (lf 65426781003847) (lf 65426781003847)) (node (lf 1990771) (lf 9076689875064563744782) (lf 1990771) (lf 1990771))) (node (node (lf 86441664369572064459407374) (lf 12886237248) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12819226783) (lf 131955623329876) (lf 12819226783) (lf 12819226783)) (node (lf 15101321375) (lf 1130537656955863062) (lf 15101321375) (lf 15101321375)) (node (lf 135805189939383) (lf 107763145932836) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 1409392645) (lf 3178761) (lf 127557308317776) (lf 1409392645)) (node (lf 59926403915789) (lf 116561319460942) (lf 59926403915789) (lf 59926403915789)) (node (lf 1044949476249747592) (lf 864786791201767470) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 9076870068535266164902) (lf 6789041405042750504968) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 24740152582149) (lf 3293509) (lf 24740152582149) (lf 24740152582149)) (node (lf 64325524299797) (lf 7822284257551779889168) (lf 64325524299797) (lf 64325524299797)) (node (lf 62127843385361) (lf 9150485886046581620800) (lf 62127843385361) (lf 62127843385361)) (node (lf 9298240007368016167084) (lf 114358605185036) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 117110136283283) (lf 3219847) (lf 117110136283283) (lf 117110136283283)) (node (lf 516139) (lf 12080234548) (lf 516139) (lf 516139)) (node (lf 9076798001593970114710) (lf 1130538755527983112) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727597867061) (lf 101165002326036) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 319523) (lf 14227767363) (lf 319523) (lf 319523)) (node (lf 565315) (lf 8855211861385427648542) (lf 565315) (lf 565315)) (node (lf 1153045214564942032) (lf 1130511269750145062) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 136905775554745) (lf 108862791794726) (lf 136905775554745) (lf 136905775554745)))) (node (node (node (lf 1105927) (lf 3293463) (lf 17181769832) (lf 1105927)) (node (lf 1433647) (lf 105562780467216) (lf 1433647) (lf 1433647)) (node (lf 100344827939109294114947084) (lf 1116988373153202222) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 136904835899593) (lf 9002839845076273135624) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 25840603750411) (lf 3244369) (lf 25840603750411) (lf 25840603750411)) (node (lf 9002857885867424645268) (lf 9150539902853831098384) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1080987069898653840) (lf 9298276011418640646208) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 132507192058031) (lf 81373390077966) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 12282224791) (lf 10939924496) (lf 12282224791) (lf 12282224791)) (node (lf 1400987) (lf 109964048269376) (lf 1400987) (lf 1400987)) (node (lf 1728715) (lf 1130484879860072462) (lf 1728715) (lf 1728715)) (node (lf 139104933028069) (lf 7305658333195195957270) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12148056197) (lf 16912449603) (lf 12148056197) (lf 12148056197)) (node (lf 125907840344261) (lf 9150395795362336374814) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892515) (lf 1130537659237564472) (lf 1892515) (lf 1892515)) (node (lf 2056427) (lf 114361557975096) (lf 2056427) (lf 2056427)))) (node (node (node (lf 11208417415) (lf 3227943) (lf 11208417415) (lf 11208417415)) (node (lf 16174669997) (lf 9297870661063897497616) (lf 16174669997) (lf 16174669997)) (node (lf 8707854109071898132620) (lf 918833285265195060) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15772246187) (lf 127552476479496) (lf 15772246187) (lf 15772246187))) (node (node (lf 1224988445433233416) (lf 3514795) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 9076653869361651925142) (lf 131951999451166) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12544308438262509879364) (lf 1080980466318344270) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 141303419363561) (lf 7231871352502177021966) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 12416376969) (lf 1080971122617221136) (lf 12416376969) (lf 12416376969)) (node (lf 1135012671898681516) (lf 138551887888456) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 14832804045) (lf 698140415546802196) (lf 14832804045) (lf 14832804045)) (node (lf 8121147507) (lf 8707754997987748134934) (lf 8121147507) (lf 8121147507))) (node (node (lf 127005875364007) (lf 864786796906020910) (lf 127005875364007) (lf 127005875364007)) (node (lf 127008023060679) (lf 8855355976573503766558) (lf 127008023060679) (lf 127008023060679)) (node (lf 6778560549) (lf 140754334302278) (lf 6778560549) (lf 6778560549)) (node (lf 210014640652382) (lf 1153055657374416952) (lf 210014640652382) (lf 210014640652382))))) (node (node (node (node (lf 1204359) (lf 3187075) (lf 114362497499206) (lf 1204359)) (node (lf 90068884478223274941366282) (lf 918844286085726280) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 128106595147973) (lf 918828887218683948) (lf 128106595147973) (lf 128106595147973)) (node (lf 7986798631) (lf 1130534364192292972) (lf 7986798631) (lf 7986798631))) (node (node (lf 1138699) (lf 3359035) (lf 1138699) (lf 1138699)) (node (lf 12148170899) (lf 810727102998806544) (lf 12148170899) (lf 12148170899)) (node (lf 44535523123217) (lf 9150485880549023481910) (lf 44535523123217) (lf 44535523123217)) (node (lf 130307900154029) (lf 7674512144379207122956) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 12013707411) (lf 3408241) (lf 12013707411) (lf 12013707411)) (node (lf 16711622839) (lf 112161863598126) (lf 16711622839) (lf 16711622839)) (node (lf 12618104422856248672278) (lf 1130493675550572552) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16577896691) (lf 9002947934765865107470) (lf 16577896691) (lf 16577896691))) (node (node (lf 14966579343) (lf 13422362691) (lf 14966579343) (lf 14966579343)) (node (lf 1441187619047702584) (lf 131955757547606) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1585320401457348688) (lf 747687708499165220) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 9150697582724241866934) (lf 114360215797796) (lf 9150697582724241866934) (lf 9150697582724241866934)))) (node (node (node (lf 4630683653) (lf 3326217) (lf 135253889826896) (lf 4630683653)) (node (lf 11068532865973856059404) (lf 131954482479182) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 7181279307) (lf 8855301942174068244526) (lf 7181279307) (lf 7181279307)) (node (lf 13282160193960349040712) (lf 6124994647185017716744) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 112711552835717) (lf 3342663) (lf 112711552835717) (lf 112711552835717)) (node (lf 99517816152213) (lf 900799095546380304) (lf 99517816152213) (lf 99517816152213)) (node (lf 132505178579145) (lf 8855355995265201438784) (lf 132505178579145) (lf 132505178579145)) (node (lf 9298240007367613317292) (lf 1153035863212032012) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 954862087049461892) (lf 3441021) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1564861) (lf 131953475846196) (lf 1564861) (lf 1564861)) (node (lf 778315) (lf 1130484879725854732) (lf 778315) (lf 778315)) (node (lf 68727329169461) (lf 9002947938064399990804) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1368227) (lf 14362001475) (lf 1368227) (lf 1368227)) (node (lf 1614019) (lf 6715398556030482104350) (lf 1614019) (lf 1614019)) (node (lf 827427) (lf 1130531060959739942) (lf 827427) (lf 827427)) (node (lf 141303956283625) (lf 1153035864956862502) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 4764803079) (lf 3440927) (lf 17181818990) (lf 4764803079)) (node (lf 11142112669538808283150) (lf 116557896908816) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 130305886871749) (lf 9150666020136072118318) (lf 130305886871749) (lf 130305886871749)) (node (lf 16712081641) (lf 8707745983091911983112) (lf 16712081641) (lf 16712081641))) (node (node (lf 96217938911371) (lf 3424599) (lf 96217938911371) (lf 96217938911371)) (node (lf 31339772698647) (lf 9298275985030361579536) (lf 31339772698647) (lf 31339772698647)) (node (lf 5704933395) (lf 9298239987019668127816) (lf 5704933395) (lf 5704933395)) (node (lf 131957436235950) (lf 7231799294908138962958) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 14429905047) (lf 878288798419763216) (lf 14429905047) (lf 14429905047)) (node (lf 1548349) (lf 117660629778496) (lf 1548349) (lf 1548349)) (node (lf 1663131) (lf 1130494775464869902) (lf 1663131) (lf 1663131)) (node (lf 136905641205941) (lf 7305739397988488773654) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 8412526040113556504708) (lf 900827138461597726) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125907571875973) (lf 9150404802561591132190) (lf 125907571875973) (lf 125907571875973)) (node (lf 1990851) (lf 13154607172) (lf 1990851) (lf 1990851)) (node (lf 1711436585126035516) (lf 9002947957855609290808) (lf 1711436585126035516) (lf 1711436585126035516)))) (node (node (node (lf 40133315338247) (lf 3309867) (lf 40133315338247) (lf 40133315338247)) (node (lf 16174817455) (lf 774698305979777040) (lf 16174817455) (lf 16174817455)) (node (lf 44535523106831) (lf 9298077846437966217268) (lf 44535523106831) (lf 44535523106831)) (node (lf 68726792478765) (lf 135249057988616) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 79724190736521) (lf 3228003) (lf 79724190736521) (lf 79724190736521)) (node (lf 1515577) (lf 98967589650476) (lf 1515577) (lf 1515577)) (node (lf 117112149942421) (lf 1135039055815114830) (lf 117112149942421) (lf 117112149942421)) (node (lf 16175194321) (lf 9076545759876487626766) (lf 16175194321) (lf 16175194321))) (node (node (lf 101165137297544) (lf 13087522846) (lf 101165137297544) (lf 101165137297544)) (node (lf 4362592287) (lf 123158993305676) (lf 4362592287) (lf 4362592287)) (node (lf 1826911) (lf 16845537300) (lf 1826911) (lf 1826911)) (node (lf 66528440148023) (lf 8560226081394077073430) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 15637733541) (lf 1008901984982138926) (lf 15637733541) (lf 15637733541)) (node (lf 963880284776317062) (lf 963857187447881758) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15638241445) (lf 1071971070926241872) (lf 15638241445) (lf 15638241445)) (node (lf 1720439936224313406) (lf 1153030369411907652) (lf 1720439936224313406) (lf 1720439936224313406)))))) (node (node (node (node (node (lf 155653) (lf 141304224686273) (lf 127556503011396) (lf 155653)) (node (lf 1515685) (lf 1008905283517022260) (lf 1515685) (lf 1515685)) (node (lf 44535120453701) (lf 9150539910550412492830) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443547813) (lf 15838961772) (lf 16443547813) (lf 16443547813))) (node (node (lf 1188989884648439812) (lf 3359023) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 16174817453) (lf 6715398548333900709904) (lf 16174817453) (lf 16174817453)) (node (lf 100949364644900102929465414) (lf 9150593965840568942644) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 68726792429645) (lf 9003074032256896827400) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 14026940559) (lf 3228009) (lf 14026940559) (lf 14026940559)) (node (lf 1405189058262908980) (lf 11543363628) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 1098999269653364932) (lf 9298239993616737894484) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 17248952557) (lf 1153022669206519822) (lf 17248952557) (lf 17248952557))) (node (node (lf 1269907) (lf 13087653934) (lf 1269907) (lf 1269907)) (node (lf 4228243487) (lf 14362001486) (lf 4228243487) (lf 4228243487)) (node (lf 6376054863) (lf 1130504671606538262) (lf 6376054863) (lf 6376054863)) (node (lf 113038991888536552793096246) (lf 135249997512726) (lf 113038991888536552793096246) (lf 113038991888536552793096246)))) (node (node (node (lf 1597579) (lf 3318163) (lf 130855172161606) (lf 1597579)) (node (lf 15772016811) (lf 1080973874818842696) (lf 15772016811) (lf 15772016811)) (node (lf 128107132035269) (lf 7379508373079091216430) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638257831) (lf 1130538762775740532) (lf 15638257831) (lf 15638257831))) (node (node (lf 11476770955) (lf 3408193) (lf 11476770955) (lf 11476770955)) (node (lf 8929043885775664726162) (lf 7084369458605781860368) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 62127843418185) (lf 9298077847537477845046) (lf 62127843418185) (lf 62127843418185)) (node (lf 139104396091565) (lf 7674674273965792755724) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1220629) (lf 3277173) (lf 1220629) (lf 1220629)) (node (lf 16711688377) (lf 131953073193006) (lf 16711688377) (lf 16711688377)) (node (lf 122609976533143) (lf 1130517864806744072) (lf 122609976533143) (lf 122609976533143)) (node (lf 16309182643) (lf 134149948997646) (lf 16309182643) (lf 16309182643))) (node (node (lf 12953313425) (lf 13691805772) (lf 12953313425) (lf 12953313425)) (node (lf 1581247) (lf 138553498501216) (lf 1581247) (lf 1581247)) (node (lf 141302345490641) (lf 1130531060825522212) (lf 141302345490641) (lf 141302345490641)) (node (lf 66528440393785) (lf 135250937036836) (lf 66528440393785) (lf 66528440393785)))) (node (node (node (lf 10000375941) (lf 3457297) (lf 1153052360450097232) (lf 10000375941)) (node (lf 12684992677) (lf 1080987068958376032) (lf 12684992677) (lf 12684992677)) (node (lf 1053954476615417994) (lf 7822338317239982850094) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 132506789404873) (lf 9002749773083725561864) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 918828891648401540) (lf 3457357) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 134702859460757) (lf 8855355968876922372112) (lf 134702859460757) (lf 134702859460757)) (node (lf 132506252353737) (lf 1008911876090347584) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129856700463) (lf 9003056020057410568204) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 10256777044239291965458) (lf 3383707) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 1564851) (lf 112162400469046) (lf 1564851) (lf 1564851)) (node (lf 1810635) (lf 16845471756) (lf 1810635) (lf 1810635)) (node (lf 112434676557187076642734132) (lf 135249863294996) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 55528894341157) (lf 16107462768) (lf 55528894341157) (lf 55528894341157)) (node (lf 46734412161093) (lf 8264925058224903012382) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925349) (lf 140748629696550) (lf 1925349) (lf 1925349)) (node (lf 9445854497302812360888) (lf 17181229094) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 4764917767) (lf 3195173) (lf 9003083092232709718120) (lf 4764917767)) (node (lf 16040452263) (lf 138548129792016) (lf 16040452263) (lf 16040452263)) (node (lf 130306155323533) (lf 864790089736650804) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449976939) (lf 1153030365385375752) (lf 7449976939) (lf 7449976939))) (node (node (lf 783713206245908618) (lf 3539291) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 65424633159703) (lf 105563719991326) (lf 65424633159703) (lf 65424633159703)) (node (lf 14430134419) (lf 1135019264605536332) (lf 14430134419) (lf 14430134419)) (node (lf 62129856913489) (lf 8707538820807587446798) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 118209782210711) (lf 864780748316999696) (lf 118209782210711) (lf 118209782210711)) (node (lf 8389107765) (lf 112163608428616) (lf 8389107765) (lf 8389107765)) (node (lf 8389402717) (lf 16845488142) (lf 8389402717) (lf 8389402717)) (node (lf 9298276040563618513108) (lf 107762206408726) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10847144912192639614982) (lf 1080971123556745246) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8412634141899923931268) (lf 7896071241543333707806) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852597349) (lf 140754334285892) (lf 7852597349) (lf 7852597349)) (node (lf 141304224653501) (lf 135252279214136) (lf 141304224653501) (lf 141304224653501))))) (node (node (node (node (lf 77978150488493595035746308) (lf 141303419248833) (lf 135253084520516) (lf 77978150488493595035746308)) (node (lf 1515657) (lf 954870335600754742) (lf 1515657) (lf 1515657)) (node (lf 44535120453641) (lf 9298239963929923944478) (lf 44535120453641) (lf 44535120453641)) (node (lf 7986815079) (lf 16510050422) (lf 7986815079) (lf 7986815079))) (node (node (lf 13490004103) (lf 3522863) (lf 13490004103) (lf 13490004103)) (node (lf 1974417) (lf 783705505234534416) (lf 1974417) (lf 1974417)) (node (lf 1712209) (lf 7379562420672666271798) (lf 1712209) (lf 1712209)) (node (lf 110016824881924623630434348) (lf 6789041407241773760524) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 14026940557) (lf 3195245) (lf 14026940557) (lf 14026940557)) (node (lf 12416639157) (lf 131952938975276) (lf 12416639157) (lf 12416639157)) (node (lf 9003002017000365523092) (lf 137997836312584) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16175145169) (lf 108861181181966) (lf 16175145169) (lf 16175145169))) (node (node (lf 10551960965571011592206) (lf 12215148598) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12953575583) (lf 16912449614) (lf 12953575583) (lf 12953575583)) (node (lf 6375989279) (lf 16845553686) (lf 6375989279) (lf 6375989279)) (node (lf 136905775440055) (lf 91270471270436) (lf 136905775440055) (lf 136905775440055)))) (node (node (node (lf 1409359877) (lf 3482023) (lf 1153051260267364422) (lf 1409359877)) (node (lf 59926403964965) (lf 963882483530252364) (lf 59926403964965) (lf 59926403964965)) (node (lf 1044949476249747652) (lf 9150404811357684154414) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16577781959) (lf 76974940848136) (lf 16577781959) (lf 16577781959))) (node (node (lf 13624500363) (lf 3522881) (lf 13624500363) (lf 13624500363)) (node (lf 31339638464533) (lf 9150404794865009737744) (lf 31339638464533) (lf 31339638464533)) (node (lf 62127843418129) (lf 9150666024534118629430) (lf 62127843418129) (lf 62127843418129)) (node (lf 130307497500845) (lf 107761535320076) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10182981059645083369476) (lf 3424633) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 499755) (lf 105565196386356) (lf 499755) (lf 499755)) (node (lf 1108007568553951382) (lf 1130531058946473992) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 68727329415253) (lf 1153051256509267982) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1843393) (lf 1597518) (lf 1843393) (lf 1843393)) (node (lf 17248559289) (lf 6420241643651337650206) (lf 17248559289) (lf 17248559289)) (node (lf 15101305041) (lf 1130538757407031332) (lf 15101305041) (lf 15101305041)) (node (lf 1693419988130267192) (lf 107763280150566) (lf 1693419988130267192) (lf 1693419988130267192)))) (node (node (node (lf 13221666949) (lf 3293461) (lf 130857453863016) (lf 13221666949)) (node (lf 15906218125) (lf 95667175669776) (lf 15906218125) (lf 15906218125)) (node (lf 59928820162573) (lf 963865983540903982) (lf 59928820162573) (lf 59928820162573)) (node (lf 15638257865) (lf 9002758780282980319240) (lf 15638257865) (lf 15638257865))) (node (node (lf 25840603766799) (lf 3408207) (lf 25840603766799) (lf 25840603766799)) (node (lf 9002857885867424759956) (lf 1116971880478785552) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1080987069898653896) (lf 9150539929242110165056) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 7449731119) (lf 9003083041655174840332) (lf 7449731119) (lf 7449731119))) (node (node (lf 12282159251) (lf 3506559) (lf 12282159251) (lf 12282159251)) (node (lf 1466539) (lf 131953610063926) (lf 1466539) (lf 1466539)) (node (lf 1827019) (lf 1130538755796418572) (lf 1827019) (lf 1827019)) (node (lf 139104664576213) (lf 90170020102166) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 88255274414894044026257412) (lf 16643981379) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 97926681115941660810297348) (lf 7527082316872943042590) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925351) (lf 12349300792) (lf 1925351) (lf 1925351)) (node (lf 1153058410180968632) (lf 1153029269094957112) (lf 1153058410180968632) (lf 1153058410180968632)))) (node (node (node (lf 10134610055) (lf 3326245) (lf 1153056760509939822) (lf 10134610055)) (node (lf 8781505959233624260750) (lf 711647911196475408) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8707854109071898132676) (lf 8265042163909842763828) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906726091) (lf 8781587002582412951560) (lf 15906726091) (lf 15906726091))) (node (node (lf 44531361898509) (lf 3440993) (lf 44531361898509) (lf 44531361898509)) (node (lf 135801968320663) (lf 116558836432926) (lf 135801968320663) (lf 135801968320663)) (node (lf 64327135158341) (lf 8855401037858544992332) (lf 64327135158341) (lf 64327135158341)) (node (lf 1657386792662138960) (lf 7305649321597894688782) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 10134659209) (lf 107212048023568) (lf 10134659209) (lf 10134659209)) (node (lf 12685058221) (lf 123158724870216) (lf 12685058221) (lf 12685058221)) (node (lf 15101305045) (lf 1130538755930636302) (lf 15101305045) (lf 15101305045)) (node (lf 9298262528114529304756) (lf 7674737329858134196246) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 12282290311) (lf 864785697394393132) (lf 12282290311) (lf 12282290311)) (node (lf 47834058006599) (lf 918821190637289502) (lf 47834058006599) (lf 47834058006599)) (node (lf 7315693605) (lf 1130533262130511942) (lf 7315693605) (lf 7315693605)) (node (lf 9445872513899808129212) (lf 1153049060304551992) (lf 9445872513899808129212) (lf 9445872513899808129212))))) (node (node (node (node (lf 1335429) (lf 1157563658807279808) (lf 1153051260133146692) (lf 1335429)) (node (lf 1044936279761125512) (lf 105564055650368) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 57729259970569) (lf 9297969755648862617644) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449927751) (lf 1130533264412213352) (lf 7449927751) (lf 7449927751))) (node (node (lf 1187977) (lf 3178809) (lf 1187977) (lf 1187977)) (node (lf 3557187603) (lf 9297942718657935556624) (lf 3557187603) (lf 3557187603)) (node (lf 44535523155985) (lf 9150449851752004452406) (lf 44535523155985) (lf 44535523155985)) (node (lf 132507057873069) (lf 9002650696090946486284) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1712273) (lf 3285391) (lf 1712273) (lf 1712273)) (node (lf 136902151184567) (lf 100067235512366) (lf 136902151184567) (lf 136902151184567)) (node (lf 65426781003799) (lf 698136016694919176) (lf 65426781003799) (lf 65426781003799)) (node (lf 7986913395) (lf 114358739402766) (lf 7986913395) (lf 7986913395))) (node (node (lf 10671546511) (lf 12885450816) (lf 10671546511) (lf 10671546511)) (node (lf 864796144030826654) (lf 136353669906516) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 14967038111) (lf 1130538756467507222) (lf 14967038111) (lf 14967038111)) (node (lf 1117028513516142806) (lf 1153029267752779812) (lf 1117028513516142806) (lf 1117028513516142806)))) (node (node (node (lf 2483134469) (lf 3211529) (lf 129756331606096) (lf 2483134469)) (node (lf 11068316684945203691532) (lf 117660831105102) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1044949476249731208) (lf 7822284274044454305838) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1908841) (lf 8707502788712033533960) (lf 1908841) (lf 1908841))) (node (node (lf 42332338626565) (lf 3342661) (lf 42332338626565) (lf 42332338626565)) (node (lf 64324987297813) (lf 8855301925681393827856) (lf 64324987297813) (lf 64324987297813)) (node (lf 62128917192721) (lf 918839882334961728) (lf 62128917192721) (lf 62128917192721)) (node (lf 8855504637150434525356) (lf 8707800028486463782924) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 12147925125) (lf 3375485) (lf 12147925125) (lf 12147925125)) (node (lf 516123) (lf 116560312827956) (lf 516123) (lf 516123)) (node (lf 778333) (lf 140747891343368) (lf 778333) (lf 778333)) (node (lf 66528306044981) (lf 107762072190996) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 352291) (lf 14228676692) (lf 352291) (lf 352291)) (node (lf 581699) (lf 9150359766565317345310) (lf 581699) (lf 581699)) (node (lf 843877) (lf 1130512369261789222) (lf 843877) (lf 843877)) (node (lf 141303956300009) (lf 1153030367398641702) (lf 141303956300009) (lf 141303956300009)))) (node (node (node (lf 1006706695) (lf 3326231) (lf 135255768875116) (lf 1006706695)) (node (lf 61026049810471) (lf 109960827043856) (lf 61026049810471) (lf 61026049810471)) (node (lf 100344827939109294114897932) (lf 1135002771931119662) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16712016101) (lf 1153022668803866632) (lf 16712016101) (lf 16712016101))) (node (node (lf 25840603750407) (lf 3391829) (lf 25840603750407) (lf 25840603750407)) (node (lf 1499191) (lf 9298113855443775946768) (lf 1499191) (lf 1499191)) (node (lf 1080987069898621072) (lf 8855355999663247949896) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 131957436268774) (lf 6051207674188580175886) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 14429708439) (lf 9664225296) (lf 14429708439) (lf 14429708439)) (node (lf 2056363) (lf 112163071557696) (lf 2056363) (lf 2056363)) (node (lf 2056403) (lf 1130485979371716622) (lf 2056403) (lf 2056403)) (node (lf 139104933028053) (lf 7674593214670058078230) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 15369412773) (lf 16913031292) (lf 15369412773) (lf 15369412773)) (node (lf 112713432342661) (lf 9297969747952281223198) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990891) (lf 1130538758749208632) (lf 1990891) (lf 1990891)) (node (lf 2072701) (lf 8560226100085774745656) (lf 2072701) (lf 2072701)))) (node (node (node (lf 13355901063) (lf 3260711) (lf 13355901063) (lf 13355901063)) (node (lf 1581231) (lf 6420241635954756255760) (lf 1581231) (lf 1581231)) (node (lf 8707854107422429315212) (lf 8265060178308352278580) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9224444023324234301610) (lf 129751499767816) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1225023080250851340) (lf 3539297) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 9076626847213796245654) (lf 136350046027806) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12544200348022960848916) (lf 1117009263874179150) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 132507192074449) (lf 7305658328797149446158) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1220745) (lf 1135014318145765392) (lf 1220745) (lf 1220745)) (node (lf 1564735) (lf 13690847308) (lf 1564735) (lf 1564735)) (node (lf 16980353237) (lf 1130493676355878932) (lf 16980353237) (lf 16980353237)) (node (lf 8121147495) (lf 8781541974282720559126) (lf 8121147495) (lf 8121147495))) (node (node (lf 8486322024707295297670) (lf 900815587817930787) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 118210990497927) (lf 9150503881753393463326) (lf 118210990497927) (lf 118210990497927)) (node (lf 15906709733) (lf 13959913552) (lf 15906709733) (lf 15906709733)) (node (lf 210014640652350) (lf 1153056756886061112) (lf 210014640652350) (lf 210014640652350))))) (node (node (node (node (lf 1335431) (lf 3195139) (lf 8707800060372300988486) (lf 1335431)) (node (lf 11745468587) (lf 918844288233209928) (lf 11745468587) (lf 11745468587)) (node (lf 110514274869385) (lf 7896125292435443646508) (lf 110514274869385) (lf 110514274869385)) (node (lf 6912794663) (lf 1130537662727225452) (lf 6912794663) (lf 6912794663))) (node (node (lf 1006739467) (lf 3391803) (lf 1006739467) (lf 1006739467)) (node (lf 16308936883) (lf 7822230214356251344912) (lf 16308936883) (lf 16308936883)) (node (lf 62128917192783) (lf 9298059833138968330294) (lf 62128917192783) (lf 62128917192783)) (node (lf 139104396091621) (lf 1153003977374351372) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 14161191059) (lf 3457393) (lf 14161191059) (lf 14161191059)) (node (lf 12953526453) (lf 11677581358) (lf 12953526453) (lf 12953526453)) (node (lf 135804116164807) (lf 1130494775062216712) (lf 135804116164807) (lf 135804116164807)) (node (lf 16443662547) (lf 1153035863346249742) (lf 16443662547) (lf 16443662547))) (node (node (lf 8191210140077751713934) (lf 13423370312) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1441187619047702584) (lf 136353804124246) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 193520556818524) (lf 1130494776941264932) (lf 193520556818524) (lf 193520556818524)) (node (lf 1117028512710705334) (lf 127554355527716) (lf 1117028512710705334) (lf 1117028512710705334)))) (node (node (node (lf 4630814725) (lf 3244303) (lf 17181573200) (lf 4630814725)) (node (lf 11068532865973856010252) (lf 138551552344142) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 99740291179273090748661770) (lf 9150449847353957941294) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13282196222757368004680) (lf 7305586267904576503816) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 774698310208405636) (lf 3195211) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 134702322573477) (lf 7822320286348798918672) (lf 134702322573477) (lf 134702322573477)) (node (lf 114912724066449) (lf 9150503900445091135552) (lf 114912724066449) (lf 114912724066449)) (node (lf 1957999) (lf 127552744914956) (lf 1957999) (lf 1957999))) (node (node (lf 1237015) (lf 3473789) (lf 1237015) (lf 1237015)) (node (lf 1548467) (lf 136351522422836) (lf 1548467) (lf 1548467)) (node (lf 680011) (lf 1130485979237498892) (lf 680011) (lf 680011)) (node (lf 112434676557187077582389300) (lf 1153035863748902932) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1400995) (lf 14362894422) (lf 1400995) (lf 1400995)) (node (lf 1630403) (lf 7084333437505344225310) (lf 1630403) (lf 1630403)) (node (lf 942183) (lf 1130533259983028262) (lf 942183) (lf 942183)) (node (lf 141303956283577) (lf 127554489745446) (lf 141303956283577) (lf 141303956283577)))) (node (node (node (lf 1543626759) (lf 3473695) (lf 135256305746036) (lf 1543626759)) (node (lf 11142328850567594852366) (lf 117657408552976) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 112713566560397) (lf 7379517383576880857140) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175145161) (lf 9002893888271801679880) (lf 16175145161) (lf 16175145161))) (node (node (lf 96217938911367) (lf 3490135) (lf 96217938911367) (lf 96217938911367)) (node (lf 65424767508519) (lf 94568603549726) (lf 65424767508519) (lf 65424767508519)) (node (lf 14430150867) (lf 954875276826361932) (lf 14430150867) (lf 14430150867)) (node (lf 131407344877742) (lf 7305586271203111387150) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 100615985488019) (lf 774708755769425936) (lf 100615985488019) (lf 100615985488019)) (node (lf 4362575925) (lf 123158187999296) (lf 4362575925) (lf 4362575925)) (node (lf 9224371956932425629850) (lf 1130504671069667342) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 136905641074869) (lf 101165136543766) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1368103) (lf 918841536971112478) (lf 1368103) (lf 1368103)) (node (lf 125908377247941) (lf 9297978755151535980574) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990819) (lf 16845930564) (lf 1990819) (lf 1990819)) (node (lf 14020088509751603462204) (lf 1153035866164822072) (lf 14020088509751603462204) (lf 14020088509751603462204)))) (node (node (node (lf 40133315338245) (lf 3375405) (lf 40133315338245) (lf 40133315338245)) (node (lf 16174669969) (lf 8855211853688846254096) (lf 16174669969) (lf 16174669969)) (node (lf 61028331806735) (lf 1008905279020580916) (lf 61028331806735) (lf 61028331806735)) (node (lf 62129722662957) (lf 17180983304) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 9731956877) (lf 3309923) (lf 9731956877) (lf 9731956877)) (node (lf 35737953558581) (lf 100067101294636) (lf 35737953558581) (lf 35737953558581)) (node (lf 134704470319253) (lf 1135043453861691470) (lf 134704470319253) (lf 134704470319253)) (node (lf 141303419347177) (lf 7305739393590442262542) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 253979) (lf 11544059948) (lf 253979) (lf 253979)) (node (lf 532543) (lf 131955086458956) (lf 532543) (lf 532543)) (node (lf 6510338135) (lf 1130537656821645332) (lf 6510338135) (lf 6510338135)) (node (lf 7986896983) (lf 1153035863883120662) (lf 7986896983) (lf 7986896983))) (node (node (lf 1515687) (lf 1080959575597277230) (lf 1515687) (lf 1515687)) (node (lf 1035937878814244998) (lf 1008893184392675358) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16443613413) (lf 1130534362313244752) (lf 16443613413) (lf 16443613413)) (node (lf 141304224751857) (lf 114362363281476) (lf 141304224751857) (lf 141304224751857)))))) (node (node (node (node (node (lf 155655) (lf 141304224555201) (lf 129755526299716) (lf 155655)) (node (lf 1351817) (lf 1080962874132160564) (lf 1351817) (lf 1351817)) (node (lf 57729259987013) (lf 9298113863140357341214) (lf 57729259987013) (lf 57729259987013)) (node (lf 15369543845) (lf 16846258284) (lf 15369543845) (lf 15369543845))) (node (node (lf 1188989885118226438) (lf 3408175) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 16174653585) (lf 7084333429808762830864) (lf 16174653585) (lf 16174653585)) (node (lf 100948774286038799349235726) (lf 9298167918430513791028) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 68726792429613) (lf 1153051256106614792) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 14026940559) (lf 3260777) (lf 14026940559) (lf 14026940559)) (node (lf 1405189058732695606) (lf 116559775957036) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 990909030104334484) (lf 8855446079352376918102) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16175177937) (lf 7305793436785970806798) (lf 16175177937) (lf 16175177937))) (node (node (lf 1269899) (lf 12080930868) (lf 1269899) (lf 1269899)) (node (lf 516143) (lf 15033172046) (lf 516143) (lf 516143)) (node (lf 778327) (lf 1130511268676403222) (lf 778327) (lf 778327)) (node (lf 136905775538391) (lf 17181098006) (lf 136905775538391) (lf 136905775538391)))) (node (node (node (lf 7158066364012550996100) (lf 3350935) (lf 134153707094086) (lf 7158066364012550996100)) (node (lf 15771984011) (lf 1117002671837872200) (lf 15771984011) (lf 15771984011)) (node (lf 114912455598217) (lf 7084369475098456277038) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577847527) (lf 140753864188020) (lf 16577847527) (lf 16577847527))) (node (node (lf 13624254603) (lf 3440961) (lf 13624254603) (lf 13624254603)) (node (lf 1482805) (lf 819734302253563920) (lf 1482805) (lf 1482805)) (node (lf 44535388905489) (lf 1008906378532208694) (lf 44535388905489) (lf 44535388905489)) (node (lf 132507057627309) (lf 101164465455116) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 46732801122323) (lf 3342709) (lf 46732801122323) (lf 46732801122323)) (node (lf 16711688377) (lf 136351119769646) (lf 16711688377) (lf 16711688377)) (node (lf 135804116066455) (lf 9127026696) (lf 135804116066455) (lf 135804116066455)) (node (lf 9224480056519836713138) (lf 135249460641806) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 15101075615) (lf 639011) (lf 15101075615) (lf 15101075615)) (node (lf 1581245) (lf 136355548954736) (lf 1581245) (lf 1581245)) (node (lf 15101321425) (lf 1130533259848810532) (lf 15101321425) (lf 15101321425)) (node (lf 66528440295481) (lf 17181212708) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 11074117765) (lf 3358995) (lf 1153055658985029712) (lf 11074117765)) (node (lf 11611185293) (lf 1117024657037197379) (lf 11611185293) (lf 11611185293)) (node (lf 1679437) (lf 8855355985369596788782) (lf 1679437) (lf 1679437)) (node (lf 16175145191) (lf 1153011673687425032) (lf 16175145191) (lf 16175145191))) (node (node (lf 1171471) (lf 3490125) (lf 1171471) (lf 1171471)) (node (lf 134702322458773) (lf 9150503874056812068880) (lf 134702322458773) (lf 134702322458773)) (node (lf 123709085524113) (lf 1080969471202017344) (lf 123709085524113) (lf 123709085524113)) (node (lf 7449960527) (lf 1153049057351761932) (lf 7449960527) (lf 7449960527))) (node (node (lf 10256777044238822162438) (lf 3408255) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1564843) (lf 12214452278) (lf 1564843) (lf 1564843)) (node (lf 2056413) (lf 1130531059214909452) (lf 2056413) (lf 2056413)) (node (lf 139104933028083) (lf 17181081620) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10773132750418740527108) (lf 16107044931) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 55531042086981) (lf 8855220868584682405918) (lf 55531042086981) (lf 55531042086981)) (node (lf 1990885) (lf 140754334040102) (lf 1990885) (lf 1990885)) (node (lf 1153058410315284664) (lf 1153052357631524902) (lf 1153058410315284664) (lf 1153058410315284664)))) (node (node (node (lf 4765048839) (lf 3227941) (lf 1153055660595642472) (lf 4765048839)) (node (lf 12819226767) (lf 6641539514444890226704) (lf 12819226767) (lf 12819226767)) (node (lf 130306960629957) (lf 7822284277342989189172) (lf 130306960629957) (lf 130306960629957)) (node (lf 7449960523) (lf 114358336749576) (lf 7449960523) (lf 7449960523))) (node (node (lf 783713206245908614) (lf 3318163) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 93696104730989123407855638) (lf 109961766567966) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16309182611) (lf 8855392030659290234956) (lf 16309182611) (lf 16309182611)) (node (lf 62129722695761) (lf 8781325797102559870990) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 118209782145159) (lf 878307490117713936) (lf 118209782145159) (lf 118209782145159)) (node (lf 8389107757) (lf 13422411848) (lf 8389107757) (lf 8389107757)) (node (lf 6241820749) (lf 1130531059349127182) (lf 6241820749) (lf 6241820749)) (node (lf 9298276040563618513076) (lf 8560172038198548529174) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 12282355879) (lf 1116999920575774750) (lf 12282355879) (lf 12282355879)) (node (lf 8412670170696942895236) (lf 8855301933377975222302) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047258181) (lf 13288824902) (lf 7047258181) (lf 7047258181)) (node (lf 9445872513900345131228) (lf 17181376568) (lf 9445872513900345131228) (lf 9445872513900345131228))))) (node (node (node (node (lf 1106053) (lf 1157563659344281824) (lf 17181474884) (lf 1106053)) (node (lf 1908921) (lf 1008906383028650038) (lf 1908921) (lf 1908921)) (node (lf 57729259986953) (lf 9298275992726942973982) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047274567) (lf 16846340214) (lf 7047274567) (lf 7047274567))) (node (node (lf 13490004103) (lf 3391797) (lf 13490004103) (lf 13490004103)) (node (lf 1080969475363537040) (lf 7822203192758487072784) (lf 1080969475363537040) (lf 1080969475363537040)) (node (lf 44535523156041) (lf 7527136373262611120182) (lf 44535523156041) (lf 44535523156041)) (node (lf 110016824881924623227781164) (lf 78074720927756) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 1187977) (lf 3244397) (lf 1187977) (lf 1187977)) (node (lf 12416639157) (lf 136350985551916) (lf 12416639157) (lf 12416639157)) (node (lf 1098999269653250196) (lf 138004682096667) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 17248952529) (lf 8560181040999756775438) (lf 17248952529) (lf 17248952529))) (node (node (lf 10551960982613777399830) (lf 12214362166) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12819292335) (lf 117661971955796) (lf 12819292335) (lf 12819292335)) (node (lf 778271) (lf 1130531059885998102) (lf 778271) (lf 778271)) (node (lf 136905775308983) (lf 101166076067876) (lf 136905775308983) (lf 136905775308983)))) (node (node (node (lf 2483101701) (lf 3547567) (lf 1153052359779008582) (lf 2483101701)) (node (lf 33538124849165) (lf 1008918477656555596) (lf 33538124849165) (lf 33538124849165)) (node (lf 936859236700815496) (lf 7379562416274619760686) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16577781927) (lf 8707493781512778776584) (lf 16577781927) (lf 16577781927))) (node (node (lf 7453250302387237781643) (lf 3547567) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 64325255864357) (lf 7527136352371890192400) (lf 64325255864357) (lf 64325255864357)) (node (lf 62128917192777) (lf 900825483825446976) (lf 62128917192777) (lf 62128917192777)) (node (lf 139104127393965) (lf 1153029266142167052) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 12147925139) (lf 3449251) (lf 12147925139) (lf 12147925139)) (node (lf 499739) (lf 109963242962996) (lf 499739) (lf 499739)) (node (lf 1108003719927611542) (lf 1130533257969762312) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 68727329415221) (lf 1153052356020912142) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 123158188507280) (lf 14227767331) (lf 123158188507280) (lf 123158188507280)) (node (lf 2105537) (lf 7527046288075924013086) (lf 2105537) (lf 2105537)) (node (lf 17248821469) (lf 140748495478820) (lf 17248821469) (lf 17248821469)) (node (lf 141303956300021) (lf 8707745999584586399782) (lf 141303956300021) (lf 141303956300021)))) (node (node (node (lf 13221798021) (lf 3211543) (lf 134155988795496) (lf 13221798021)) (node (lf 103915460010125) (lf 98965710602256) (lf 103915460010125) (lf 103915460010125)) (node (lf 59928551661581) (lf 1008901980485697582) (lf 59928551661581) (lf 59928551661581)) (node (lf 136905372803301) (lf 7305739390291907379208) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 43432789811215) (lf 3457359) (lf 43432789811215) (lf 43432789811215)) (node (lf 9002839869819446395028) (lf 1134986279256702992) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1008921229187940496) (lf 9298113881832055013440) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 110620845065368920025317422) (lf 1153052355886694412) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 14429642899) (lf 3539327) (lf 14429642899) (lf 14429642899)) (node (lf 1466523) (lf 136351656640566) (lf 1466523) (lf 1466523)) (node (lf 2056415) (lf 140747891376140) (lf 2056415) (lf 2056415)) (node (lf 139104664576181) (lf 8707601875600417259542) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 12148121765) (lf 16644595832) (lf 12148121765) (lf 12148121765)) (node (lf 97926681115943859833552900) (lf 7822230222052832739358) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990887) (lf 16845832248) (lf 1990887) (lf 1990887)) (node (lf 2072827) (lf 108863999754296) (lf 2072827) (lf 2072827)))) (node (node (node (lf 11208351879) (lf 3162407) (lf 1153056760912593012) (lf 11208351879)) (node (lf 1433773) (lf 7822131135164449013776) (lf 1433773) (lf 1433773)) (node (lf 8117504253868195217548) (lf 8855337974269622157364) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906726059) (lf 9002947931467330224136) (lf 15906726059) (lf 15906726059))) (node (node (lf 44531361898505) (lf 3473761) (lf 44531361898505) (lf 44531361898505)) (node (lf 7010591510958326464662) (lf 117658348077086) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 64327672045637) (lf 9150666036628746534988) (lf 64327672045637) (lf 64327672045637)) (node (lf 1657386792527921232) (lf 90169483231246) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 1237129) (lf 1008895936393117712) (lf 1237129) (lf 1237129)) (node (lf 16980091061) (lf 131954818023496) (lf 16980091061) (lf 16980091061)) (node (lf 15101305037) (lf 140747891392526) (lf 15101305037) (lf 15101305037)) (node (lf 9298276040562678857908) (lf 108861718052886) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 15503646887) (lf 107213927071788) (lf 15503646887) (lf 15503646887)) (node (lf 98531217785703672605851654) (lf 7822338308443889827870) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7852564549) (lf 1130534361642156102) (lf 7852564549) (lf 7852564549)) (node (lf 9335178535360133824700) (lf 8781713129760258621496) (lf 9335178535360133824700) (lf 9335178535360133824700))))) (node (node (node (node (lf 1597573) (lf 1157561459784024256) (lf 1153055658179723332) (lf 1597573)) (node (lf 3154485291) (lf 1008911880586788928) (lf 3154485291) (lf 3154485291)) (node (lf 57729796874249) (lf 9150404810258172526636) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449927719) (lf 1130534363923857512) (lf 7449927719) (lf 7449927719))) (node (node (lf 13490069641) (lf 3211577) (lf 13490069641) (lf 13490069641)) (node (lf 7717953587) (lf 7084360451406527102992) (lf 7717953587) (lf 7717953587)) (node (lf 53331750412361) (lf 8265042165009354391606) (lf 53331750412361) (lf 53331750412361)) (node (lf 139104127639757) (lf 1152999579327774732) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1543675923) (lf 3342703) (lf 1543675923) (lf 1543675923)) (node (lf 1515703) (lf 105564793733166) (lf 1515703) (lf 1515703)) (node (lf 65426780905495) (lf 1130481580922486792) (lf 65426780905495) (lf 65426780905495)) (node (lf 7852679251) (lf 8707800029585975410702) (lf 7852679251) (lf 7852679251))) (node (node (lf 14966579351) (lf 13087801408) (lf 14966579351) (lf 14966579351)) (node (lf 1581121) (lf 138552693194836) (lf 1581121) (lf 1581121)) (node (lf 123160269340830) (lf 140747891458070) (lf 123160269340830) (lf 123160269340830)) (node (lf 1117028513516142774) (lf 108862657576996) (lf 1117028513516142774) (lf 1117028513516142774)))) (node (node (node (lf 4630618117) (lf 3260681) (lf 130855843250256) (lf 4630618117)) (node (lf 11068532865973856059428) (lf 123156241842254) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1663051) (lf 7896071250339426730030) (lf 1663051) (lf 1663051)) (node (lf 66528037642313) (lf 9002650693891923230728) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 42334217707533) (lf 3162439) (lf 42334217707533) (lf 42334217707533)) (node (lf 93091568025198314593337380) (lf 9150449830861283524624) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 101553901350691461298487368) (lf 7822338327135587500096) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 9298240007368015970476) (lf 8781587004781436207116) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 14295408773) (lf 3391869) (lf 14295408773) (lf 14295408773)) (node (lf 417835) (lf 117659824472116) (lf 417835) (lf 417835)) (node (lf 761939) (lf 140754333794312) (lf 761939) (lf 761939)) (node (lf 66528305913909) (lf 108861583835156) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 417827) (lf 14362001443) (lf 417827) (lf 417827)) (node (lf 614467) (lf 9297933719155262193694) (lf 614467) (lf 614467)) (node (lf 876645) (lf 1130517866820010022) (lf 876645) (lf 876645)) (node (lf 141303956299961) (lf 114360350015526) (lf 141303956299961) (lf 141303956299961)))) (node (node (node (lf 1543577607) (lf 3359007) (lf 17181802604) (lf 1543577607)) (node (lf 61027123585063) (lf 112159850332176) (lf 61027123585063) (lf 61027123585063)) (node (lf 114912724082885) (lf 9150539919346505515054) (lf 114912724082885) (lf 114912724082885)) (node (lf 15638241481) (lf 7674728314962298044424) (lf 15638241481) (lf 15638241481))) (node (node (lf 43433863667727) (lf 3359063) (lf 43433863667727) (lf 43433863667727)) (node (lf 31339772796967) (lf 8855401004873196158992) (lf 31339772796967) (lf 31339772796967)) (node (lf 8855446076609772716176) (lf 1008916274136858696) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 1080995317913796782) (lf 6124994650483552600078) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 12282159239) (lf 13087408144) (lf 12282159239) (lf 12282159239)) (node (lf 2056347) (lf 12885540928) (lf 2056347) (lf 2056347)) (node (lf 1728667) (lf 1130493675953225742) (lf 1728667) (lf 1728667)) (node (lf 139104933028021) (lf 91269531746326) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 99517413499013) (lf 783715955963707422) (lf 99517413499013) (lf 99517413499013)) (node (lf 125908377215173) (lf 7527091324072197799966) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925315) (lf 140754334187576) (lf 1925315) (lf 1925315)) (node (lf 1711436585663037500) (lf 8707800052675719594040) (lf 1711436585663037500) (lf 1711436585663037500)))) (node (node (node (lf 13356032135) (lf 3309863) (lf 13356032135) (lf 13356032135)) (node (lf 1433745) (lf 6641602564839673528336) (lf 1433745) (lf 1433745)) (node (lf 8707854109071898083468) (lf 8855355988668131672116) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1941613) (lf 130851011411976) (lf 1941613) (lf 1941613))) (node (node (lf 1225023080250851336) (lf 3162467) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 9076653869361651826838) (lf 138549069316126) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12544308438262509879316) (lf 1135023662652096590) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 141303419363537) (lf 7674593210272011567118) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1515669) (lf 10940039198) (lf 1515669) (lf 1515669)) (node (lf 4362592311) (lf 116561923440716) (lf 4362592311) (lf 4362592311)) (node (lf 16980353229) (lf 747682760227078164) (lf 16980353229) (lf 16980353229)) (node (lf 8121147479) (lf 9076689879462610255894) (lf 8121147479) (lf 8121147479))) (node (node (lf 1368229) (lf 95668451000366) (lf 1368229) (lf 1368229)) (node (lf 127008023044231) (lf 9298077834343338311710) (lf 127008023044231) (lf 127008023044231)) (node (lf 16443580645) (lf 16846028880) (lf 16443580645) (lf 16443580645)) (node (lf 210014640521278) (lf 108864805060676) (lf 210014640521278) (lf 210014640521278))))) (node (node (node (node (lf 1597575) (lf 3219847) (lf 9002947965552190685254) (lf 1597575)) (node (lf 11611234443) (lf 109956397858883) (lf 11611234443) (lf 11611234443)) (node (lf 128107132035271) (lf 963864884029276204) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040927463) (lf 140754334613612) (lf 16040927463) (lf 16040927463))) (node (node (lf 2885787659) (lf 3506491) (lf 2885787659) (lf 2885787659)) (node (lf 12282388627) (lf 8855247882485865283600) (lf 12282388627) (lf 12282388627)) (node (lf 53331750412305) (lf 7822338321638029361206) (lf 53331750412305) (lf 53331750412305)) (node (lf 132507057823949) (lf 9002749775282748817420) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 12013723795) (lf 3482023) (lf 12013723795) (lf 12013723795)) (node (lf 1515701) (lf 116559910174766) (lf 1515701) (lf 1515701)) (node (lf 118211661586583) (lf 1130511267736879112) (lf 118211661586583) (lf 118211661586583)) (node (lf 16443662515) (lf 127552879132686) (lf 16443662515) (lf 16443662515))) (node (node (lf 1302673) (lf 13690830883) (lf 1302673) (lf 1302673)) (node (lf 175926223028284) (lf 138552827412566) (lf 175926223028284) (lf 175926223028284)) (node (lf 1585320401457348688) (lf 1130504672546062372) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 1112522164304265398) (lf 129753378816036) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 9463472261) (lf 3326223) (lf 9003056057440805912656) (lf 9463472261)) (node (lf 11611234469) (lf 1080980471888609364) (lf 11611234469) (lf 11611234469)) (node (lf 15772262603) (lf 7527172397661583638574) (lf 15772262603) (lf 15772262603)) (node (lf 13282196226605860044872) (lf 82472499068936) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 918813498284261508) (lf 3244363) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 134702322573461) (lf 8855337954478412857360) (lf 134702322573461) (lf 134702322573461)) (node (lf 132506252353741) (lf 9298077853035035983936) (lf 132506252353741) (lf 132506252353741)) (node (lf 7584211051) (lf 129751768203276) (lf 7584211051) (lf 7584211051))) (node (node (lf 47830836371475) (lf 3506557) (lf 47830836371475) (lf 47830836371475)) (node (lf 1548459) (lf 138550545711156) (lf 1548459) (lf 1548459)) (node (lf 12765570287955020955674) (lf 1130493675819008012) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 112434676557187077582258228) (lf 127553281785876) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 1466531) (lf 15033720928) (lf 1466531) (lf 1466531)) (node (lf 1663171) (lf 7379481342685233922078) (lf 1663171) (lf 1663171)) (node (lf 942147) (lf 1130534359494672422) (lf 942147) (lf 942147)) (node (lf 136905641238713) (lf 129753513033766) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 2617368583) (lf 3490079) (lf 17181868148) (lf 2617368583)) (node (lf 11142328850567594819598) (lf 123154966773776) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 121510062301381) (lf 7527091336166825705524) (lf 121510062301381) (lf 121510062301381)) (node (lf 16712016073) (lf 1153029265873731592) (lf 16712016073) (lf 16712016073))) (node (node (lf 6420178585566483398790) (lf 3359067) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 65424767508503) (lf 95668115193886) (lf 65424767508503) (lf 65424767508503)) (node (lf 16309199059) (lf 963882476215320652) (lf 16309199059) (lf 16309199059)) (node (lf 1974385) (lf 7674521152677973508110) (lf 1974385) (lf 1974385))) (node (node (lf 118208171532435) (lf 878296495001272336) (lf 118208171532435) (lf 118208171532435)) (node (lf 4362575917) (lf 131954281152576) (lf 4362575917) (lf 4362575917)) (node (lf 1810525) (lf 1130512367651176462) (lf 1810525) (lf 1810525)) (node (lf 139104664461525) (lf 1153022669743390742) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10846928735012479320070) (lf 89620801503262) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 117111747289221) (lf 7527136360068471586846) (lf 117111747289221) (lf 117111747289221)) (node (lf 8929278100447367282850) (lf 1130531062973005892) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 141304224719085) (lf 127555697705016) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1188959098322862084) (lf 3391789) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1581229) (lf 9150359758868735950864) (lf 1581229) (lf 1581229)) (node (lf 61028197556295) (lf 1116991671688085556) (lf 61028197556295) (lf 61028197556295)) (node (lf 68727060930637) (lf 8707908112678497615880) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 9731956877) (lf 3342691) (lf 9731956877) (lf 9731956877)) (node (lf 66524279136309) (lf 105564659515436) (lf 66524279136309) (lf 66524279136309)) (node (lf 134705007206597) (lf 9150593983432754987092) (lf 134705007206597) (lf 134705007206597)) (node (lf 132507057856721) (lf 7674674275065304383502) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 221203) (lf 11543273516) (lf 221203) (lf 221203)) (node (lf 4228309039) (lf 136353133035596) (lf 4228309039) (lf 4228309039)) (node (lf 6510338127) (lf 1130538756333289492) (lf 6510338127) (lf 6510338127)) (node (lf 7986896951) (lf 127553416003606) (lf 7986896951) (lf 7986896951))) (node (node (lf 1368201) (lf 1116988373152940067) (lf 1368201) (lf 1368201)) (node (lf 8486466154191170060422) (lf 1080950779504345118) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906676933) (lf 140754334384208) (lf 15906676933) (lf 15906676933)) (node (lf 141304224751841) (lf 8707800059272789360708) (lf 141304224751841) (lf 141304224751841)))))) (node (node (node (node (node (lf 286727) (lf 141303956250849) (lf 130855037943876) (lf 286727)) (node (lf 1908901) (lf 1135006073083625524) (lf 1908901) (lf 1908901)) (node (lf 40136939708425) (lf 9298122870339612098590) (lf 40136939708425) (lf 40136939708425)) (node (lf 1892455) (lf 16846274670) (lf 1892455) (lf 1892455))) (node (node (lf 1188989885118226436) (lf 3457327) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 1581201) (lf 7379481334988652527632) (lf 1581201) (lf 1581201)) (node (lf 100949364644900102929465358) (lf 9150666023434607001652) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 68726792233005) (lf 1153052355618258952) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1187981) (lf 3309929) (lf 1187981) (lf 1187981)) (node (lf 1405189058732695604) (lf 117659287601196) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 1098999269653364884) (lf 9298276029010826690656) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 141303419314385) (lf 107761669537806) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1302559) (lf 12080144436) (lf 1302559) (lf 1302559)) (node (lf 516127) (lf 16107044942) (lf 516127) (lf 516127)) (node (lf 6376054815) (lf 1130512368188047382) (lf 6376054815) (lf 6376054815)) (node (lf 136905775538359) (lf 9003074039953478221846) (lf 136905775538359) (lf 136905775538359)))) (node (node (node (lf 1089541) (lf 3416479) (lf 135253218738246) (lf 1089541)) (node (lf 8633859947400709554314) (lf 1135017065582231619) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128106595131529) (lf 7379517380278345973806) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040911047) (lf 140754334695542) (lf 16040911047) (lf 16040911047))) (node (node (lf 11476787339) (lf 3473729) (lf 11476787339) (lf 11476787339)) (node (lf 29140480991253) (lf 7822239221555506102288) (lf 29140480991253) (lf 29140480991253)) (node (lf 62128917192781) (lf 1080963973643878454) (lf 62128917192781) (lf 62128917192781)) (node (lf 139104127590605) (lf 8560117989505461846028) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 46732801122309) (lf 3252619) (lf 46732801122309) (lf 46732801122309)) (node (lf 2039993) (lf 138550143057966) (lf 2039993) (lf 2039993)) (node (lf 1108007568553951430) (lf 10402988040) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2007157) (lf 17181032462) (lf 2007157) (lf 2007157))) (node (node (lf 1581201) (lf 1335374) (lf 1581201) (lf 1581201)) (node (lf 1581241) (lf 138554572243056) (lf 1581241) (lf 1581241)) (node (lf 17248821471) (lf 1130534359360454692) (lf 17248821471) (lf 17248821471)) (node (lf 66528306077753) (lf 9003056033251550101540) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 13221601413) (lf 3195157) (lf 1153056758496673872) (lf 13221601413)) (node (lf 15906218149) (lf 86871082516496) (lf 15906218149) (lf 15906218149)) (node (lf 59928820162629) (lf 9150503890549486485550) (lf 59928820162629) (lf 59928820162629)) (node (lf 136904835915977) (lf 7305658325498614562824) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 17043571204107) (lf 3539277) (lf 17043571204107) (lf 17043571204107)) (node (lf 6936804533563976614036) (lf 9298077826646756917264) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 132505178546321) (lf 1116998268757852224) (lf 132505178546321) (lf 132505178546321)) (node (lf 7449960495) (lf 9003074034455920082956) (lf 7449960495) (lf 7449960495))) (node (node (lf 10256777044239291965446) (lf 3441023) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1564827) (lf 116560447045686) (lf 1564827) (lf 1564827)) (node (lf 1810587) (lf 1130533258238197772) (lf 1810587) (lf 1810587)) (node (lf 136905641320661) (lf 1153055654958497812) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10773348923200854310916) (lf 16107724912) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 46734412128261) (lf 9150368773764572102686) (lf 46734412128261) (lf 46734412128261)) (node (lf 1876163) (lf 1130512370469748792) (lf 1876163) (lf 1876163)) (node (lf 1121531563521933496) (lf 1153055656166457382) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 9597689991) (lf 3260709) (lf 1153056760107286632) (lf 9597689991)) (node (lf 16040583343) (lf 6715326490739862650896) (lf 16040583343) (lf 16040583343)) (node (lf 121509793800333) (lf 9150449850652492824628) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449960491) (lf 8560226073697495678984) (lf 7449960491) (lf 7449960491))) (node (node (lf 1187857) (lf 3375457) (lf 1187857) (lf 1187857)) (node (lf 135801968418983) (lf 112160789856286) (lf 135801968418983) (lf 135801968418983)) (node (lf 8929188018558074372242) (lf 9298113888429124780108) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 13577312605488510992464) (lf 9076473702282449567758) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 7896026205551422750854) (lf 900827137522073616) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12953559221) (lf 116561655005256) (lf 12953559221) (lf 12953559221)) (node (lf 8389369941) (lf 1071941932995690510) (lf 8389369941) (lf 8389369941)) (node (lf 9298276040563618382004) (lf 8707745990788493377558) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 11745419399) (lf 1135014319085289502) (lf 11745419399) (lf 11745419399)) (node (lf 8412670172895966150788) (lf 9150449838557864919070) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047258149) (lf 16845946950) (lf 7047258149) (lf 7047258149)) (node (lf 9445872513900345131196) (lf 8707908139066776682552) (lf 9445872513900345131196) (lf 9445872513900345131196))))) (node (node (node (node (lf 1138821) (lf 1157563659344281792) (lf 8707908145663846449220) (lf 1138821)) (node (lf 1908873) (lf 1080963973643788342) (lf 1908873) (lf 1908873)) (node (lf 57729796874309) (lf 7084360466799689891884) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047274535) (lf 2097307) (lf 7047274535) (lf 7047274535))) (node (node (lf 1122437) (lf 3424565) (lf 1122437) (lf 1122437)) (node (lf 1466419) (lf 8855220860888101011472) (lf 1466419) (lf 1466419)) (node (lf 53331750412365) (lf 864791189248278582) (lf 53331750412365) (lf 53331750412365)) (node (lf 139104396091627) (lf 8559928838321111941132) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 14026940553) (lf 3211631) (lf 14026940553) (lf 14026940553)) (node (lf 136901614297269) (lf 138550008840236) (lf 136901614297269) (lf 136901614297269)) (node (lf 1761367) (lf 698134917183275016) (lf 1761367) (lf 1761367)) (node (lf 9445818464107210014928) (lf 8707754993589701623822) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 10551960982613777399822) (lf 13087719478) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12819292319) (lf 123159530176596) (lf 12819292319) (lf 12819292319)) (node (lf 15101321431) (lf 1130534358420930582) (lf 15101321431) (lf 15101321431)) (node (lf 135805995245751) (lf 1153022670682914852) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 4630585349) (lf 3383707) (lf 1153055658313941062) (lf 4630585349)) (node (lf 59927477723173) (lf 1080976068271767587) (lf 59927477723173) (lf 59927477723173)) (node (lf 1044945627757707400) (lf 7527136368864564609070) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15503777959) (lf 6051171642093026263048) (lf 15503777959) (lf 15503777959))) (node (node (lf 1155085) (lf 3195205) (lf 1155085) (lf 1155085)) (node (lf 64325255864341) (lf 864770298527350800) (lf 64325255864341) (lf 64325255864341)) (node (lf 53331750363153) (lf 8265042170506912530496) (lf 53331750363153) (lf 53331750363153)) (node (lf 9298240007368016167116) (lf 108861046964236) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 14295408787) (lf 3187075) (lf 14295408787) (lf 14295408787)) (node (lf 516147) (lf 112162266251316) (lf 516147) (lf 516147)) (node (lf 1108007568553853078) (lf 1130534357481406472) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 68727597867093) (lf 7674674278363839266836) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 303139) (lf 14228414548) (lf 303139) (lf 303139)) (node (lf 1597507) (lf 7895981169550786134046) (lf 1597507) (lf 1597507)) (node (lf 17248821457) (lf 140754334023716) (lf 17248821457) (lf 17248821457)) (node (lf 136905775554793) (lf 7674737338654227218470) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 7231862348606289805445) (lf 3277079) (lf 135255500439656) (lf 7231862348606289805445)) (node (lf 8707709974640019669132) (lf 100065222246416) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100344827885064449117683724) (lf 1080959575597367342) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16175145189) (lf 7674674271766769500168) (lf 16175145189) (lf 16175145189))) (node (node (lf 43433863553039) (lf 3539279) (lf 43433863553039) (lf 43433863553039)) (node (lf 9002857884217955877012) (lf 8855391997673941401616) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1080978823225868432) (lf 9150666030031676768320) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 132507192090799) (lf 1153055654421626892) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10671546503) (lf 13086867491) (lf 10671546503) (lf 10671546503)) (node (lf 2056371) (lf 138550679928886) (lf 2056371) (lf 2056371)) (node (lf 1826971) (lf 140754333827084) (lf 1826971) (lf 1826971)) (node (lf 134706483601589) (lf 8781388851895389683734) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 15369347237) (lf 16912769148) (lf 15369347237) (lf 15369347237)) (node (lf 117111747322053) (lf 8855247890182446678046) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892547) (lf 1130534360702631992) (lf 1892547) (lf 1892547)) (node (lf 2056435) (lf 1153030368606601272) (lf 2056435) (lf 2056435)))) (node (node (node (lf 13355835527) (lf 3211559) (lf 13355835527) (lf 13355835527)) (node (lf 12953444525) (lf 9150296708473952649232) (lf 12953444525) (lf 12953444525)) (node (lf 8707800064226900869260) (lf 9150485879449511854132) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040943819) (lf 1153035862943596552) (lf 16040943819) (lf 16040943819))) (node (node (lf 44531361882121) (lf 3490145) (lf 44531361882121) (lf 44531361882121)) (node (lf 9076653869361651925158) (lf 123155906297886) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 64327135043605) (lf 9298239989218691383372) (lf 64327135043605) (lf 64327135043605)) (node (lf 16175194349) (lf 6789149494732342476814) (lf 16175194349) (lf 16175194349))) (node (node (lf 1515671) (lf 1008913528579162128) (lf 1515671) (lf 1515671)) (node (lf 16980091053) (lf 136352864600136) (lf 16980091053) (lf 16980091053)) (node (lf 16980386013) (lf 140754333843470) (lf 16980386013) (lf 16980386013)) (node (lf 2023543) (lf 8560181045397803286550) (lf 2023543) (lf 2023543))) (node (node (lf 100617059360903) (lf 1135001675037114412) (lf 100617059360903) (lf 100617059360903)) (node (lf 98531217821732469624815622) (lf 7896125284738862252062) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852564517) (lf 1130538759688732742) (lf 7852564517) (lf 7852564517)) (node (lf 7986864191) (lf 9076897063737167347768) (lf 7986864191) (lf 7986864191))))) (node (node (node (node (lf 1138823) (lf 3162371) (lf 1153056757691367492) (lf 1138823)) (node (lf 7181033515) (lf 1080969471201927232) (lf 7181033515) (lf 7181033515)) (node (lf 114912455614661) (lf 8265042159511796252716) (lf 114912455614661) (lf 114912455614661)) (node (lf 7986798663) (lf 1130538761970434152) (lf 7986798663) (lf 7986798663))) (node (node (lf 1646729) (lf 3277113) (lf 1646729) (lf 1646729)) (node (lf 12282405043) (lf 7527082309176361648144) (lf 12282405043) (lf 12282405043)) (node (lf 62127843434569) (lf 8855337975369133785142) (lf 62127843434569) (lf 62127843434569)) (node (lf 139104127639725) (lf 7231790286609372577804) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 82814444134824463330082835) (lf 3375473) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 16711622839) (lf 109962840309806) (lf 16711622839) (lf 16711622839)) (node (lf 12618104422856248672326) (lf 1130485978969063432) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 7986896947) (lf 8781587005880947834894) (lf 7986896947) (lf 7986896947))) (node (node (lf 12819095695) (lf 13423108168) (lf 12819095695) (lf 12819095695)) (node (lf 1441187619047702584) (lf 123159664394326) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1843297) (lf 140754333909014) (lf 1843297) (lf 1843297)) (node (lf 1117028513516011702) (lf 1153030367264423972) (lf 1117028513516011702) (lf 1117028513516011702)))) (node (node (node (lf 2483200005) (lf 3293449) (lf 134154378182736) (lf 2483200005)) (node (lf 11068532857727317475340) (lf 123158389325902) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 5302231115) (lf 8265006131814288850990) (lf 5302231115) (lf 5302231115)) (node (lf 13282196226605860044900) (lf 81372987424776) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 112711552835723) (lf 3293511) (lf 112711552835723) (lf 112711552835723)) (node (lf 93091568025198314593337364) (lf 7527172381168909221904) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 123709085556937) (lf 7896125303430559924288) (lf 123709085556937) (lf 123709085556937)) (node (lf 9298226494919463764140) (lf 9002947933666353479692) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 14295670933) (lf 3416479) (lf 14295670933) (lf 14295670933)) (node (lf 11584834534455200006170) (lf 123157382692916) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 761931) (lf 698136016963354636) (lf 761931) (lf 761931)) (node (lf 68727329300533) (lf 114359142055956) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1351843) (lf 14362632278) (lf 1351843) (lf 1351843)) (node (lf 680003) (lf 6641611579735509680158) (lf 680003) (lf 680003)) (node (lf 942181) (lf 16845684774) (lf 942181) (lf 942181)) (node (lf 136905775456441) (lf 8707800042780114944038) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 2617319431) (lf 3408159) (lf 134156391448686) (lf 2617319431)) (node (lf 61026049777679) (lf 9664315408) (lf 61026049777679) (lf 61026049777679)) (node (lf 130306155323595) (lf 9150548926545760272430) (lf 130306155323595) (lf 130306155323595)) (node (lf 136905372803273) (lf 107761266884616) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 81605370723237347941498886) (lf 3408215) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 34638441930791) (lf 9150666003643397701648) (lf 34638441930791) (lf 34638441930791)) (node (lf 5839167571) (lf 1080973869248528456) (lf 5839167571) (lf 5839167571)) (node (lf 131957436268718) (lf 6789077437138304417806) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 14429642887) (lf 734173610343907344) (lf 14429642887) (lf 14429642887)) (node (lf 9224227824150015983770) (lf 116561118134336) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 2056395) (lf 747682759824424974) (lf 2056395) (lf 2056395)) (node (lf 136905641205973) (lf 1153012774138593302) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 125906229502117) (lf 810737553727979550) (lf 125906229502117) (lf 125906229502117)) (node (lf 117111478853765) (lf 8855256897381701435422) (lf 117111478853765) (lf 117111478853765)) (node (lf 1925283) (lf 1130517868833275972) (lf 1925283) (lf 1925283)) (node (lf 1711436585662906428) (lf 8781587028970692018232) (lf 1711436585662906428) (lf 1711436585662906428)))) (node (node (node (lf 1122313) (lf 3326247) (lf 1122313) (lf 1122313)) (node (lf 1974447) (lf 7527046280379342618640) (lf 1974447) (lf 1974447)) (node (lf 61028331806791) (lf 9150503893848021368884) (lf 61028331806791) (lf 61028331806791)) (node (lf 68726792478797) (lf 134149546344456) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 1225023080250834952) (lf 3195235) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 9076653868811560468630) (lf 95669054717996) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 134704470319301) (lf 1117024657037197390) (lf 134704470319301) (lf 134704470319301)) (node (lf 17248952559) (lf 91268994875406) (lf 17248952559) (lf 17248952559))) (node (node (lf 1515657) (lf 10603749406) (lf 1515657) (lf 1515657)) (node (lf 4362592303) (lf 117661435084876) (lf 4362592303) (lf 4362592303)) (node (lf 1135030266232471756) (lf 1130504671472320532) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 8121147447) (lf 114359276273686) (lf 8121147447) (lf 8121147447))) (node (node (lf 11208532105) (lf 107214061289518) (lf 11208532105) (lf 11208532105)) (node (lf 1035945575462789314) (lf 954849988058923038) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15638241477) (lf 1130531063778312272) (lf 15638241477) (lf 15638241477)) (node (lf 210014103650366) (lf 9002902928456405270596) (lf 210014103650366) (lf 210014103650366))))) (node (node (node (node (lf 1204363) (lf 3285391) (lf 127556637229126) (lf 1204363)) (node (lf 15772000427) (lf 109964249645128) (lf 15772000427) (lf 15772000427)) (node (lf 114912455614601) (lf 1080958476085739564) (lf 114912455614601) (lf 114912455614601)) (node (lf 16577798375) (lf 1130538762373087342) (lf 16577798375) (lf 16577798375))) (node (node (lf 5033287691) (lf 3350935) (lf 5033287691) (lf 5033287691)) (node (lf 16308953267) (lf 9150395787665754980368) (lf 16308953267) (lf 16308953267)) (node (lf 62127843434513) (lf 8855355989767643299894) (lf 62127843434513) (lf 62127843434513)) (node (lf 132507057823917) (lf 1153011673955860492) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 14161207443) (lf 3539313) (lf 14161207443) (lf 14161207443)) (node (lf 16711622837) (lf 117659421818926) (lf 16711622837) (lf 16711622837)) (node (lf 135804116164759) (lf 1130512367248523272) (lf 135804116164759) (lf 135804116164759)) (node (lf 16577880275) (lf 129751902421006) (lf 16577880275) (lf 16577880275))) (node (node (lf 1581215) (lf 13691543628) (lf 1581215) (lf 1581215)) (node (lf 175926223028280) (lf 131956428636256) (lf 175926223028280) (lf 175926223028280)) (node (lf 193520556818512) (lf 1130512369127571492) (lf 193520556818512) (lf 193520556818512)) (node (lf 2039929) (lf 130852890460196) (lf 2039929) (lf 2039929)))) (node (node (node (lf 11074084997) (lf 3375377) (lf 9003074071839315427408) (lf 11074084997)) (node (lf 11611234445) (lf 1080981571400237142) (lf 11611234445) (lf 11611234445)) (node (lf 13758980235) (lf 8265042160611307880494) (lf 13758980235) (lf 13758980235)) (node (lf 13282196226605860028488) (lf 9002686722688942260232) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 7527046280383705464964) (lf 3293515) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 103915996881045) (lf 918813494055895056) (lf 103915996881045) (lf 103915996881045)) (node (lf 123709085556881) (lf 954868679756595264) (lf 123709085556881) (lf 123709085556881)) (node (lf 7584211023) (lf 134149814779916) (lf 7584211023) (lf 7584211023))) (node (node (lf 30238650327047) (lf 3539325) (lf 30238650327047) (lf 30238650327047)) (node (lf 1548443) (lf 105565330604086) (lf 1548443) (lf 1548443)) (node (lf 1827037) (lf 936833944040112140) (lf 1827037) (lf 1827037)) (node (lf 112434528969722038816768052) (lf 129752305074196) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1351717) (lf 15033172035) (lf 1351717) (lf 1351717)) (node (lf 1728707) (lf 783713201815928862) (lf 1728707) (lf 1728707)) (node (lf 106994141370981130044981282) (lf 1130537658029604902) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141303956185273) (lf 134151559610406) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 4764852231) (lf 3522847) (lf 17181884534) (lf 4764852231)) (node (lf 11745452199) (lf 131951059927056) (lf 11745452199) (lf 11745452199)) (node (lf 130306155323589) (lf 7379562419573154644020) (lf 130306155323589) (lf 130306155323589)) (node (lf 9150666052579048063176) (lf 108860778528776) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 711647915559436422) (lf 3391835) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 65424633258007) (lf 98966650126366) (lf 65424633258007) (lf 65424633258007)) (node (lf 14295916691) (lf 1080976068271784012) (lf 14295916691) (lf 14295916691)) (node (lf 62129856946281) (lf 82472901722126) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 118209782145171) (lf 878297594512916496) (lf 118209782145171) (lf 118209782145171)) (node (lf 8389140541) (lf 136352327729216) (lf 8389140541) (lf 8389140541)) (node (lf 6510321749) (lf 936833944174329870) (lf 6510321749) (lf 6510321749)) (node (lf 139104664461493) (lf 7305793441184017317910) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10847144912193109418018) (lf 107212987547678) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 8412670172896167502018) (lf 864777995108745246) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1876069) (lf 1130533261996294212) (lf 1876069) (lf 1876069)) (node (lf 141304224719037) (lf 130854232637496) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 9740205138888510980100) (lf 3457325) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1417361) (lf 9297933711458680799248) (lf 1417361) (lf 1417361)) (node (lf 61028197556239) (lf 1135006070466002996) (lf 61028197556239) (lf 61028197556239)) (node (lf 68727060930605) (lf 1153049057083326472) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 114908697059465) (lf 3178857) (lf 114908697059465) (lf 114908697059465)) (node (lf 66524816023607) (lf 109962706092076) (lf 66524816023607) (lf 66524816023607)) (node (lf 121510330671253) (lf 9298167936022699835476) (lf 121510330671253) (lf 121510330671253)) (node (lf 16175177961) (lf 101164599672846) (lf 16175177961) (lf 16175177961))) (node (node (lf 221195) (lf 11677319203) (lf 221195) (lf 221195)) (node (lf 4228309023) (lf 138552156323916) (lf 4228309023) (lf 4228309023)) (node (lf 794719) (lf 738675561106538518) (lf 794719) (lf 794719)) (node (lf 7986798679) (lf 129752439291926) (lf 7986798679) (lf 7986798679))) (node (node (lf 1908903) (lf 864790095440904244) (lf 1908903) (lf 1908903)) (node (lf 1035945575395639430) (lf 1116979577060179998) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906676901) (lf 15570526312) (lf 15906676901) (lf 15906676901)) (node (lf 141304224751809) (lf 9002947964452679057476) (lf 141304224751809) (lf 141304224751809)))))))
set_option maxRecDepth 524288 in
private def p31209 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14c0ac8ed09db70d7483d4ed184da07ec0b48ed11aaf02d457d462384c23ba21fcc913112d013e16980ef00f2015402b805900a601440038001009e0fe46ab8f6b1db63d7c7a88261037207cc2e085cb0c0e18b431181f503f63dd47b78f491eb2179c3d2863b1202207443181c7045208c47788f709aaf0b4c02a805700a601446ab8f53222a43d26abc2d31aae3b6602b80551ea9355e02a805300a218bc87a8f571db10fe6077805907f240641fc8d571df53c161dc81b7009a009277dc05700b23ec277ac70509a13bae26d855a9aaf0fe402782d300f2039c02c805300a2001c00081b91aae07cc2e085cb0c0e18b43118ee91e0a3c4478681f503f63bac77d85e70f4a18ec480881d10c6071c11482311e1e3bc622f87050d65355e1fc826121550fe602782d301de039c02b805300a243c487a83f91dd23bd21fcc2d321ea039c7748ef11ab2355c20b83bb21e60fe42e085cb0a46147488d855b08aa110c00783e2a23716ac22e84cca1e343c402780ef00ae446c7da51218bfa11941ef511f883221aa88ec5fd08ca0f9a88dc0e700ae014c77b83bb05a601440c980df22224354007801f02ce148c28e8fab082e43cc2e083e308ba44666db855aa1e303bc02990f12227098478948479262211a878c62f009e09846b4c05321e1359e6b48d670ab543c602890f3082e3c1a7b9d10d12013d5e20b90f29163181402683e28c532394458404f809e0b4c03c805500ae01640288f5722263d440dc81f30c5a18a431181f503f63dd47b98f6f1e9243c47ac511385a6013c7ab805500ae014487a8f549eaf039c7ab8ee9215544364988862a1e31e9412f50ab80b2014c7854f5780a243d4073805700a63bdc774c19301c52bfe20e886b8c4243ca412c11906ad097e30485e5000e0004878863b016a24240e38189904a21aa056c1850159013e0738aff0312013c0d09112831303bc02b805900a6062412f8f0904c23eba12fc05121e618bc7da4189878203bc02b8077086607fc7da404f95fe013c029805501ce09dc26885af1dd2015402b82611ead013e57f80e702d205bc88c85af0b5616940278277099d013e1e0805700b2014c03b804f085e06240ff8ef28313015c02c82611f65013e1e082d301ce015c029807700a20eec88d804f02ce42ac1ff801f0306047c6ac85cb0886156a027c05100ae039c169911b0776014c0a68ef707820e040778079015e015402c805300ee01440dc825f04da07d40278025030a02b421a8ed1016a0622768c1f51dfe3b448868eeca237435413080df2222007c0b3851d1b8a156a88cc0e7222709dc26851118152037a57fc3c101de015402b805900a601dc0288aff222244540c9815322263c2488bc3bb07f1445676e82611ea5444e0c9815321563bd2888c1a101ce444413b84d2a2230f0402a805700ee01448888f5507220604130819b0b2642aa888c3c100ae014c03b80510326054c77b90ab83d207fc87d842e95ff09cc1e080ef00f2039c057805300a22bfc887856d215611b421f80df1e2542ae25b8b5106ba42aa879c3bb07f52bfe1e080ef00f2039c057805700a601dc028911115fe43cc25b8433087e037c0ff8ef495ff09b457f511184e6443e07381aca2130eec884510d8556437a882c2bb0c061c743b54855a20a21520c4cadb160605ec2c68189090a438e415885aa12b438c42a482f90aa20bc473859e919b4254466510b8cd21b4a76cc2611db1442631783faa20f068457148c9919244164a188e6a20704bc09a8024a203174c3b250ff8ae2141287ec62b21f70eec1ff50f9a1c2167287bc3bb0c5e0ffa87ac1b90c5e07ca879c56d096e11b2878c60921ad43be4a188c89093244c424490d924e2432876c7190ec543ae2b6846ca1d315bc1b690e78f9a1faa872c931115d23564a188d4905720ac466487d926e21f2871c82f11ce1672870d08b11d1236e47888da91b320a446c50df8012001c00085f10792072445888e510d143762ba8472a1b70c8c86cc65d0f91435e00480010bca0f2431d88af1262240286ac181030a037a869c73106c61f5a374c9410dd1223e447892d1271434630f865ea19f17043ca50cd8b9a174c36950cb8b82170c36950c98dd625064a08943122d246e415891aa18f41f449950c58b12430e35f87f0a1830bdc85fc34b04d542f60dd81bd06ad41ee35f907aa17710fc2ad50b98f9a0dbc35687eca16f20ac42180f2a16b42941cc50b39146223649b888ca1630ef41df855aa15f135c28c50ad8172075412750ab94a62d9457290a9819a162c84350a784360dac1ab50a5a116228a851c36b039a093a850c60107c9427e43086d9925e21b236bc6d70b961b6284ec0cd2101038e071801701c9426e4508398a1332534455c399105b20b4455488b905a222a47ac5890fed206640c88f50b7d425e84887f6a12b24744a4509384b642464a48887923a221a441c9431105423e26d8506a11b074410949198dd21f6448c908b926e24d2844c06701bd421e0bd8379073a063c842c8a12107250c42a50818b1605ec35f83870fee063c83fc94b10bb23c442e507d9286250283dc37b0b121fdc83cc39d20ef25044a188a0a0eb15f42c08bfea0e7126c1d0c57d0b390e7e1d08329073d41c60bd858106f206322d0c43d08d5167e2d085330b3d41be33983510ab5) (ReplayFast.packedGroup 6 0x250c44c8336a2df18848b751918e321e4a429c89f10a5463e309848107d946361b682c6a3170b648b243fb8776188421083fa9253021c38987838f0624a443b450d8f1a0bca284c5090a8214328c4c78d0a590f961dc83e4a30f15442a58526a30b010c09c45b98b7216cc8c1c2d903c545e61dc804722f1021e0d88086a303198c344517f822a05128bec19301bd45768ae88b6a2f7015c04148af915e24c44198082a2f311a41f1446788ce116c2ad516f8bee45ba8bbc51b0ab506660cc80dea2eb0b9c1748356a2e7143c16987969253227c4945171926223dc2df4107814203f407040a38086041c051823f0175435e0d88057010f186486b4085810a0004043516f8832197a8b6c3b1005e0f2a8b5c7190fba1d8a8b4c22306ad459e0d8861905c6078a8b2c1b10c36078a436c1b105b2078c436892f106202128b1c8b722ba07828b0c04b02f124264848876a2bf0b643d382af1e1e45128aec8e510e9456e2a5846aa2b3178431d51578c4a1e742e986da8a5f22d447f452d8a5a1524297510980ea44228aac4db0a55454e38c86010bb942861dc90a0800701540a280030105454617191449213227c4848636a29f185c28a83eea29b450402c914b920e4526041883791ca20da17ac62b00d20ff2179c2f306860bd27a4c1af1e9145160d8914490e306c416d81e31af618f241dc871124e20ea8a3c1b103c23d8c04151458c1e01840f143f787760fda489c1b1022a0b640f1814510e6213e489884e85a301bc1fd42cd85a20cec1664c1382a6303e2c9852a8edb1db46348365181d1db61af835b06ba304a3b3c3790b023bca35cc76d0b8a1d9a35ac6b90b861ad28a1c569016a3b4c3438239127621fe48e887e999b1cc439a8ccc910322b444051418c1a18ea89fc21504b544f630281d8a27713e42ad5139814202ea89bc7190ec944d638c86010ec944ce1c682eca263176c0124fd7a25240c27e9cfd31fae1b7c7ea512fa06a40c436f9032a12f425c12d512d913e2422895cebf0f4e3aea0e3c1af006608c40e35129a06e1e9c7e85127814203723cdc7cd10211e5e3cb85cd0f3544960dc81f38c5a07ca891c0e1043a0284127492d877215ac2b683e6912324b4448511b8f2a1e4c1758528a233028405e5115830a02f2889c4dd0e4924864988920a1e3028406f50df8376087401250d785b6078a855c01b0bb93ece30d83ed87660fb27d7c0290066390a7bad05b0f4e3f8a3a0c3b300ca0fba0e5c5ef03961d0443389239226248a7b8c29706ad3da63d18fdc9ec71b644184f59867e156a569cad315421cbc54d4ad38e621cd4569486390c624c44194d7b8db223fa49ccdd1055635ea49ac5dd0f9e1c7c2ad492b866e22844a18898904f24d441388e90b351ea649c87a9105320a449543c987620f2274bc03300763a5a45ac92f11693d5e0d781c69eab187432f4f4d8f9e3d327a7c3b10bca103c1e44f4d8e36156a7a4c2ab0bce00dc0e44f118362018416c81e11e1f0c0c436892f11253c263b087e88187054c2c9819a8183030400780c29deb12a40794ef39046166a772c571079e11b2771c17b070603540c74ee186ee3c3a76fc75d0e96177276cc7750fe13b4e1b286870fb1225e1af85630af6212e2ce8823873a114e47788f11151113e227853708a5207e2af8598903b1f342b987530fd9146628c88d910b11fae2ba87ea90371f343f487eb0e3217ec2ee457780960f821ffc00b103a206a072c07301c909962ce825f8fee065e83e88e681cb0eec292862b07fd029e2fb83de80f3179c0e3400784ca015400380591ed9014618c87c8800f09940778055000e3dda027c8231095001e1328ed9000e099402a8053009e014412f8ee480a30994003805100a6015402780e701c202a405380e50332065c31790f3082e43540fd81f521ea01e403b817904be363c7a785771ed1097e37c86d6809f09841318ee4800f099402a80070f3e3e141d685af0e1a2052003cedf03f607d40ff8265009e01e4073805500a6001c000825f1dc23b4c76b86090bce18ec4808905103a207c4318897038e0c141148231072a0a343828ee284bf014476f80e701ca18bc879841703ea07fc132805504be3df22bbc01f001e014431783bb07fe07ec0cf81a11dd20b9c28d83570ab615dc09b85710ae6134414083708aef007c0078139054a0db486f84450aed097e132807900aa06847b1860901ce435c12f8445089a3bd47a64ee985e214ac14b84db02713b7e132805500a6098476f4623858a04e2132c0ef01ce015c02c805300a209947748f090c463eba774c26500ae01640298ee91de6039c0c98fb3075a16bc0d644fd89ee13f42ad4ef78b2e06b2774c2652156014407386238326098407242658c4603bc02b8fb50c46015c0298ef701ce01440c980df0042003c774826515fe05bc31183bb00ae01dc109827304da3c447a4815907fe170431581d91ea70a5c1774f4981ce01440c980df003e435488881670a46147488c4f118b5606b2787c35f073935a6300804d04860b040ec46238c4618bc6b44f0d9fa240c43d290389df7443444a46238c4603bc0298051222643d2768c36d06de07626b4c3bb00a205641ff46238c5e3b4407386231ad13b4631783bb00a23b441ff4ef196fa02d45864ed181ce188c0288ed102b243d2768c04f00f2)) (q (ReplayFast.packedGroup 6 0x48ee3b787f4913f227c49e52398886156a91bc04b228548d62fd87650ba61aba8e8c13b0ede0bc27a8c6871d913bd603991169c8f02d4065818f1dea38ee421885a9c733d4471d806500c638e271dcf511c8e018471d4f5180aa015c02c8f50884310848e84849a42e0ab442452338c360782442c1190545001e003808286fb183c02b8475231e0a441be8817110a096a43dc89910f608e2918c8a10739487e302921ea45f1c74151522d87f20c0a915c30d05e1235e46b8516a453011c1f052278a4643ea912c605009a0f9a911c02d0105046e08d84e6a443174c2e18768800f001c042521f809a0f9241cc0290c1203bc3718839010104ae09581c8820f098408343ed8c121b8c23b83eca2fb01ac8be521d8bee108c47d51d78096475a47dc04711f545f6081917ca36317dc8d8511f80ea447a90bc2ad242d486e2fa87b90cbd4866039886a879317c41e4441d8c42107290bc5ef0391485609b82caa42710f43394efb852e0bc2424cefb060504ae424812aa423185402b80ed04ae0204907cf6303c1107620e82d0a36310641f143eda3620fb2906c03905560722905c06105b2463a7b9c03b080a07247b99140a4130a5c1c682f0a40f14fc29552058b8243ca901c137211d22ce0a681208de322cc0c481c88c3b187437843fb80d20fea900d10d039121264248866a3ff16bc269514f84d2041a23ac60f03c111be237854308e93d2e8a78f4aa3fb00940ad80dca3f71d142ee51f991ce166a8fbc59b23eb226c47451f3852e0b1a8f8c29f222547be11185dca3db17ec3e551eb8a020f9a8f4c5cb0d5d3d3e2238f4ea3cf15bc3f251e58c4e43ea8c1c06123053e3604b8f8ca3c715ac28251e18ada11aa098c1310241477e2f187a70c75477602091938bee0f8a7c6c1fd1f19453e28a8fa29f1b05dc8ea919302da3bb47cc8f8d1e96453c23c8f94a29f3e2c16c914f1f29469616c914e8de31bc432f4ad58c3e4692554caa902822b5254cca9915960c0455751db853a04828ecc31905e518fe1f183e10c02141a31ec63f0b6618f28ebc50121414756034911690e31e9443851d180d23b628dac1730a0d469638c87af0f25464e1078f99232601a48835195887e02b2860c38d2181464e7cc9117220d462e841818ca2d718341f6515d8bca18e28a9c62707f9453e7d9915d22c945362f9865ea28f1f2c38c87c8917322e47d951438bfa0f8a7aad0cb1ea9446e86691ba9077035c41d81e0a20f3e542048f9aa0df152428348b9917221dc0f04f698cc6464a784c62f07f93b6631083fc928742c48d249378c5a446a438c60f10e124c602b9146925f10348a641cb835e072a494c60f236907ce30981f2924f015c787491d86ca450a47ec7d120dd23ee1dc91d091f30b6c49448f180ae46522dcc0610b7123be1dc915291cb0ecc8a748e380ca462a470c7a11ed101e60d7807891bf1f3478448dd8b0a3b621e6c1ab220d063e0bd818e838b06bc0e241c9835e07221d8c3b1079906460bd8190831b05ec0c6418b82f6062a0eec1b103b90fbe1d983ee83c306c40f041df8362077a456c7ad22d5217e456885e913b23c444e48c591e223ba44fc8f1118920f644f883c908b2394422482191ca208245bc8e5116d21464728850918724744614843923a210a44dc9371135205e49b8816918324dc46048bb928622ea08bc943022d10ee493843a91a3249c4684879926221e2005c92f001516fe47e85be917f23ec2df48bd91f216fa29ec8e30a7922ee46e853c913b238429e489b91be14f221dc8bd087521e645d843a908b22fc21d4337913a0cda40bc89b066d086643c8218822f211408b400b902e002a410c8210015474e31383f6a2cb01948b242f587760bd2168c3bb05a144f60db913ca2271f3c88941c78bd6071a7d9c0651f653a5e01b8e968187060406147eb8f9a1faa771c58b1dc515de1dc85769ad306dc6b44ed1836e3b42890c3b9224144761dc911c814f0ee4053412183060482392c7cf0e49089e0dd822688870ef422141d9836e07621f0c3b907c10f9e1dc83e68ce71f4433947e98f9a1fa23f3c7cd0fcd1f963e687e487fb0eec1fe42a3837a0a8a273c3bf09cd066e0c0819a8fdb1f343f643e387720f8a1efc3b907bd466e315919aa1eb01d487a48b1877222c285cc5752171474623083e2a39f136c29351cd829200928e5c8150ea6204a0f1c60f036246cc0f151c9857a0d5a423c8470255106e20d90f2a38f18ac87951c580d243ca8e1c01f0175470631390f2a37f19a435751798bfa45e243bc89f10ed46f621f8470a37718943c951b99af618e28dbc395060d46d63d28087236735ec31d51b18a5e18e28d7c4f1235b23a4469c93711a546ae0178082a353061c0d651a78372084a8d2cf4d0ab6047c273513b8236156a27fc4ff2275468e0d8825703c1468603990fa87970ec41e5518f8362078a8c1c1b10c1e460a8b1c26300e107ce0d8918f04ae458a038c07103720bac0f9516b8bf645aa8cfc10101c544b603790faa1ef01d487b4839907244b431c519da25a20e28bbc52122ed466e1dd80730a4a0ff247bc6cd0b7e243c49888f69227018448951998ae2141a494c0570c321e8c49442658afe09928cbc38905e1465615787a31e1d242e498890a9e1f0b6c78780869223249c48851938d9a21dc44f89149133) (ReplayFast.packedGroup 6 0x4db614d8356a6d7032c0c74c4da6420b3a432c90d10c92fee1ab90bd043e17725e1cbfb189a03345e14bfb8196033c5fd5369843a038269fd1231a7e019c8915367808e0f9a9b2c71f0bb94d8e219842b00d243ea9b0c3cf08d54d7e066858b031d4d7635d86eaa6b702d4944c49325114d6610f9212a6af0dd485a53558b0e063a9a9c82d07394d461c78356a69f087c339534d82824d2e2c3818ca69315442355347879e4d1609b8508a6870a5c0a882f0a6770f3c28453218696093a441c2b9049d1b463c3878b0bb9096e12d888311411b3e36786d10bb9391e1c18e46a4af0e1492b4839882a20e27acc5751eb14c5e20493169077017441d53018e064c02690c60f1a414ae62be92b8a633157c27a43ed88120fb27b9c5f11ee521b602b886ca4ef0e1493b50af8af642ba97ac5e3263149f62fb92f4a12f162484b524f8b1a493a92ec36b24b9045e0be8116843306cc10c443b876a10ea43cc3b510f121161da8844a487163499d52338702490a125c36d2641041e03681068217042c12543c980760f22913c06524653dd62b3927c91cb189c913406380c6239215ecf750f421e947f04119857a04628f5c60123d54bde1dd92f6a3bb109c8ee4f0980ea3c2289ec04d22793d663e6845f08aa3d64873533f870e420c83e933ea68349ec0cb9072a67f163499d818d0ede04ec29543358ac2129c2ce4233866a08ca936c57f093649b299ec93f105a3b8299dc3870fe9462e09d918aa673079489952438b0a490a99bc56d097a16c299ac35d072d4cce2c6908320fa063416e87f4a66318ac28d83fca65f15fc2cd532d8eb6141a6a0cd431a82156a28cc519031938ee0c78e3b01e94cae2cd9329832e1fd2993c37b24ad14f621b85650a794c9629f854911231d6c448532382a20e3c17653218eaa1f9a6fec35f24891e6e35687ea866f1e6c6fe425986ea08541cb833705aa0962232c45908ca156a08cc119245d11d602b8474a3d7012c8f5531f807617c41e5531d8cd24c6e31386d2a633182c3d0863aa62f01941f65315801a43ca989c3cf086546e68dc81e0a36746cc0f0531185b2078a987c7530fd14c360358166a61705b429548b980ca22e20f9c06503e54c2601d85f11ead42ae00e90aaa29348348a4886881f703ec87848b98c3622e2906c5f124194c1e20b9302a60b43e43ec530388be22c2980c7dd25ff0ea4407424b8496118c06052fd8da609aa97dc183030a17542eb80248c471404311412b8bde0acc09552f9808602ea97bc183030a06e403a8024a5eb106430e52f384d2038a978c5590a8e061406080bb25df011c2354d5f8a2a28ca69fc06f086120ee12b861508f620ea03fc40100fd34de2c6818e9a43178431c487f90fe229a689c47b14ad343e6898d0f01d203ac6904d0f9a1e03b469f4d139a2634dc0778d5ea5db06040d6509ba106426a975c61b12254ba65e080cf17f137966ec8dff080a379296ec5fd0082109496e52e786324b960ac878d05e14b8e0c181850772010401252e18e8a1c9296fc15902f1359e35f8d66a203440435852c79bca101c6ec513180924b1a35bc5d30d6d001e01480068bb3060c0c285d922614b7622f83e2a5b7172c35b52d980aa01f296bc581256545fe02a917ea5ab0de41cd48df8ae60db446f52d3826e0c740bc46918d221a742ee52d18b261e340b1852aa59f1f44337855aa59b12e41e98432a59712e4350857509b60f3c95b85030b423b7a964c4db0a094b1e16292aaa58b0ee41de846aa5871a6c34785dca5831d343af85dca57f15fc91f81970b35425e10a80cf212d4af62e685c10ed14aee219842d0c4243ea84bc3850d96425a91fc381247d4ae6066849d105e063a95bc64307e210aa95ac5510a9614aa959c18f047721542cd423784760cac11b52b18cd6110a957c6330f8d4ab62fd86b10ba61daa955c60303b14aa6350846a993307941794c6f993231bc17f8c5a99330c0417d8c98a54f124494152a5928e1fd2951c6cb04b54a8683b87f4a1271b2c84987f8a53f158c869491d842a247294ec4e302414a6e1b490e6a533150429552978d824a561c3858d0fed4a4e1b28b708dd3129c374488b84b6222c24352918e3e139a947c25b10ba222219ac33505694a3636087f2a517220c12d523f8afe48fa769c5691da54a2621b8450a50f1ff4942c7550fd14a0e1bd86bf0d3f162437441ef83de44ca349c69f0d26177292fc58524bd4a061bd87f4a4ff1b2c79652618b12498293ec3630e721f5a931c36f24c549ee2c5838724c149e60e682c6a4ef1b043fb52698ea649a293ac54b08e149ce2fe83e4a4e342d43eb526fa14a1f62936c6bf0dd149ae2a88470a4d30dbc3fe856f0fd1224609b85068dcf250437342b786c60adc3eb485991222162931c56f24c5499e30083e2a4cb137c090526390024952930c6bf0fed497e3ba87f4a4bb0734164525b92361baa92cc4db0a51495e36086e8a4ab1a8c8735253918a1662374c6e90fed49468718486a49f0e1c3fa907f031d232e31583f6832303542c586cb090e232c467882b1136217c4a481910a261fe2926c8cd0905223e36587f6856f223c15b524ba116434a924c7f7119a121a923c4db0a0549162b3872f0fad227644e894aa4871e043fa5241870248fe3bb87f49117222c46748db91b6252a91ec62b2389))) (q (q (ReplayFast.packedGroup 6 0x12e49c74ee5a8421544772403f807e05e2a1dc59302a6136c3b7852aa69b0dfc9a654398b821d92859c38124c1216630f879c85cb05042c382e510b2063215ac39721660ad2a1bc5f50ec9500e3ab85dc9d47008400980bc8e870efc1dc85028e7b500c45045b78e8616dc39e4e4f9d46393c0748efca86b0dec930423586ba08d2a19c3750eee1624950839ea7230c749c854319e263ac40748e64a85f0b2c02482c8a78f07449e3539b8b1a0e1c0c64d3786da1d842b987ec94870e1c69b4a3794861afc51b468ba7361a2a9b7c5cf0c4a4dbc012539b84e64e6aa16c3f1086150ae1ba8396a85317e42fa82cca84f0dec2c4839b20ee4902a12c35f20f5508e26d9421879e43faa0fc5fb0d615076066924ea83742643fb541980ce43c22ffc5ff0d6145a63e891688d3f1afc24f869e82c3136c2b883cf0a05056e0b0815b0049505e1bf935e85bf0e042c6924305be06329b6c7cf26d95056021804505993bae2b88eeaa8271c648678762a823236c28b540f89c6156a851c297071e428aa06d07728170d741ce523b871e48ea8e8c58d070e420c83e91d0a8130b1c30182ca832b06544a15351852e4d42947c215251d424e2c49092844f089c1ab540780ee03d2a02c5750d421fb2a01d07d24854e6e9cd868aa79704cc9e5539b96420e149cd8b09042a067c577936b10b6221c9518b84a8030dec1ce53ff8b26066a9fec6570f954fee32c87caa7f3196438752a3870a033c95153f7888e0f229fac57108d54fce2c9816303354fc63158794a51f1b0c94753ef8aa615142824e3181de38c29f6c493019e03ca9f5c77927d3135c28cc5870a3149262c4924882ab05540f753c38ede04ec9e14eef8eea493a76aceef05ba3b529f3c4e10f0a1d249c053c1870e16349e09294a7cb0a5c17653e387863fea12ec38504b94f863b182c8a7af35b469980e91a993aa69eb8ea8a7bf187c3ca53c589ce156a9dec587070e48cc0a093c0a7730e0c9bb53a9870a497a848c2b906ad0976365858904ba42443fc539d8cba084a9cdc27d0d171a2c5ad5395880218ea345c3950d154dde360936b20fe4a52946c1ed05dd49e635d87f2851f0a3c167425d8d96097291dc78d2147058c178425d819e09727c7c35f0fad1a3609d818c8d171a2c34682f9061a0c841bd927927891a36345868d171f3e3c9d9468d81ce1a2c8518f8f06f60e74450907d27722e3c34590a30d1a2de458480b501ce030491d939d0eaa1fec12586ff0f9548ee9cd93de8d1b3e3c1b6837b277e1fec1ce88a1210641f4346829724764e52851c68b17853e3e1ae8b0897874ea4590468b84da2e3c3458f5d06421d549ad90b906f6073492e82cd27160d0c14b8b49173e2de42558bc30cea4a0c5c24bc3973e42e45bc84ab16420db407387ed214614fc05791191f1e20fc079937717853e3e841907d26d648cc57780c3172d3d7635187fb04951a2e18e826d039a0a045c7836d102a1e6c3458229054a3d7414b925d1f1e19d434b89c1137a2c845cf8b79258212ac0f69327264616345774f8f902a039c873853f035a0544991838f033607ac8914f5da73a039c5cf8f8f02e605a47298f5d00aa00b40e28869106e020c20084b109aa3f6a93cc8a120fa1a365d08b490eee4ef43fa468b971e0db4946829724f116d634685b50d154a36136828116924e741bd839f114241f45908ba1173e1ddc94653df9d521c3475153dd8eb64f6e09b82cca7b318943ce532186d64c8416353d781d2394a9eac65708614f4e3ac81d3059933a62558ce8a7a301ac0338178a79f154429453cd8b0e421a40dd0b110354f2e0e882cca7931d8499d4b8f971e2e8a9e3c133058d4f1699a8b08a77f1a843f5488f8b12223a5c7c31d171d4ed61bc935e971f2e3c9da53ab82ae0fcc2964b8fa7560d7c1bd8b8f052e4efc1ce53c3a4864f0683f818ca77f0e34450908320fa4efc577858d23a3490c8e8818ca77f228483e923aa77715042a88472971f0dec1af839d1142228c83e908b171e4eec9dec58917094eee1bd835f073a228483e8b490fea49043b78ba10cb21f1a9d3c13705324e9a9bcc1bd26f14cce1bd9332a7730a5c0d6923b871a05445c282f10b1248ea9dbc53f24e94eae9d593b586be4ece5cf93b1a0f62e125c7c727171e1f5c5d0853324822d229d7c7d1043e0d5a9d6c36b03ae1d6416453aba7562c829b5c58d26d54eae14093a99612425c5c25333926624fc99988aaa55f1dbc95751cd8cae1f1a0a7c14f239942de85b885aa74f052493253a5872e42140c653a3851e22629d0c383031d429e0c18299214d4e2606d9388a6b7075409982cc913f3b4c44f935aa73f032c1c19354a73b2e8417f8b48a737124c5c253998e06093a9cbc76305954e56577935f17094e4e2b89360a463420c9185391852e0794991538f879e11ba9c6d085031d4d6e2b4868726b5079e1a5833d06a247ba046c1e7011a084a9c5c34b067a0b229c4c0d900494e1e218845f085d4e1606d81e704d54e0e32e87caa7030a6c392537f8cba1f1a5c7c7270eb61f5c2b38b8ea6fb1f649bdd353127d4de614c8024a4b7496c453537782d2066a9bac571079e4d24281528f9dc60e0c9475373815202842365371a6c6003402090fb0861089e21e843f044d4dbe110826aa5e3151c2ac92f108e147be85e91ef06ad) (ReplayFast.packedGroup 6 0x430c33a86a114be49b452b50c38d1a2944021855f14b2539c69b8a4d181f0d6ca2e468da9ce157c52c947f14c2430c26d95170ede1ddc527868d148e058c607468da9ce538ca9390c314be295c35f95170ede010c299853724f62524415848307d21a342965517a9ce538ca938a5f2a2e431452b551792962314a7394e32a4e545c52f50c3a9ce157c52c947f14c2538ca938a5f008614cc52d877514ae4be4861552786d2200c9df55258eea40e2a49d493115151b683c927724664a045258a4f0ede0794a36547f8ffe51faa91c62107ed51762cf845328b94be60cb859e8087157c52c895112aa539ca71855d0916010c52b849b092a297c52986a1079e530c23785a10aa210fc76f850b21724be2a90c7fb2891190e24d8a568087010c245855f14b2538c52b849b092a297c52983cf0c8610aa021ca570916157c52c895112aa539ca71855d0936125452f8a530d424b2c1e7846f0b42010c3138edf21f642e4a7e40438d42530c2a8846f014a296ca90836f29fa02ec87d80430c42142c3ef870eaa431a8469b8a4d277e2074401951f94c22944a8ec35b06024262a8dc695242554661c3925ea8b70d6ca2d551794ae126c2cf468d929621741c3857f0d1954562bd859aa7970e149955383864e4e0a9c2c39127094f2609b93c8a6031eec980488f863a4f2a272c385111d0a8615084e491cb01cc4725513805a3e6212cc88904b108ce1b0823283230e1c0c851fd80d647f2982c56326094cf699e8ed284bf15fc12f859aaa23395c2078e70aa1f0b248eb82c6aa1b4afc5a7550b86ca1f5aa84c56313a5541e0ac9188a6674ccc76955059da62bf2a81c62b0f394f7619093dc916704b445954dd8bee5372a80c60107cd526e065949aa9ff30949de8c34a743032c9d054fd802e003405d54fb8c5e1772a7cc04707c54d9e2349366a9ef089433954f5a9ae536672b94d91ce153ce1b687eca4a7494c4a55329a6521672a78c57f250153be1a18339059153b62bf837b109553ae2cf94e988a60e7aa0ac37b04c94466a0a9118a9cf158c53154e5895212bc5b1413189be04c2a71c56114a953862098ffaa6a306049a854df8d4634daa6ec04707c9535ea6b9003080e407aa6dd4d71cae53662028e5ea9af10342098ff4996b15842af8cb4988715842af8c42a9ab0d7ca0048b389c622ca560c5610abe2b02a69c15927c9534645883df0aee180416654cf8bee0f92a66d0852815532e1ae8b0ca9930deca5154c78ac2157c5ba54c586da4b043f6532b8afe4caaa61c57508d54f1614c93c48d6f171435b54c18f760b3a9e2c34f05364f128d3c1b7234d52fe1f180130bb904c614c813091670a6445952db8b824b6aa5ec379073952ee2b1856116fd52e62b18561158d0376007800d01b92fee1b58bfaa96f158c2af8b94a96b4064818840d1cc952ce2fe83dea6cf17f49b354b186ba0d7c587423b8b0208ec0c654af816a2b9a9c6c379271952b60c98178a95718043b1483980aa20e2a54c1530a5101b6035806d27c9529e2b1856117e927be1ae835f13dd32f62b18561197952962e685c10ec54f860db81bd27c1528e1af937b1f1d4f862ed85c927c152866fe835f2169527e2c08379293b167442a818ea9370e0c96b54998c2a244aa4bc3771dc2502c5da4c3d895e12a461e52b38b020de4959549585961c649cbd409272d524e462859e94ff0d741af8a7ea92315ec28b548d8032003409c54038e8e500a84cc37b2132497aa24c57328914f4e271872099ff0d7c8434c858c061d92640cc8119fe3212640c731190145260179148a61b51aca4685dc803f007c9864f03863e4f4a764cec901d23caa754cea91e054fce00793f2a91f003c00680de803f007c00c80dca6cb42c49b2855aa91b42ac01180dca91718043b547218e420a8aa44c29105cb0dfc17254778b12033ca3b54878ae6140aa42c5fb0ed5520e3ad9214a8c70d6c83d536b870a4daa871d0e328c552062c9915499031cbc640547f86d24c3aa3ec35b073951ee1af87d8a8f31e143c48692926b18ac49a54778d96518aa3ac6490f9151ce18b9338a7870e340f283870b1a4ce49e182ee8f370dbc3cd5471a10a50aaa37c36f06ad51b618b82eea83715c4239941b08e151ae010801b01b9506e1e784d2a76344d42834cff8e6a33fa38ec71d0ec91c8e39184e305452f0e1bd941a89cb13943924aef864e1f220a1c14304da2f0a0a3c35b28b9050e9d88b21070a2bbc9b5885d129651aa002c147000a050aa35c88f170951a63a990b8a76351a45e1828127610ad614882fb05694ec63458b37173e0d6c9d85469833e2d6aa33c78d0f9151961028178a61f15cc9875463886e124c243546181c2066aa2fc03d017951761bd945b86020e6aa2cc6a10fc92f0e5e18b08a8a7127c2415451a10641f45219295018a514aa21c09702f14ece8419442978751449d98bc2a87f0beca1f53b396b61a2c59b836104ee4ecaa2bc4650a0547ee2ba91faa8ab1d4c3e254538d7609aaa28c2731785513e38c8794a3f71a9c3a887e48e6715d43f587e90d2a1a9c8fd47298e521ccc2df544d8c421772a25c7530f9551263a987e4a7e7003407051c3871e4fca8c2c04323864612a23c719257a1e52a22c1e52181510e4509334a8831dbc609543f86ea4cd2880c5fb220150f60b98432a71f)) (q (ReplayFast.packedGroup 6 0xb6400188e3230637a2001c7cf10e621d442788370006020c287802f0f3a3782082c7cf1b7236cc6e08db10f2a1794017879f125d02fe6db8607040a38e410380bf0c4a385c6988d931bde10348c188750db220dc47f80070106477c6a5802b1c4609148988d7c817f181c1028e39040e0d3c1a482ed0c62095416c8d171b1a361c6c7840d03e6354c4368797060a23fc48386d9116a20dc913916b08ee1b0c6c4810505aa361402680071a7602841228461017d0b5620682d490db15342a9852884ab15342a985290c0e463c36c88ff10e60fe42e08207040a1f443e687970f3e379c12a825104da09dc358886d185234ac6978d2d116f178436f863690db181c102886d1a564564696486d8b82181c498886d060509563cb879f0c0e463c36c88ff10ea22dc41b887307f2213c2e08207040a0c1412a86dd05024a1c6134c29840a10341818ddd054a44f2613c2050c7a34ac181808310db0a9401381d8860b345c6c6840d23be365c3d68d9084ab1e5c12a8401234a186c2c18305237230a2182c4010f3e1b2c6978e1510da18f48ac8305093e4c9a12ac7970f3e1f3461382551a5e38542068003060a4a8464d425584ae094c12a86c12126329a613cc27250f38042068d28a3731afc7034d8385b60b8c6c1515d9ba6370416c8d929d9f34a46f384071bb53a866ed840f1be937566ea87a51c4d3a7e6f384051bb53a6e3d28dcc9c4b1f443e781b7077218142ee460d8c1a183c6d94ddd9bd237742038d2a9b5f487c25b92249b5b427c9844d95802e110a6a7c60129c534ce253867d260927a62f2840522810ae615c8884924b183c31d48938f5e44da344c6e10cc608c434448338c1e46e239fc37b0ac64aba38ac55f265d16f636082648b7712cc06585208b730de42c0884a8b6f035494745b386ca19fc98245218b02158ca4e445d86da15bc94342d785fe50aa16ac02f0c1a452c8ae41dd84023f0a00fc7b3003e045e0ff8fc282075524814401f8f3e1ecc3d78741003e1004806905d041e552473d9029005e466c7c280dd85b22124aa8401f8f66007c06e8fc30402447caa640dd8f66007c06e820f2a9903763d98e0f0f661ebc06e905d020610048cd8f850e82194c30f879f1f4a06dc90f88b109d207741578f4507ee0ee43c28521022e17720eec2d90606224c0ee86d90b71040e3a087b30802466c7c282d90ca61e7c15685ef02060f94274830303bb225444989210db255020bfc34d068e0bb208bc43d09fd040e013884881bb1ecc708401f8772196420086530c3e1ecc90e801f083a040c06e834906821f3c1a987d11ade1b4c2ee94bf1c4206dc0dc845f049e36bc6e2826b1c3a08c412b89e881bb040c00f840123361d043d787b30f3e03747128d95223e370c08b820f1a65045e16c80291092081c6d640dd8802007c06e801f0802187c98a4103803e48743d98103223e3a82081d21d0f661d04200801f23363a6c6a687af1d9e353c3cf82d901ba009c02688491d3d037604e86530f5e187c1f283e308ba115427f9544813b1484465401f841e1ecc3d78741243a41740818ec10052007caaa886e803f040c3d9921d1d821e7c3d786530e8219640ff8fc300ae027400f82d322ca463c0ee861504a21b5c816409d80523f0c02b905d08020f9490f8fa5242e212443482d9106e01f407380e9013a09449139028813b3e14793819301b9007e08187b3243a3b043cf87af0ca61d0432c81ff1f86553c22e905d09d2007c091802900ae06c41038fa5055a17bc90b884910c2219c16a82d705b20fe449183070b6e1cfc1af85bd0e2a0e744508117001605fc04e8898803f13a401487b30f5e41743a0879f211e3d14157801f0b6616ec39f89250312554a00fc0572416078412880291f0a20cc03e80e9003e3c9a419c029106655568869553a42e55461038fa4aa9f417420083e31162009c7d2921710d220dc013805700fa039c26741038f6639ea00fc1030326007aaa6ce7b2052102c81d4f4785560ab47a3554b805a2122aa4ce7b080e4032aa3c43d08e1551684783f6aa8700b404047418f661edc7f2461b8c361d02aa0c73f0b76482a309c613103154fe7cc8fd91e5f0acc797553d89de3d12950c37b0b0a4a84a6a553b8afe494c940553986720cec8cd8f0905d954de269903aaa6b16042ce8197248554ce2a885430a0554c62c79258aa5f15242d8552daa5a2af42508ac2aa5b12bc2548cd2aa570e04994c57f2651545e2b88502956f12b42598ab6a08b3e6482282ad1fb5456e2b6915b0b61539e1b487e6a9c715ac8474c4d86d60734626546d864a20249fe52e58afe0d7c1bd859d11ce23a4479907d211620b494087d707361dbc39382f90f8d4abe1af932f265623a4479908b105a3e3c3d1839aa42b0a5c18692148f531ea47c7526f86be19fc937940aa1871d54a79468d923623b2021c53329c6539c2af8a5900861a34528837b218629843a990b914920d74a948a5f2a2e0be49728675073a2284453907d12364a0495786eca5cb545c17c94e729c6157c52c90c314c21d4c85c8a490d1a2944a948a5f06ba0dec2998d37103a293419d833905f6293c972946d14b5545ea7394e30abe29648618a610ea642e4524868d14a254a4a8b8a5eaa531a84a90551786ba0dec1cc88a120fa498452b50c38d1a29441bd94e729c6) (q (ReplayFast.packedGroup 6 0x11f21d7c3bb077253620c5c4010b9e0eec1dc818b29b62904738418b8776397c0c583af07d6132c3a18a30899710046b58d4b099511f61dc83bf290d0ebe1dc83bb020639dc6c284ef1c6e10042e385cf07720eeca6d8e710cbe062c3d98e790776397c28a81691c79062e0c58a3f0baa173c51986d31af9062e51585cf077635ac2458e771cbe34946c28d4b0baa0efc6c88445141239e4293852d0af2164c09d86d31cea28dc0c58a310d7e28f20c5c7130c2e17b427584ed031628e423e91f5103d062e1d786bf0d7a207c4a789df117e239c84188bb0316027c4224a0987720eeca6d8e710802171c2e78a089b2310042654a2b8b8e173c20083b90776536c738865f0baa0efc3a185030a7e15cc3578e731456007c2934a41a436040a515ca2b147e19f45204d8d9a96069c2694d89834e13526c2c3b91cad25be0a1896e9a970ee41dd8ecf1a9635ac6a1c3bd077e350a6bec6bf1ce935ae1dd83b91ad6395c72f84031cc935ae1dd83b91ad6102c2088ff49ad70eec1dc8ffb080e40626a5c3bb07724b1c6934d49893626aa6a3c56d258916a61de83bf0b4616a42ad4d438b5616942ad4d3ba13e485a69cc30d29a534d60d981b5102d16ee1c185ba99630334521425584aa38423a1c5710e85326e1dd83b90cba31be04b842e98bf02542164c298b2652a24fbc25713ed309e27783b0944b17042e586b29413007c32f407d81d201f24f4c05301da105404049698bce18e249ac761242924c61b2867f0ac61f62494c50524ce141a1e5c03b0795242631588ee916f1e2429348af8d7e3882438c3f10a4d21b674d8e0c906b14a43cb48318dc246021d5c70d075518f613486d68c6f0e142b1932a80bf017c23c916a8c630eb4407462388fa22ea297c77d22e10eae3e683ab0b5e204a1f7c3ad10250f064b9867d12d10d566f38d29081637d2001c1f500050c163e887cf077653ea175c56325c90b7631682eb0f39080e3e793f08007080c001400780de0382001c003000d0b566378c8b18be0bf465842558b5e37d2122d0d710ea20dc8bd4085944a1ddc50440838fa21f3c1dd944c800709540018ddb010a104c2f28083106e241c4928db68107020c6db4085800637343e787cd0f3e1e9c70486030ec6321416293ee8107015c0824063877624d2015c8af22d9000e6e6806304aa00ac001806b8f4e3822001cdcd00c60954015840d1b6e000c014806b0bc2178c70d808322f501ae014892e805700ac28082d48007000c71287cd0bc2178c6a48e1b048a11a496d40039b9a18cc0318255005636dc206805907d2389430380031252078c49282d311fe241c36c88b5106e07841f78fb3010a0944067850f01ce01ac3cb87cb05ba09146a142dd924a24141fc913d05ba0a94182406b8c62352c6b5806b229d0b7689e83e90c6608143868431017f04dc90f402b805636da041c837017e241c36e863c8057103402c8e250c0e0b743cf87a51af23834015808310621b6445a916522e60fba16ec40d00b238943038355125e020c49885e1106220dc12888b5120e3ecc31e86dd0d861b5c16e4355805635e216ec0bf1c310b56206805907d238943038605009a18cc10287cf0f9a0f9c90f87630ed610c425c879f054a0734162846108be12ec16a82dd010624c441a825107f20c168db828c85bb36ec2f0892e85ab00a40158d3883e7013431140639c4a181c30283b9040a37343e8855706aa15341a48545069e06dc0318d1b1a3e24d431382ef1a6234bc3d282db03e634d416a80bf1a5a22dc47f86d903be1b2c65342d59c4a181c10282810e0644f469682a5116e48b4482406380c60b546f580bf0e0637c216ac0631b9a18141dc87d10aae0d542a68545036e24d47028247017e44f438182a51baa37144938e2680c737340318de71c4a153430281b7077215143e8855706aa24d42f086071c1a36dc3d2890921ad018e36e80bf07820b5436f8e04800737340018007840e3802001c003000e36dc03187a50c16095486b86d911fe22dc05f8e0480c71e9430582550dba0a04031863d0c6e1054209840d0bc20b741828dd70e1a378a182c30522790b766da8db11b664c1c6dd40638f4a23fc48289070db20fe441b90d71b02015416e8303020a0a9489e8db0800f000c12a800700c636f437b8dc480c7018c02b8871082614ba182c2a5124d001e03180bf060a17840038dba860b1e94305863711fe1b6418290d710da36f2182cdb700ae24a2031c7a50c161b7405f80071b7636046de85e110da18ec47f88b500c60c12436c40d060b0c146d940bf8fa21f3405f400780ae021c36c88ff10ea20dc3d2860b124e0a9443689290106001c8ac85df004e076412382451a8d21b602b808710ea20dc082852f881a0b52182c7d126350b566f38ddb1c0e189c7124255840a34a20f9c7d10f9a1b7436f8d2d017f091c2ff4003840e0d3c1a482ed040a000c6948db7017e18ac7064105882646aa05fc05707761f443e781b71c4a17742ef8603017e38040f981050f3907ce6c98e230f4e4c42082c0570f9e15342a9852b0f2a1e7c9888d8a817f38042098dda8007081c1a7834905da081405f8e251d9e38e43e781f3000634ac68d8d311a3a0b643ca85e50f3e078a001c1f3000604120f9c7cf1b1a364c6c38d850c1a1e743ca850f0f3e0fbc29789e88007) (ReplayFast.packedGroup 6 0xefe24a945c865f0efc0c089950332273439f89d30f9a15cc8588593137654741978988877f26540d083bf06f627042bf89b3265e4cac47388f30ede41f441689bb07821fc41c78151139a0c6477d947d13110efe1dd83bf18511fc63ba92808c47161426b855f0b32239c83e88d50fea1fc428b83330c4526562888994803b4cbc00e859e98bf1fec9df4ab786f615fc504c56314112906259859e93c70d7c3b349df86f60eec940876f0a5a04ec83889df24c2278a51fc7ff0f350c261c48308947b15fc93b4a39896616f61c285bc93db15fc08749c7a4a648fa46ec19711b925c63ff824a86130c2477d495d92e225724c1c5632a1525c606689ec92bf20244acc6570f91144614481a704e6144424581ab1382067c4b8898312b20e0c4af4971938e260c4af85bd12e128de87c90d2938f010c4c1c983138e4ee44bc4a33870a1b2c06792489463209c3ec4a2ba18e3b4a514c38104c9288e1bc940a943f287c51190670f463faa511c7a10f4e3fca50fcff120da1e948324a1b870e097a505c36d25091446089851094130d7c77949f785f60d6ca38934c93cf0c5c64c49db89a240ea4d9c55f13652766a9684a7156d268e07f89d89187230c476499b86021cc43b787a88737114c1cd498f86ee0e724b7c36f21cd0076245855d003a25524b5c48f0b39259e92588e892cb15f42c089de92ab15844d1494f871e4d0a493c75b268922ae38584d287730dbc92a432f826e0ee215bc3010e620d7c86982b7127e0cbc45549239006237a478d0a525a9173e1b385ce8a171d541b682ca87730ee41df87610ae6142a17ec72f115d0b9614882fd0ef20b92457c35f24e11d0e1b190b51ee9185e28a8f808bab15cc28245cf852e0c2416545c787120bb22d4c38504bd13161bd932a88fb18cc21744299a92271a1e0c98f246626ea1dec8e921163dd20fcc0151381066607f8c9b1335043e254859c821b1dbca78402387760ee42638c5e802b0054288865b021d00761de83b9255100560d480230b5e00544b580ff004607e44b8848b021a15bc2ea85c7003a0cfc87386750d6609f49418964803b008c0cc810c802b008c0878511085204340118511096e16bc00e8015033243549eb41998f9a350a00ac7cd002a44546a14023877a04342b783b9033211b401180151a8e1ab405d41998b9e043408785c707760ee40cc87fd0cbe083c21641998baa173c08686d30ade03fc2d885910332044c5118a1f1436259c4ec86bf09220f02089c3bb0772044a0c8c43709260642089c0970859043607f899b138e03fc08983bb077210b408681a112f2255484e89aa8783033478b41138baa173c36985c70b5e044c35784b7098a288c50f81810d7e38846a141138b56169424585d50b9e1b4c23e8d430302044c70184c5138e06041e044c583f212dc5118a1f213a276223ec5af0baa173c369847d096e288c4578a1e88fb16bc23e8a291472131451d447d8baa173c369847d138d131633e8e1c88fb16bc457410f87760ee4288842f0856043c4aa83b907761444215842f098a16a46a187cd08fa06944ca89ab138e50944e9447d8a2213141dc83bb085612dc21785a50b52350c3e685ab08f916a62458077030225e44d5858b019a0e1c71d451181fe266a276c58f0a4d132e8638dfc898b0eec1dc84c3085512fe3b587ca88fb122c2ea85c70d5e173c00e8023098a1b4c06f8e05078225c44f18a39019a358a1e0c023003a037c1de83bf078211f44ed8a29019a359a23ec67d1476279c21b86bf070e033492441f9896e12fc4b3418b8b1e14a2081c10f09a503fe08183b903f203fc107818a875f15bc088c58f0b6103fe081820f02221c3482881f9080a0ee4081811101fe3c1c0fe86f904ee3eac803848113ed044626583b9077637940fc810308020ebc20281110772134c2d4900c875f132c1dc83bb1bca07e40818401022211f482840ff877213b4200810301fe132c1dd8de5075d13b600e810301fe008c13b80e083330074011819889970eec1dc8e9f1c0107e61dd810303f207f47d841f98776040c0fc81771f9907e61dd81f91f2a132c08144eb8c2a482a265c20f203e05b40b98f6d1e6a460c84f8f4888fb16a426943af9a86134a0fcc20502050446088818b83163fec202903083171024201900282070ee41dd818b29ae35ac1d783b90776062ca6b85c70b9e100432f84cb243635ac6a5810308fa1d0c6c4881282070ee41dd818b29ae171c2e784010cbe132c3d9921b020613b4275879f1a96249c40987d311e207e42039027204a1c4c43382071f2907e61dc83bb0316535c6b5848b1fea402c804871310ce3e440fc86171f560abc16d88f9141615ec288855f103e46b42794867805a485c2f782ad10ce248c39d48f187720eec0c594d70b8e173c200865f09961ecc90d810309da1e7c16988f12012253caa58f90929f0ee480485c70b9e197c3cf81f905e6185c15781691e6523c616983b90776062ca6b85c70b9e100432f84cb0f66486c08184ed0f3e00bc2039027204a21247ca81f905e63ec447881691e69249e2008d8d1ad5185e80589271f55040e2e383b90776062ca6b85cf0802040a276c18b07760ee47e684071f9113ae6a5896f022635aa081c65f0f7e040a1d7c7070205062e6b5818b09961c1c1d744cb87720eec081447d8ea6))))) (q (q (q (ReplayFast.packedGroup 6 0x8c0008e11006605b400440818f9e15143e685530eca1ae4300850480cb1eb435c91350a09002603287d10f9a37346db8d8b230621bc872910d1e9235e48eb8ddb00764c24114941f1c0a3d3c0048df480cb000c6d0403382da00040118e11006618cc03487cd075a203c8e387c6806700041a4834f05da008c2f186331c221f3c2a685450f9a154c29483ad101e204c3cf87c70f3a1704312806500663a7a032c60d0c7623fc36c8db70102019412a83ed1c0d02066e391831b0d008e700820f004501666e682ad1c1100ce02091b507c9008e69480031b423804708800103fe00b408081df004600cc02c80811ba6078c6e04081805a008c0198059069e0d24177800306820b246e68db7055a0b6c62d40599ba236fc1228e2280670d241a7919b05da00ca011c7090046000c1a78341059200b46e68e091bce36dc6fa82ad242e0164636886110d222d441b8fb3093e02020f1d21710c645ea0efce011c221c243e687b90c61040670887cd0202380470880010e121f3431887090c42486c0ff87d10f9e1ecc32990ab1db2143c6e68e091c1a23e46db410180120d5203cc7b9286d015600180551b3a36a41578d7280ab24e415682b31aed00ce3d983a080471f34004c70d0b5e0fba000ce110756384400181010002179c2f085e326023692000c0011c2207ec10684290c16040402a800900ae0b4c0018079004623fc48388b5106e00cc9118daa8067015c00187b500661e5c287861b2446367a011c60f0f9a008a03cc1011c2207ec10684290c16000402a80090c1e1f3403c8901004718e4011892480f3078c0ef81011c2207ec10684290c16000402a80090c1e06c4886807922e1078e70881fb041a10a430581010002015400482e10c1e0be43e68a270eee0ea431d8a1111fe0d7c1cc86d9114211d483e84e51439077e3be805481fb24ac1cc40799c2207ec10684290c16040400080550012183c00187770c7623fc48386d9106e11d436382171bf6369c686802d039201e44f4836106f9002616980030f9a366c6da8dbd035e179c01686e304a618241d489690012016448089031b664434468803300f23704114877d22e2198c6dd87030d6a204c22286c50b2e12d202ac0010202182c708820d03f610a400187cd00aa369c6de83a90bce183c02b81e3231e1e7c36c880f11fe1b744b44055800204043058e1100061f34304805500ae077c8c780fd0db23e646d588ff07521b8c3da8d21101e1c0c6d240558202000430581fb1b6a094c02a816f1b01094e0018d9b005a1824371914b12d1077e304800300ae463c36c88ff25ea03f47cc8da90dc64c046908da481fb18248c786d911fe1f342f3896903c6008e36e879f25fd000600a81770202182c708820d03f610a417c80031a46346c6978d191a160ea40d8860f0dc6179c4b49317120223fc68f90e5221a1b6431f8d1500de008c05780a101fa1b54004800100c2072403c8d1706c208a48cd8d310522077c129852f04a2449c14681630e060ff469685d127ee47f40238d1c8a5f322c3f786c7073245c4450871711310a461b0800903620b84148852f0cce198c43d46d58006346430789691202443401180fd00de23fc36c85e71066463c12882d30066449c69891510326345a019c7b50405008e0018d190fa2155c2a287cd1a2200cc0e380791a5a08a438180230d6118fe12b805d1065040610687f51c220ea43e681010c7b0c9c4074101841a37dc70881fb085238540018da31b72182c01692111aca04042ab85450e06384c140863d1a8a11c4077844b046229da31ec5570a8a44e497780c08c17083431f44298f9a0ea437b880f0f3e1eec3da81770c7a10a22f1c0030bce178c6d444298c160d5436b82510852255468f8d231a2a346c23c88b88c17000c3e886270daa094431f842912aa34c468c8d151a36182c2f3805d236525564aa85e7005a259447f895d0db211d46da4965924a18ec3058dc092bb23fc48386d9106e11d44f48d5892ab000c6cd8da91b5611d46bd92f48853000c6d18df71b72385c6b2861900ba34ac07684288c7f18fc70047f582ee34aa31fc1771a5210546fa44499aca35842048d5c888f15142a9863e8853483caa143bb8c3e1e4a084c10901810e863e793de83f317043c94199893a0e82089cee1210a4daa07fc4b3109502161a5833d058d008e35a85fd08d9007600e80231d62111c7554023889611347fd401da0663af42249004802b008c4ca837b002a27040fc896525024cac4a588c50b3e542400e84288047008c0cc876f022603fc042411382260eec0ac852c8a23139483f8ee289030c349044113804607e44d1899506f600544e081f912ca044c940924f128e252c46c88c513764cac2cf8535292211e44d54113937606643ba89cc8047044c00a81f90a22008c0d64113802a2704240908311ce044c245859e890300544e0848112f225542b1851103322054089848b29261fd24aac01512aa27023faca43097625cc3cd87f512b9120600a89c1132a07e44b2811309161674473908320fa277c4ca837b03f200544e089650226122c2ce88e7210641f4a7889b3031e41c4a0a8511033220541dd90290902357a4d9c19903f227943ba89e092e725cc6588a3a93131454814497983f225e23fac995065f0deca0541f9865e07e21e0c37b1de5) (ReplayFast.packedGroup 6 0x25ec26d898b06ea4664349899e8b0f0d7c2c389d685fb273c2e885c90036176c2c782fd0ace15a44d189af133e1d9409b84db12d2496217ec2f71316272417f89cf06ea1e6417e8727115d0bf638b82fd135d1e6617b898b1392273c1af898521a6161e49f882d05ad0bde4e785c90bb61e644e482f7136e05642c3897506f223c43b28985060225e445c89bd133622bc4d1c567135e05d4a71499b939e1e644e4858712ea0bdc4db815911e2261445c89bd037206f4899898102262732478c1b9037a06dc18693e50672268a45cc56306be0c0447890d28b0f273c3cc81b9037a4c8c0d082f9061a26f44c2856306f625e445742f7939e1e644e481b9037a161c4ba9323034205441c7830d137a0bdc4c285631335161e18a85870a1e273c3cc835f13c222e23ccc9cf03720c6428689b7037a4c8c4ba858706be1e644f0c13b06f2277e918818c8f3306e4179876f254117964c58375136e273c4d7856713de17943cc937b13bd17962b38327063a27244c287790bc9277e4e7897b28f6542c4b087271386196440387ca8f33262c4db89af139e17442e485db13921d8c3cc82ff0ef21cbc7f749d78ac63e3a4e9c14127d527360d489509383158c2cd49bb8ac6528a172c98b130a26f44db82e512d926cea49940a935712e49b049a3858e04dc9f049958fee1b842ce4979939e1cc44e4438b87160da485e4961939e19fc4bd47b18ad6136c84787b10a55037e0d489510356037c4c8896112d925ce17d839e92c30de44b0947c92db06844ba49619142420c9af89a681bf06a406f8961140e06ac0d089ff13ae2804066858b19fd171e0dc81bd0b8d25a6a1090f292cb0c5c9bf495d8ad616c24aad263125624e64bd80b5133d24de25b85b081bf06844ba81a901be25420c8c013004202ec3cd8ea281bf06a400d80210342037c4c28191126e21ec77f49378352254418c892506f20d6c4c589a72136505a495c56f266e12f43509274924b06ac4c849039e963e520c8c19112e923fe04b939c832306ac0c881a9130a23fc931899106f209b449248ff835623fc0d582f9037206f4176816d0036008406f85d70ba206e40dd81b70426196497e828c8323261448181ab035226443fe8339261e261417d892b277e262c1c689a7135e25444c0899f136e15940c8492b86e623fc1c68925938625449bb898092070be40dc81ab0a1a23fe4c882fb131514360ac850c91f31d4c84748d1837206dc46882ab1afe0b646cc48d19aea0b646b848b98ba206e42ed879305e522d640a90e690f7269c066897490db4e341cf485586720bb241ac2fb2911150e2a1867290671d8490148278fea2af424d8ab88feb12bc256849515911fbe0f28f528f530504527477d893a12a45b940bd802e003405e4733924e22c49ee41ef852e07ba38bc13729c51b5614b830d05951b461bc92312741160e2c1849907d61222367c2232a351b16257859e8d271a1c3094691a10a3b8a333c5f521d918fe658863b90aa06620c8c17b032118c62bd847882bb138c0ae852a8c3716049d0461386be4df2306c57f0abe209c7ba460b879e325a2f3d0831dc5179639883010f51178e0a1896c8bbb02440458024820b179402b8105233a24922a2c06f222d14be7a684fd0ed501f6029802900f912d61af94bc88f3157c2cd4477869e1f341a08003058e1daa126c58f239d0116022824d05824aaa23ac04726ce0f9c224c6010fd9005600a8bfa888f0054a624429802a4de220dc0152805056e00a815a829f00540a743ef802a51e21f6c0150e650f2e00a9388879300548f741e7802a079a1d5c0150d250ea600a86ce86fb00543684355802a440a177c01525850b8600a92ca852300543484255802a4b02129c01521bd091600a8ede842f00542ee4025802a0092101c3b30c25078e87985cb0885077e0ef8f2108f2408a0efc47708f63c2a080c069083501662b1857f1461008e02083e0801309cc13b8812800301640808009004600040018da11b9a179c0ef8de704064504480910d1e9235e48eb8e09242e00b40fe8d2880b304040048023000238446ed91090006368401d85e70f9e1f346f382031ee6450415280591202439488683cb07924c24274876b0bf638147a786810d0e078c6fa42038f9e15342a9879f126e21b20f1c70d19b1077e88480088203008c00491091bce18cc0fe92868013008c319800100060024109406ba18e490a02fc06b1b99015639394c88013008c0008e110006155c2a280090e061c34140828b0202017c0ef847100aa34f47cc8da508962d8a02ace1100120a04145805f0002008c080817303be36dc30786dd0bce25a4480910d0a8a155c386870308e2023c2a2855300060d3c1a082c706921f34223816d1d2e0bb45a081c91b060154032915c83bf00f489c405f9c220004011800902021bdc38687030dba36dc001805f1b4e36946aa85e10c7d017e3078969120223fc88686d900be356c7a491831aa205ac6a9405f8c1e25a447f88b50db2179c02e863f231e373c6fd82db05b2017c70f8d8f233637b2080c70d1d42010414582810e06155c2a2810102e6111c89c847082030d242a6870d02da0a2c14482770336040440381ac820336dc319854d06920d3c2a982ed006621b42958e0d23aa360c2248aab1856033c65440338a9a154c10188348013)) (q (ReplayFast.packedGroup 6 0xfbe00983ee91a3004c46843cb80260f2a40dc01310350eae00983aa8753004c1d4437d80260df2477c01325c50d56009835485df004c17742e180260b82148c0130521095600982548de3004c47742458026091210bc013042d009600980248be34c7c2f886f080c301848b3495192d21544a1049258aea516248cc03713151a462b085e386b653b22edc58f21f5175e2b1857d092a28da143c3790c2501561b687688027004c14380548a1b1a4477043a38cfe0e8a02ac05513210e9624d86c301aa121ca4f40558026067413f82750a1a260402a839d1142420c4d38ee312e90e8e24d8563123101561bb837913a9006e2b486128027004c02a801a8373163c457401b803606e413c89908377114c0cc41b992f60e9400d81b9037626ac2ed89c30bae258c4ab83a304de51444ad89331261175e1d289ab0bae270a2edc19f136d175e00d826d04e627ac2e8c57f00411726066858b10d90e961d285e28037004c02a899104fa006a1d2c01300aa24920c8c56b098616c200dc9510036176c2e485d70ba24c344db83ad07460e940c88d6d1ade42f24dbc01300aa264200dc9ab003626440d289bc8037006c4bdc013139d006e4d589b7003625ec2bf80210512270a00dc9c91356006a4e4c9ab075a26424dbc19f12c526be1188f989357004c02a49a38ac60662010c4b30b65006e50985d70ba2006c01089f10db60384067927e87db158c87c8f748027004c4a843698ffe0da41f6499f8aea1fb24cdc7fd23cd10a60ea8428932f0a7494e498b822a04aa4c2c787053e0bc24bcc5b102ea41ba432c5730ea61feca90869b0d1e1fa43e0833b0c82444c10b401f8f8a007c3e546898bea17cc3f2402b805e00aa225c44b0bd6071c432868892db2bd47ba8aea82e314b40b8842e8a170c8428542b586b60ad24b4c571135511de3e7847692572004495496186fe274a3f8c57f0fe1255601c8c26822315ac08848f98ae623e20aec59302b924e62b59246926b0db449a48938bea224a0f3c34503cd0c160dc830491e31a649ac481b8f9a206a12cc8a904b12346316936e856b0dd415a434d869a4f12445c2ff286521ee1c290928fdf0c84a4147bb8632519a3b2c31d278d079e1a981e68bcf0a7c39241978b3e065ca8c448786ee14cc29b84871116233c195935287370e6c2cd45e58bce239a2e3c7cd28dd161e2b4947a8a1b0d744bd41b78afa212a0c8c191019e03344ea419193ea032c4ee40138a1a039c3e6801306de064485e827d25d906461d1837300260dbc0dd81b710f60e441c785c70bca161c0c8824f0cea270c4c083a78afe495a0c8c87b07220dcc1c785e50b8e161c009836f0a1a039c057876503223a8c2ba86ad21720e9c3dd91a700ee03dc42188ed0b3d064607381908ecb143407388150321179614080128b8f1434506868b140628541ad82fb072e228483e85c6837b0d6c07f401381ce004c01080bb0379171e51a84e513f10e9e3f587ed0f7220520dec50d037a26f21c5c1750a0906f60de849d134d06f64bd8765074e039c286838b25da06f43e6835d0b8e0e4485e89a706da15f41bd907b29da0e744e1855f114226bc83e9529250250ec2f24765871626422e3c97b134e425c4c043a790f60e2e13983a3075a1f341b490bd074e0e2c0b9816d0eca171c4c58dcb11a226121c5c0e7071651ac9eb41bd81ce1f342eb85c9037a1fbc1d6836907160e8c85e854725361acc382827928d6343a43dc50d221d1fbe3f7899f12f621ec1ae899090f712a44c8856129d91fbe28689bc837b05cc0bb80770a1a1d9449c81bd01ee1fbc51684af012e28623f7c4a9094a025c51041bd933e261442188a70a1a25ec0de87ef137906f607381b9037a06b44c89323287e262a3f7c38b04e625d44c085811c8d1d960de81b723191436286876501ce064413b81a128d625544b6898101963a523b2c8010a1b068428645e5932227244c2951d136d14364ba89c3134e21ec840438b83021f341c543998ac6184a17ec3190a190bde94c85b0859f1c1412740df86161fba02ac055059e0bdc4c589cf01be254417e801f0cba265a17ec2fd0126469a17ec399135e0c8417e898481bf1d944de82cf01be0c844e782f7131601541cc89af0ace0dd41af81bd036e528c309839d0e4e228c164908b06d625ec4b085e51da6270c2c7899f115f201c99b4765939e0bdc4c582cf00aa0e644d7856706ea0d7c1ce88a9118a1d921ccc76f06ea0d7c0db93dd01be26144de82fb073222843ccd07d29e1161e25989c280ab0b3c17b898b139e0e540db805527ba037c2c38727064e1f143e3870910251d960cc89a68d27243c366458781be26f42b1898505cb0bec1af93570fad015617289cf135e159c02a42e5939e26bc16782f713160b9417e898506421f1217ec37505f61d0a172c9cf135e0b3c17b898b06ea0b9417c83210e862612172c9af05ee262c4e782e5130a0bec39c8fe085cb273c4d78567059e0bdc4c58375037a06dc164836b12f60bf44de880705c90bf655b89ce85cb49bc4e142cf85ee262c4e482e50eee0b3a172c2f70ba2176c3ca42cf859e0bdc4c589c905fe3f8a167c9cf13920bdc4c5835f059e0b5c451908b063a26144bc89d705c90b3e0b789cf05ee0bf44de85630f32158c4e4898b037a06dc2c387270e5e26bc09b82cf06d6) (ReplayFast.packedGroup 6 0x2e644e08b0692cf259c0cc4cfd8ac616748708ed28c772d640cf8b9714b62c7c2b18b830c762bb2674c0710f9118ee31d861a9897312c9744243847a090c1ab4cd996ee02d45834c818b02425430d4911896633a2341c493019a320233bc58d06f2006c2b4835f0c26528c1ce86830cee2284841907d19624a0494a86110e26244264dc6590f85325e25b937492231b3448888bc91eb322c83f88f5170516262c48bc299172bb49af8b82921b243445e400b8016218251dc4e517051ca651d83e481bf037c394400b81be002a45ec0df117922fe06f88be9907037c8b845bf81be16fa40cc0df1031208606f882087ff037c1ff4c4b819603346254c81a16e290a62dc42b0c564d8a613c5af2019121e361848684b70ddc10a825b26692fee2b0898a919b51dc46684e487470d941d14ac7896612a46754a7786c634ca4fcc49d13c123de4fc87d68cf3037c1b283870ac6167413288e711d2420c83e908b1962490ca8587d90e2618442f4867911ed29162bf848f086e3b8c06a86cb24a128ee00884e6940f0dec83c927694071e6c8e590b89403114c0a349f186f60d7483c84e49373158c4dc49d1a48a438423c49cf891e1b2ca0a49cb8936271635f94149383126c2d945218706126c06a8520937f239c4e049b99da643844b542df870e05ec841907d05be22624d8c29706164f0a16bd24120ee0b5a4bac97529a926a609d83089343031406149998c020f7a4c9c64105dd261e39391cc8b9f1d6c2e7497d853e4b824bbd3e704961d5419082ef0f121f124a9c8650d361a3c475c7890f0a085a464c66b21cd0efe35487ec876f0224012421f843e087491c43b58eb64d1a1d9c3cf139d0cce2b0894b118a25aa196c4a905d5068e3e684db0ea6515c40e40df9352068c06f89bf065a158c4e885611342127419989932a4e271446489f08667068c06f89bf093a0cb42b189d10abe26c42b089a11406167c4e288f30d4254a44168ac68347037c4df832d0ac627442af89b10ac2268419989b9076625dc1da81a28767037c4df832d0ac627442af89b10ac2268419989b9070e0ecc4c983b592fa26a450189c50d420b84a948d371332272c1df89868767037c4df832d0ac627442b089a12a4e271406f89bf0afe0ecc1da8a010fee252441589a90936120a0d1c9530346264a196c32d11d6264a196c0df137e15fc1db83b506f647dc1968ef291d7281c0bd88ea940f037c4df857f14892326464859e913715f424243338666264c44d88eb833e25da44dc8eb01be26fc2bd817b147647e2199c0df137e15ec19988eb11350cce47580df137e0ccc4c6c8a9118a4cba199c97711d6037c4df850f140e0dec19989cb14ee1dbc4c6815106320e3c77d947d130d23ae475899301be26fc5fd89c5140626a2475c8eb034e254a475c0df137e158c4e88c27132615844d09527138a12cc1db83b318b6524446c88eb0b3d316e06f89bf0abe26c42b189d128fe1dd44e54c2781be26fc5fd89c5148223cc416855f136215844d0856313a225f4a004bfb81be26fc2b189d10abe26c42b089a10a1e54a450389ca958f34dc4e58147130d29de2c283b707661e04a08923291370edc1da817b23ed0cce2bd83b70766524444d88d906664a924bec35b06ba261c513897c9407126c5014a45876e0ed48fb4a3b876e0ed42c288ba91370edc1d9889a946f4a5423d8a42940f281c4dc4a359002237a519d4fd222d28c62c79154945b0d5401283dd0a09289e3b090b89443011c8504a1d8002156a501c58907660ed45014a1987ee445c2e0800d07c5285e1f18938942b20b40a34a138c560b4246bc3e107be0034902489b9136235a508c5c30885283e1eb92c8940f0dec1db83b30b0a1dd4a08925e940b0a5c91d40df8342037c4bb49fb85fe52824fcc7270fb219d49ba49f18b120ecc1da86bf28a5037e50389f913e220043fe8805070e0ed44d480cd13fe285c522851126be493c4fd90830ede1ddc4508a0f028e0e3406f8a0493ff1afc24f924893e327fc4d089a913f2281c3cd838726be420c45089f1281625f2506d4cd26bd27fe4ff8a078352254a501d4350d7e49324ffc9ff0b1a290c42d882b13520ecc1da84930909280635f89a893f327444f8835f035227e44a9908713ff03344d449f98b1626a249bc56d126d12d641684b493eb10fc1aa45198ef20dfc0a0851893e306ac4c949ef8b2649624f6c3671ee127ae4f580cf01962ff24f5cc4f019a2f12080c62b0201121e0678377093a15f4243884b03320cac94588e693d30f2c0cd49e5958e123c56640fd86f608541ae80fc92db25b456f49e1934e14dc51949dd8ad227b244dc3b5076e226a4ebc5710ea654cc28193f513ab13744e9c695042d273e32b84b9086525063758941252927360378ed8939315bc3f649c3a9de4f924decc81190633f439c8d06936f33dc0668ad693571bf486845f1807617c24d3c385093a1b2c132499586ee212a4c8c56113d9262e1ae94ec930342e4409497b868642fa4bac8a9118a228483e837b0afe158c4ca83988dcf1244a1a86bf0dcd006e33e801a92c7498424f90c892b7187c3d9865e86d317ec33582168027004c1b44865802621922eec0130bb9242600989088107004c04144478026111a4abc01326c9106e009841a80c7004c031415b8026056a0a7c013029d))) (q (q (ReplayFast.packedGroup 6 0x2e1c5b9835b1ad62e2c2b184b511ee3dd45c04baf895212cc24e848b16622e1c5b98bed170235aca5b8baf17152fb635285930302136c9ba83cf0ae232dc95b841a8347165c0d181ac89130dbc0a98bec8347164c0c08d7706b605746bc84890aba15842af887106de278483d8d7d1ac2068c5bd4d7d963a09c45c848718aba164c0c094b72976136c0b08cb7184a21c420d44898bc635da1dfc78d071e470c0b192d12312031495a8d2309c20fa41f892e7077e1224688821706961aec3394d798b2606042f1855d0ac615842af8b8b16e635e45c04d778b2e06b42c981811aee15742b185610abe2cf45978b331af30dbc0d14d77966234960cc88e720fa0dec4f09261162209c459c415d82ba29440ae8d251acb294c24a8a569a4b165c8d4815d1a4a29346078a609a4b05740218a4d148e295c2be859d11e620b44b98a4f0f1a470c6928d649aeb2cac5b08b5f16aa4a7c87089a29ae7158c5b04d718abe2d5a0aec59702ba06b26b7c0cb186135b605c8c1c99175204612c789191524fe49f89e1184935ae3fd879a82bb0a040ae4d51a1e652340bc415d8b2e335c0ae84d3102a40ea509c1530b26304c509852890a30f942d0415d8b2e134c66b88511aa2057436b9035162a1b2c5aa4d67995a27846164d518b2e204c81d485199ae165c26981870b3e239c0a9907d021a0a8e7bb850f207214b46a89109000a3ed4428887500c105760a985930302086c1c880c30b8e05746b2950727a614a20aed10905fa0b442e6878902ba0a8a66bc49d0fea12cc66b4d65832614b26b1c57f07812b4e5ca90d317252b3e5698ace9ac31a8ca904d5f895232026aec1531826348c3e384e1291611aa56cc3d7085d2b460209142959f2b645684abd8b2e350a546cacf0b7a2a32543ca870b7a2af26adc183281d26063d68980877f0dbc3a883be9ab30dbc32387b91aab34443f64c1d983a02dc0124ac99592126c2478ac295932b242538abe9aa73ed416c8fd09aa33ddc296903905c644247da4d4b86f2516a6a4ca6f294229c26a3c5c107cd35162538aac9a8713544ec903a9a7f1604a4e4d3d819603346244cd1a1ea084a666ce671cd61b7c7344c03a25e27ac78945bf8b7e300a665c213244a10ba0b2c16502be0092633cc53019a2f22632cc6518ce334439c8cca98cb3334634872f18c932e625984a9197134be6978d3195921b045454d2f9396273c5474d2b957e272c5614d29aa0e349688482fc940b0c3c5024d238a82481a56ccad90e722a7a690c673042d220e5368a6914de37f453846ab8696220a34cc6ab0d32085a60ecc1d0049347e3aa90b8802b0a5c3c8801489eb1cbc27a4cdf896612742548cde9a3b0f9c91285f70bfa34fa68dc3f10c9610aa3dac7ad0f6a0b2a68cc0032121345605692b5088223aa612cc3b247e3092682c81327320d2ca60808499d3191c328821693d30e444f44cdd89c214aa3a5c3f308561ecc29640078f9a164c26d948113de1d2c2ad862b0f2a09148e18441000d2fb6a408bed103933660f1855a85ab3aa416a84af198339bc78d80e91d7132de96788f09917136c20d88eb18970f6ca8b4c1d84a6465260dc6c119bd2fbe9cc881297db1aa434b88ea8e4b1384392493f998e48fc647448182b2120225ac4b5127d0a0e0ab8282975f1ce4a644b9b902a276a5cbc29d0b8d2b1e1f4852c941b110c2e985cb0f2927d61af94ec92d312742548cb292a3157c2b08bec918712742548ce09123136c2b888908b7f1ce43978bd085070534012426f80de00920c4c1890b7d08de11b8283008908de022826f1222165c47a8a5b0c761e6c11b84d1118524460cf804491eb18ec0228a5b10062e640cf8aed213a2e0a461ca5b1896038c78d423792222b1c6824045846e18ec47a8951118601149318801277e0db452d8b5906f62c1c5cd93b31915011640093bf06da15bc35087e5097a498c8fd95290e8a24ac8ad8045230a011c1f286570e1e0ea41938097042633a40bc49519186296c31d823711ea498c66c896906f625444fa8bef141a33724fad26319b22bb43418b8292d332dc5f186831981254660d8baf0d06307247acb9916b2296c461837b17061afc47a48c7819a162c65886bf21c5230e0d08237846e2e5a0bec17d052603f2440c8c3089d08de11b8b5906f6296c583940b115223142288b828a734e3c4b4895129fa27d2228c49d0b3d08de11b8a5b04e22c7c4fc8b82846f2e5c5cc863b14b62d6411b8b0706ba41ec5c1423789660dbc11b85750f361ab440a881d21861144a76855f171911461ad8b34846f34544e58b82838719ec0e18236838307040e188be86630d74854423986ba12cc2b080b50d020cc419a853908a2231c416888104710cc61ae88e911e621f4416823984720cc4a054239816a1a0411c4d178d8644fa38fc71f023e139a68ac56116ed34463548697042d34361ad8a0699ff18b43ce463b8c762e72087c61b2106239c2c08561021d18ee31d81ab19fd342e05e90f09a0f0f742844233815e08ca67fc63b14b606845ac835f170642a4576463b99fe0e5431d4cff972e2d6452d835f0ac62e0c24e94ec97372cd41808b9a936b01b49b4463b8c762d645cb8cff14b609bc6838a5b0dba09440cf857f15da2c1c4da86789a0f12745c14cff972e09bc67f48bf904222fa67fcb830afa) (ReplayFast.packedGroup 6 0x209ca9b4489982613840a9852d0642347c40987c50f921d6431082170dae23c2196c0b701c1068e0d185970659068e14081a2888f18ac30f84308347165c26881a30b2e005440a8ac9207510d69f9836b29e6150429483f32246094c68c8c4c84d31eb4190834329de1ed4912943c83470a042cb8007064206b40a988b30b26005428781a3072227a406184d1159204cc9ad8755102609a41308fdb1ef63cec82194991f71068e2cb84d1000e0c8400a804315921b5c6958447034634bc82141a38b2e001c19081ad27ce054c45992ed06d6204c3e6875526b610d406191191a3a1d2c1298357090a1e2468881a2890b348c1df4447951a53449f18a86886b165c409875506420d0c92e43a789b6149c0399154866f15c426d81ad0302164c65b84db026e054c60990ff233224244f7432d865a06b2178c4db05e100562cb81ad002a0cb626d800705e3054c60989ef05cb4b4c04b923c838b136c09b89270642054c60989ef020205e20d1c6ab1899058e5fb8c011bfa2ffa094c6210a59013e25983a6802b165c0d6804f002a001c0b18271034607143e682e50abe066447388f320fa20b409442e593f22c720e2d4b70332239c47488f320fa422c4168484834709c468f94b705e1058e02780150b2e058c40a879b296e068c39f89cb174d068e4e58ba482c7001c0b1804f002a127468f94b7033223b442181a282c7013c00a857d02c6071423c88e711e641f441682e4838b2e442438b1c82c7013c00a80071a3e52dc0cc88f3105a272c223404f8b2e06b40b18015298e06640278271002a531c0cc816311e620b4474908b11ce41f400384850f9a04a61cf836b05f210d44fc94f1164a1ddc589404f8b2623cc416849d000e0a94114859709a20cdc1968391214e20540a989e91ef6009c0ea81331f323cec08a8129009e21a40e2432d8b2e12742688337000e0dac1cf82f9065a10d69a8838f136a470a196c32d090e1222196cba505fe2d2a0b1c597035a001c00a94c7033223b4421849d02c63d740d194c705e30664479882d13f210d20b1c19911da210c24e800702c6068e1c888b30642054c06183cb018a04cca03817882c7269c4e58b22802b165c0d68163065a068c479882d11d2422c003818117022e246fe8b8b073e1f3485c875f0e9a0be417f8b4502a60a5c1c7801505e10b962cb88150f360b9422341638b2e06b4a63832d0346239c83e8007171253c495f876f02c62d12244cb2505fe2c4a0b1c297071e058c9154485a9e21dbc2428b25163a37f459344859dc20e7c5d482f9257e428c5a7432d83460cb40038d1f11e620b45c58ee104da2c6a172c97505c9111e5d38ee116450cb62cb832d03590efe6ac87c6865b0efc00384470cae3d745b9832d1715111e00381a3140a0efc479882d11ce41f45b98b87168a0dd41cf801b05f22e2c32e8755021b04343e343bf834623cc416800717020a041df4435a9aa2c9a1dfc59713b213541cf82f929a22d949f18b7285cb28f459342b78aea111a0d1c7151701057639794a2800f001c5288597035a068c21a815d077e001c1728a61056e298c500857d008641cc4b58a5f05c2295215bc57d0086434c15b893d02462314a11848485cb068c21a857d02ba0efc26d8007008612249688a63149e0b944b9872711520584462848592d6295221ac00714ad0efe0038a570afa068c1df8a6114b20c04a748478877f165c0d6815d0346001c52b80431396297c32b83bf04e235ac52589cf14a90efe0218a591396297c531873905d60b94245848f149e054c52a878d06324ad43528d5c83472934003c15d000e0efc0d18b5515c610d46ba863f0b2e15843cc8b52886b10d44739083196110d60cc89a30ac22d84a348b52834712142be849d0b2606040ae83bf09b612d400385970d462d7c6ba87cd0ae6156c21a879916a615844b588e720fa43bc91f81a3167d1e660b082e123961e6a351c57d093a12245b0887113460d8c474908b0fae1c9c0b08b531a661a8a242c00716a90efe00383bf16aa2d5c571855f0c7d0efe1df800716aa15f424e818102ba165c5ab8b5f1aea207c473907d13c248fc58a8b3f04360e448e181630b8e0a7413883cb173602e424243bf800e12d45aa857d093a05745ab855f0332239c474907d21de422c7ba8b61077e2cfc85986a393c22d741388b14896b001c59541a3a386058c0628bed13dd001e0ae81a3000e127425984a917122cc45c38b73028e228c25a908b17024a7c1708b8a896b157c4c640078b2e001c0d644858d5a15d43cd90b9102a4af491084b908e211bc37892b4800f164c0c081a302ba165c25a89a113fe136c24287cd06de15cc2ad81531852304c3158799102a1a8c13880070fd91e66464881a890b136c2be8c2918260fa4315876f175e470c06287990a6e158c2428ba9142a233a5d7c76f289e0584a5d879983321e644734ad38ac22d0a4ffc9a1096a068c4ff8ad30abe0664479882d13c2051c1388b2495a727841388b1c93ff068c25a89a113fe165c40a879b173527fea5b819911d223cc845882d15a63dd40a38ba8934312d42c9818103462cec39f8b3d0f9a2ebc59984db0ae6156c21a837b13c22c441c88271167226844ff4bed87d2226a5d7c4b50abe349225ac1a31712303c59841a382ba068c245849d096612a45d78b3115d2)) (q (ReplayFast.packedGroup 6 0x171c10e836b275e056a6bac7fb11bd35be512910a9adb1dd4311415b861e1d549d6942f06fa056c77d4bd9a4662ee49d48bd89acf54844328d5d8d361a3c1be4d598cb21f226abd3a916292ffe5e386cb17fd351635f93c097ab0dd41bc8bd49a67126c5b94d2f86ba2c02695c7ff141534962fe860129cd33f62548cfc97632ec43438c0a83cb07941094d1d871a3dc268ccd57149d341e2be8c009a0b0d7c57a4cd794462be2660c35d15b532e69a08b029113231444443a38d860e8a65bc4a709522a3a656c4a7170d2ae6250848f09522ae2647c57d18e30d944e84c1b8d96306a629c0b515b519c63388442976b19f43408bb480e301c42934c4d95ba49ec58d4c29949602d457b4c1389ca2e1a338c67106ad283e2b98a0e977f4d046284a058d7e2efa4b4c9691409273e2b089ce92d715844b547b18b1e1ec2413ccd7104d2b2666f8ac8857f0afc68c4bef826a341a4bbc7fb12ed27062be89c093db201c9fe49ab871227b24bec5f3135508de00282368f0f1e1c4be46678f5e199a4aac5ed12a914be300852e84b30d7412c4bed86f24e92095c03702552ebe056802497370d7c5bf4acb96ba126c5aa48bf8ac22c621e3d34118610f161e383c5117d12261c1848895830ddca054aa3a86a2c8a548c0b527d92a36a828b6092a7254ca904a87a4a613924e3c57f138d27d62b189f494531b046624a15957e1a1c53c4a05955a123c5574a01888253da003d4b1000e1db2082c413020927fe52b89e1891e29524ecc28300de14a24dac1f702f1269e4c08a4a934318842934997857a41324c6ca9101aa2b2a4c0c51114ad24fe2b083f492171b042d448cf958251fca5c427da6822a2a002c27d00091ed63da852c802b005462880cd178d23263278216904303240638820885302b4214824e90e30ab479747e18fc21a5c91c48518e6a30122eac4db0ba920ce1f8861f0a59209627084649037171486747ed8ac62c9a3e0c79105e51ed627087948f3327e4598475f8c56513a3a5c78f042d179e27085e680e301c42944723893a12a46384721a21248f417947158a8214fc691923d0a51057e0af89968bcf1e3c2f3406580ca141a2dec0cb0b791bce37987ca84a70d5c12987210a551bd624e84b3170d1bce21586f3086112d63e484b50f951bce02095008d57486429341c5838a2f12352c53f0a9611ca351c5c123d116f60668c528b6b060c41245a19fa2212481b44d5a1ea4494296417187e205c43e44323864651d225fd147097d12d630188ea877323ac3e442a389a6335c66042538aa61c8c1ab41c593f22ff2036c4b30952311200ac0cf01962ffa003c36316c100162cb81ad000e0bc40028a510b2e06b40e282a30f3652dc12986a5002a0014003827100da0ee424e8cc7257e323a1dcd4b70afe494c49f406d86d60e3c8e1830d00da073489142a38b2e06b41298271000a531c12981c5096a0ee42a08b1528824f2a129c26d000a294400282a3000e22cc0e28597000a06b400a836b0b3e3844473907d127e0c349a8838f238601b49f98252802b00541388005000e13540218ab3155e126c35f9341145229a45028aa289ab00540e28005000e165c0d6839111660c842f280c3026652b404881030b4240ea00ac2810029122606a8d3e802b165c00380150dae23c40d686a30911005600294c7002a2a145598aad07eb129c2de4015800e4f9c0e284d50eaa282c00a85410a7e1e2445b87c107e20fd443541c5838a09c42da45e58b26054c4f445b58b2e205400388130eaa1f340e28ef70b260e44853832102a64d6c4f445a1893a12bc65641c58502071226ac005096b52dc58a89a716a912162f29072886b15cc41942a3893a12cc662426984d235bc5ef4269819a033c5dd41c58b2e205400281c515662a1402180070b2e204c2de8d1f1a8907162cb8815000e165c45981ad02a6164c976836b27ce071419088131a3e1d54151848509a21e243d98d1104d2030c88c84348547001400385971026347c65c8755035a28140a9818709aa359c19081cd05460b343d9817319a252d219bc54126910cb652a83c314a5075e09b942283470dd41bb8a82817311048bb40159a22092a002c597035a00141c8800704360dac0a988b30b2627a40ea81a301724bb49b6824f0d321ab413880150e2a086c003836b02a622cc2c989e903aa165c2968bef07e212d2002c0050ede005435540058346075c35286dd0b2e001c19b8445035a054c0c382290a1e304c69192b50a5a13842d0832d22121bcc82a8fc320be3e141718005109a242c55b85b48de71bd4408432d82a6348c95a86a509724eac238832d0de51bd685c875f0d4a1bd41fa86f327e603841f280b721b91bce459836b018630741a290ac8b43304c27081530a5a348c35283210e961f143e487590cae19044358217001a23c41f286f30b411d2e0a9852d256a348c60986a511661d2c3cc84b9275611c41968c1c8f33138435288b30f3217041fa83e5183a038405b93ba8f330c8416886f501860d0c9d6474b9a3e0dac0ea80b90266341237ac6a5042e43cc478800d0dea21420ebc0150346075c38ac76f0d57010c26246a38642260447587590ca61f2a0ebc597035a054c00388b306d6165c609852d09c2122440a86d711e212d41f893ab0d32085c0eb83d1224635b49dd44b58b2e) (q (ReplayFast.packedGroup 6 0x2d643ba863716c1092e53a8a50809f29441da804f049636a45ae424b96a61d541b68a5106421fec7ae897710b2092c50593fd15fa03045ab912116a202d46c1404f8eaa0db46d1899f009e2d721daca5116c229d4002894f16b22cfc919894b118a0ed44ee8b52876b253c59f9233129220ac3c08b550d96127406786230b062d5c1da8b5094eb2bf484b8b5494131dd45a64131832604c2027c675009d27ce5c492411689268e51e8b869263297c53189311491155e1c28a3d24be2e92113c557044d261e84588f680db0674036497585fe3172374c57f0d821a0437444878f3e0e542cb848708f22c741fac36d07e923b64e58b1a91b732b469948c396e64cf458141b7891e06da425cb8b13e22c3a3ccd05f1fca1e94828473f8aea1ab443f46438c8622a20adc57f06ee056c503926d1095056e58589f1170d01b60ad806d16210fd63b088df280a2052036c06d02b6292a036c15b00da1cfc4618237164a236c3cc83f50b3d236ea6f8b1b163a12746b648c391862c923ccc4b30f31230e57b8b1b093a222c4c58b130abe24d458e4799893a313a39fc15b00da2c94243c73f164d056e0ad8a4d0f32056e0ad806d090e1db61bb857f0731121e5308395000a01142bd80430b360fd6473907d0fe10e660218ef306ba29220d1c7752655056e0ad823706ee01b414083990dea068a1cccb89090e2e920d1c59f11ce41f492f415b82b601b41cc81a30eda0fd2425c35d16051db649a877d29d6167c17f88ed168a2d0c57d88431521068e1bb83952996230c3b681a3109610d46d2476d8ac22df21ccc15b07320fd61fa855f13f22e021fac3770afe3bcc1ae89f916050e661b683950ec2501414641a3a996068c4c788a9118a06645c441a38abe2e4a0adc06d02b6298c1af8043072a0ddc1ce88a9118a29840ae9515008a0bc452c415b86ee056c11b857b130d056e1bb806d29620e7445488c502b6158c4d18b8902ba2e041ca837729620e7445488c502b6158ca8a82f10089056e2288b8a81ff1e0491988db215d01b607f8399046e01b41fa8a811eba347c0ad80431512068c5418cb712e90fd6036839901fe29347ae8d1f0086297c1fa8a5480db0e6411b80ff0eda2c447ae8d1f02b601b445f837b12ea2c4a3b6c9f30f320ddc11b8f5d1a3e056c5bd8cdf169615844ba4399873228245258a490eda2b02504c39901fe27cc57b835d20f62c6a4f9c48716620e546d4439981fe0e541cc89f3151e2a046c389770086068c54180450f024caa4f9c39901fe29341ca804314be29244bb835d008a0ddc53f49758f024ca21ccc0ff07322c44190875516462bdc6d187fb27fa22fc61e898a873303fc1cc87988c8723143184399872a190c02289750aba282c3fd839892eb15ec1bb897516160d7477949758af61d5419083771b0e368c3fd93fd29ca167442588e706ba41f444bd23315f5190e4bb839993f22e1a07fc39901fe190c11b8a4d162212cc1bb88971679190e1cc80ff0c8629d45508a81126242945604643873203fc5888377090e2cf42b1926f182103fe4ba894f141203fc525835f046e15ec2b18643132903fe1af8563046e15ec25980ff132a27ca504ca63164e121c5c54975941225d45934a09a9620ddc1ce876d914241f451e43998eda0e64588494f86d60c840c0838f052e253c9d693af06f90e665918399149527ce1ba8b1287332c9c190837b0afe158ca51839929aa27d439385e9114212bc24e907d0fee53c4331876f0c221c4c36691cd121e27cc641485986421d6c3f792150f961f1414d88588edb28243b68a6300860ddc1af8a7f046d28263b682370af60ddc4c3ca0913f22e2a3b6c76d130d29fe2bd8ef2930f0ddc53f839d114241f42728a568edb261c59c83950eda263c450907d06ee2cf42b194a313ea53c439384af0ede2cb46d9c327239936c6a5894b71de5261e1ca828d1b6218ec4fc857f2962263c450907d246653c43b78321129e261c2b18b4e930f0c841bb884b095e261a6d8c3210b26054ca58898f114241f4a78876f22aa36aea58857f06ee52dc42584af131e228483e94f10ede27e44c3cb8b16ca261ca514da98dba165c51c804f0aba19d443f4da786ba281a6d2c57b0089368e3fd8da18aea282a6cfd3a323a128b62b88a2c9a2f035468b4d9d863205e26cdc011001a059a442c88506e20d5a6ccd5111cc9365e02583e29b274dc4a804d91a20e3e621c5c17527620e2a6c7c34506960c541764d8d8f2e513c31589ee971f09fc5c74d8b82821e049f4451789ae145a5c7c28b171d215619d8854853b0a740979264971f069c5c78b5a9b1312ec9ba4c4b8c92085a45acd79048921fe1b690c3116911be237847107ba10fc012475d8eba312a15bc6a7056d08d610a8ac110fe08d2507c02506aa283a6c3c7fb061d357618c95211aba51526c2c12d026600920dac32721b106ce0d981b5113113d626b84f483ab07540124a2b9456497a6c1c3c31d59132e1bd84cb24bd22762b2889c9b0315ac2834d7f85de439a44ec4d7113a497a6bec35d2665096677180d510ba09625cbc3e3001e00340f1421b84360e345cb4d79886618842164c9b80da2a22187c75504960c3c34d868f06fa326a6bbc30b27c925ae2be845312d532b62478cac9a3b08f40424489891e122210ec2211a39056e14b838f0302) (ReplayFast.packedGroup 6 0x2dda12cc5610912357c52b41b78a222dca0adc1b704b2035c0ad82850c86158448a4285836e035c0b18309050901c687a8070850b52ec1424309886a531c142c38325ae03545b9425982c6096421a8cbd036e2d4c06b848916a909660b180d7036e32d444141b7809e035c0ad816306120a1412c94a7074a0d7c1bb81b715d10e960b1804f15cd0a1657a8259886a09644a8887e84b3254443c416382b6058c12c828516b2368c1d2428584b2058c0ad80d70b520e942cb804507ea0a144b089148edb12bc64042598b5209640ad8da302c6035c321828b0b0252c4368876d0a1a295a3b6c511159916a606b85e902c509662d4816302b6035c02785970eda190c12c8159061a25dc09b8179012606b24cac0d501962b3212cc99502f6158c5c58b4f04b22c3a4cad4b10ecd25de1c185811b611db62cb83f50eda25862af851117011db6a4d876d050a24562c0859b11e620b456092b3121f0354581476d800a1db22d4c16301ae23b41c1859707ea243c2af85a8921f144465f48ed9ae6220e1c185a9a5ae03545aa445181aa2aba0b1c15b01ae013c0b1845117c6368c6038ee1114241f42728bf888a3013c06b815b02c622440ad804f01ae058c02780d715c6368c2288883050a16a2441c8a120fa139457445a995822b6a228c005292e228483e84e5064236ac535416395da058c26d8ae30b5204dc8cc872708a2190e142823688a311442bec56315e911461bb89bb1a0e20f20b1c5a915c6058c14283771b62190c1bb857d17ee30040ae907482c70014a4b88a31152422c462888308a2058a2d4c5a90d4234dc417887910ff15fc1428377107921e61bb80050afe20f66608ef2905f157c57545a98d4234dc5f0855f0b521b2c5ef4823995a2dea332c6651141190e2b1855f180917a62888b548a4312cc640415b8a42056c5cc43a580da2e720adc0d702b614845ac83a51705148606b815b0bd214843218581174e26fc332d0831dc62e1a321c3a500da2e2a290cb5d01ae2d842908b548bd3056c06b85e90c861992366c55f172119965c3866501aa2dec2b092b28ccb2e1c77180d521064acc450855f15822e445138b0a8c87035c1d28643086a2e02321c55f121517a65ae815b01ae10d46b8848516a913d6771849b105d056e0278aed009e035c0ad8ae315e22ba457a857d0936158c1af899482b7013c06b8c4f061209fc578843502b62544485415b8aea165c43f867502b50c260278ae281af2c44059c0b3009e0c2406b44f1852e1fba1e3c1a7046d0c261848add034e158c52583298c7e2c6a187ccb719350c2656e8309164e20244bb830f02462c7c58983871b150c2656e8b230246157c9a08b1a82472c9ca3f8b1c81af0c2406b81228613013c56e41238166013c0918309164d0c6e1bc88228613347c45f8add0612347c45f8f5d06350c267ae83c71871048e627804f06522c9c04992d3027610d449a8123061253fa091cbbb02462eaa194c04f01662b74593832912ee361c58f844fa77a2c4a194cb15191e0c6e4768b22861341c484188a11511048e1bd8bc11772503491940b3964a0c240d3804f01660c2456e84f102460d9c11b85632a2a239c841934d11d2422c5258b13242a1c9c3eb8329089d048e11b80050636158ca8a88e911a616041b387d3163a2a044b084f506520a5c091823b292a26a2278c04f01660c2457b8add09e22b742c085631496166c1b3856311ce23a4841908b2a161c9c90a8b13282e2c6a278caf70b020d9451444878ac61d9a184c04f01662b7406bc56313c62c52059c04f01662b7459383091246035c5924309834e2c941848b1f1646292c2598196889f4ae458d4309886a323c1848bbf18b10c2621a80d7991e16042cd88e721060e1c95f932b27361dbc09d8309162502ce243804f0c862b745938597185e30cc62b80b30ac2157c62383f518a902ce4fe83790b0205ec36e859b256608ec474805b027a050446088d3185624d462a932b04be135c3bf877b23ee027c332847f0d9a243c48a887907fe320c41e83c501ae13c425480b30bd2113a619c597186622fc1fa8c8e986730bc1bc81a3163d25864b08b1e985f165c61d8c351922239ca8a86310ac230cc1fa8c2e992341f4a8c4643890e013c56e8b27086a2c54321828506f210d464785810b3623cc416940b15ed190e64780050c85323e2af8b1c8c871604647859a890f013c2438add164e313c58a827f163e324458f89351512190c58e4c9195122284841934d1625313e0278ef692c32c744b08b1288a7114c5114487809e2b742438b2698870c340ac879105e618bc29644879646121c21a8c43009e16042cd88e70e7f41f462644878b2e10d439f8b23189e2c942c08487191f23cc4168a88989f35c41e34c3da4a65462608c35d0abe1d9a544ca2315ed01b62b189e2809f013c036819f16292a0e2ba8d2a95032c94514c9d1163927762e69438809f013c036819f1655268e59e8af900422ce24a7d00d20a23e947b990288b672c0c2d98b8a919b2d845aa8afd16be323c5ab43a394c6292452b83a314bd013e0ce804e90b31b2c5144637947a48cc648404f80da013a1dacd531eed013e0cf804e849713944d1404f94a2013c5a988cd16a9013e027857f16be29442cb824b000a2d649d4894b118a0ed41fa8b5716aa127440f43b596be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2618e80bb0b2e0024083810d0f964e0c0ca410d807e04c2004c31d017600fc2cb8107025a1d243ad8009021a07c432e81958cb2350a086c31d0219041e01f80bb033e165c408827703d102ee083803f017606520e8c20505990656190859702624e0c3e58659110504c62cb80088243075c3e3410d83a2065205dc19f054a041c09680450eb60c843cf803f0b2e04c40b68089012e05cc04791170002428405d80091f0a40a44a78515021902ee3ad87590f3e0e440c08251054a0b04882880d03ee0d5c8b48607044202ec01281210a8215449dd846d0bfe1c047f28f851e223f0a098c19f020e04b43ad8749064200fc2cb8131032a07c432c87b90cba220a0f8c213001224520cac3910302000c1609105058a115a098c12d008a1d6c39383210b2e04cc0e894ad04ee204c2db8fe51cf63e947a28f2700a64524806843b07a6011c1518aba825b0c8423f410d95aa417a083c31d007e067c2cb8811020e223c0ca80450f2e15fc086813726764f6c1038a1f026204b413b88270b390436a5b857f0f2e011418e85971022166c473907d021a417482f87a31fc9065645985e48263158c5d4412d91ce41f40864107825a00fc083857f0f2e067c02287270b2e204482f81f1026206540b6809723aa22420cac03f033e165c4088f271cf606542cf859b01da010a0f8c4e9054a07441ee8fa5201a17c413b85b6832b1214473907d0ac635cc3f88ba8825b00fc2bf8727296e12142cd4107863a0e442c98153018622cc17885e528265294099808f03a2036c16885310a82154427087630bf61804a148473020e084a086d233169902461e794211dca1524a7e92bb02da02444f440db812205e201fc7cd06da00fc14b8151061a05549a89133044207c46c28254807f067c06d81950eaa00fc022857b0a76294206dc10d032a1d5406d8ac929ca1fec9c140db821a03040ca8755007e0c842cb827709a204b406d8732825b167c479882d11ce41f408680c1032a1d54447803f0642067c2cb84d101b653441508a2522160a640968173079650c214cc755111e142c781834b05321acc9c283cb0cd62eba150c0c10eaa00fc022801d054234bca0042a1a466323206dc0970cba10c4a1887c70c56036c87d410d832a1d54447819f007e0114190836d280a267c150810d0e76209c021857b056e166a39dc19f032a1d5401f80450af60434021859d111e0db44cf82a1280a0c842cb82b709a61cec29dc37b07310ade47388d5012e19743e393870ede0fa4a4884d714b104361b681950eaa501437a810c85434e9c9928927026227a42348259029d04361b681950eaa267c447810d274e4c949ee8927279204c44f48469260605b4a18410d8b3e239c46a90ef20fa0db40ca8755133e1a5415b94051b42223c0cf803f008a0c842cb853b09a61cec0868391040e0a8432481ff27160f2c4b0473b854a1d54447836d133e49cc34a82b7088a0c843cf87d3206e3f447fd83070bda2254872892112aa1cec79b8b3f0e2205a44bb83b48a7715ec04b865d0f8e4e1c3b783e9292214ec26b8b81090653c443f8cc88e9b133481d403f8642164c0a988b313d204cc01f82cc832b09dc0ca447f8722164c0a980c3116627a4099808f295910ee2af863109ae46ba15dcab929ca295212fc70d0e0a1f9a0cac19f0b2e205412f8045032a07a62cb8ac913b506561b685750fd21d3415b87eb0d2a085c0f4831d11be1f341c881810b2e065421d8827012e0b2c8468213058a0aec22bc3570442053c0bc443b8f2e411c7dc8fdb05b628220cac74d056e1a5410b81e90aea0c743e684d308ae025c165819504260b140bc425f8b26054c45989e902660c740478178813f05ec2cd88e7210623a41c3825f2656290c9cd8d350cc618443bd8513117a47dc23f809f08750fd6a9383f493134ef45a3497783d2085a15bc5c10b860ada098c13107952586885826a92a3102c80f480d8e920b04406491d8a8249aa48accff0f9122464c48f8485431ecc32482a1042d21fe35f8cbe901b44141e44485890a23a23facf770a2a40623daca63093a2e2a374c0bb08e5192e413903a8b6f165c20087f52a6d0b2e3258655042d06560c0819484ab0e440c0916904aa0b2a242d08b090a542c4064485aa1a2ea21e3c7b50a510966110919483af17142e0879c82b712140ad83c7009e035c0eb8aed17322c1c2db8b8283af056c0eb86e9034e0962406cafb257e2c3212cc04f01ae096440648798cb610c2406c1a7000a20340d38803000a11140608a4718a63b02374c0d703ae15843748d5f0912056c0d38a568dd3056c0eb80d7009e069c00286e8901b291c56d891d15e91ba656d8af1070a1ba20ebc1d7090b0a240ad43a394c621e452c41d782b6069c0eb42858a222e1a0ebc28501ae075c1d194bb086a531a1d1c3a31586121455f43a399be32020ebc0d7050a165c43f83a31122075c4068883904e54da1d1c005074521fe14280d7086a25842e84879949231c453043a3a96e0e8c37a8c808c870e0c2c0818f25ae21742af894b252e2e422e8c38329364b5c06a8d3114350a160ad80d7009e0a122d4d213042d0a160d38285148d058e3658162874b2bc42e88a4686ef15fc24a8a868613242c578428593f22ba20b1c6c117f9056e0ad80d7009e058c576856109122e0a0b1c15b02c6) (ReplayFast.packedGroup 6 0x209c8224509837606742be80090ea62fbc0a785090a33152426f89e88a1306ec3a98bef033a15f42b880090b2e1d748cc850303b205d41e784d3104e3e640c9c5b31fa1053e5f7819302de05a40a782590a12146489e84611f3216de43885b31fb113162628a508b670ab481b457d8012293457c8b3116720e0434f86750cfe2cf4a3f881d16560d6483d45599aae2d7a2a3c095076512ee3a980951b120f3c25d8d790d4e275a29acd310d961afc547450b9516126c5474457833e2bf2125c31502f106ee0dd819d160a2964125819f16ae0deca0588a1115241f487788c529e21dbc22b815314b20e440618b81018a12740cc853708f32b1c44d424b8376092c0cf8b56849706ec5c6819d14b22c140048b3306f60ccca058b47114241f4a78824b08af2c7484b8b80849705443b784788377092c0dd819d08ae067c262ca751629115e0cf8a508783292452b89f1149506ee2af819d033e0f0402281530376092c5288b550332239c83e84790ede431422b4479862a3262125c009033a157c0cf824b06b6358a0ddc0090abe067c12581bb167e29445aa8381093a099435f845784ee2d720ddc55f08ae292457d8b03037625ca22bc57f065e22a446284788783067c0ce863111ce23cc83e882d07ea05441e08a5116aa1274311876f0eea279c5af43c1801206742af819f04960d6c2bd83c08497092c59543f5912e0cbc1fa424b84962be21fad233167d0e669198b288497092c4c54333a46641dc4b943098afe2c7c5c18b77066628ea147cb59163e2c1c4f88b8284eb298c59390971715092e526849d166108ee1258aa3163508d646d882283af4984574412d944a453207fc1e70ce501b602393b680b309d440f401f828203fa004c01f0aba016403682a50012056c2bd804f016615f46958a0b0ff62b6c5718da715e1007e152801f03ae0164004815b0af6013c303401f854a00240ad857b0b3623a4845812d03ae01640368321009e02cc18493cb10121dbc4af8af513062b94393801e83af0164152823480b3075c152800901660e0c036815b0af601642b194b7043a04dc11d8d7329622b0436883991142462c29a423b8b9e142a02cc5f103ae0a9400480b302b608ec2bd859b11d223cc845882d15822d84546836500b21a1404f423b80da002411d8389052e0a94190815b0af6166c8e888e684770a9400480b30706056ca4d823b0282069c52741d780da0a94004815b0af602cc09681d7051e15742af8a0b0ff6115c1fa89351ae2369c3664457960a24d49de8afa851f04b403682a5001202cc1c1832102b60a3c6ba84571b0e1dbc4c493e9098a050459f428f8be204b4152800902b60a3c05943f5854a0024059838302b615ec4c4853502760634841885d1142252c560863686cf49dc672428f8af6166c479882d1582242c5ae41d7854a0024627812d854a01b4190800902b6143c695854715061ffc4b887550f9a1f143e586530cb2289435985d30cda26ac3ce406d825a0a94004804f15e60a94004815b0166013c036812d0afa17fca8a406d83ae15840368d370cea04b41528009009e165c5798ae727920fd45728af1095a18d42cf82758d1a1bb211ac009009e2b6a0ebc2a50012013c096806d126a056c2bd859b11ce41f45ec412d846a158c0eb812d054a00240598d73043a2b0445090831dc62e2a11ac2a50012056c2bd859b11e620b4059838325ae03540eb812d16062b0447641d7854a04b400480b3046a069c2b1838303ae010a11ac1a7054a00240ad857b0b3623a484580b307064b5c06a949b06ce01b40968559242a1c9c524950b159904b6152806d0b6634dc33a89350ec20db400480b3070605ec09b815b0a1e09d4096821515820d7411a88a1113206fc147412d95f604b458645b3834e0a940368923126a0024059815b0b66010c9cf885d1296155a2d9c3830a1e526c11d890b155101b61528009009e056c2bd85b700da2bac5798adb18e22bd2036c5b7296e16cc1528009016616dc0ad857b0b3623a4479908b105a190c5d4806d16bd190e3218ac11199190e5878b051bfa2bf22d9c1a7054a16dca5b85b28c0f02cc2cd88f3105a2b0457145b7854a00240ad804f0b6e02cc5758af30c6217fe473907d275116de1528009016616dc2ff855f1ae22c1456088a121063b8c5c045ff854a00240ad85b701660e0c2bd92d70b360354479882d0be22b045aa45f1854a00240598383121e4b5a2dbc1a7054a002405985b7298e010ca9380cb0c8516de15285b3801202cc1c192d72936035452b4559870608eca4d87a8844f1564113453b95ea2bc40108a468a6b024c9694531895a126c5b2427596be2cfc0968b58801309d4004451995924cec413450ba77a2d3a242cbdb2466301a23fc297267111b65828b0b0abe32e222bc36d0ff61d543f485410fce1f0c9c0899287972e4476d8b80874742745c042f1a6822d52160d34114ad0aee2bf837b10790ade52f89c114ad0a8e37a85b3170d0026004859704e606b2150c63f16050a665c880211729095631f8b8680cf019c07d421d8ac62c3a0f4c5810745075e95c8b8a832b208410c413198a652bc5d6412d86fe050428c85350475043624e80cd1a7d041e14b81551b0a02ee0c2821c801306749c88008807f0b0c8e44009807e02ec00480970b2e133415d81312075)) (q (ReplayFast.packedGroup 6 0x34435084db05261b243638295267e214c06f81c104664eda11ac0d7163608d4592431baa520024003831b090e212a18dcab7164d0bc611d807115b60b5656e89f115d108ee13d814e846b1254607414f846a2b2c11a8071029d02460c28090846b08ec00482b305aa1584597831b046a167a16ac2d5056701c4159856115cd08ee11d833306f20bc45918b0b0cca502a178c37900e20bc41ad839d114241f494b8c4c87032c7ca8e8b2485e3002406b84f5166108ee0dd800906660de416a856304762c2c59c8ba708a6167c24582f116da02541e784bb1af210cc5d286330602516c45288290f561c9c6c495170d4e2752178c495170d08ee178823b0636167c24d8b0286370d6c18d423b85aa158c00484530b3e0de4a0588a120fa4a5435d849b091614c45c58095079e12ec3678d79047609140b08b8285e3002466b88a9118a0e042cf42d58b02166c479882d04720b5215dc07115b506ee0dd82f1072216046b8859b11ce420c13d82ba872301c457142f1837601c46b88ae305e22d7216fc38320e6222468b41bb851606ea149c17b05be22641498144837706ec23683cb182206ea1c0c49b16610cce0388adb15e23b6c57442d586f20024a058af885772c547718b54856701c415d423986b61d9a0ddc071105e0aea0a7c59f11ce41f40a7419d9662498459c41538272060c89d414f96aa2d7493d8ae282073a641598eb681c33cdc159903681b33bc453040918ae2156c21f8a2c80e3067c0dd8091033a01142c9815322aa036403880e10efa52ec3b7857f00121674a9d814f11d21e348458b5f15fa040c94f83c8829f54ec9948381167d038606c81bb01220674022807129760024003859302a645543b780e113ca25a4a78894521161f644f08a1481c303640dd8091033a0114038859302a645543b794bb2a762942038c1bb0122067402280d9001201c44a988f9026a04bc2f2828c81b3067c0dd819d012208e42b881810012165c022859302a6136c2949155066620441c880d927fe470c1c583491b1a3bac0b09517247a119c22a82d481b3036419984db0b26054c2948a1300de03840a78161087e0284880941a872306ec0ce8091008a03642c9815322aa1dbc021828d029e4ffc1b9932a829f036426d859302a614a42b88a1300de03841e784b926e5036626d859302a614a41c880c3142601bc06c814e8667136c2c981530a52455431581810f9a3bac21e824502c2545c509846527fe0ce44cf40718b26054c8aa84db0a5206043e6857322ee01c48e1829d142601bc0548a0e80e3164c0a9915509b614a42b98d8d0a0e140c09a812f227a04044f491b100e205d41094239922215c40c0859302a6136c294915519161f4421e917682071c8c0818c6118c6227c6344103931627d42b08c7881230244081877d033a02444ff8103820602445808561033e002457c85e315f9040e0cf83c1033e0244081857b037600241d98239066652ec1e48cfd13162d4a1e4c98b16c10cce43287fb0ede35741998b53167e1584a95433386662b4c4c543b3965e2fec59540918766024408183c9093a2c0a1e4c00915f206ec22b951d161a54a44fa8b0e8767067c048810300120ecc24e8b31093a2d54a8e8b89037654a41b0849d095e122c0ce837b2816228c84587b50ac623dc5b243b387660f0608183c90b3e239c83e82770ab10ece0ce81030766158c4c5827709890ece0dd952907922d82048c19d1492040c1fa841b033e067428781bb001229440c98333149e054414e83c1091635941d981730121106e0ce800914990fd60cf8239801206742bd80430b3a23cc41688e720fa29440c983f52a762b0418c81510ede3264525410382060674564859709a203040cf846b083608e45bd8bfb161508e6004823915f21a4458042399db608e45b9446b833e06741cc441b96a62bf45ae8b550d0202d435f8eb31ade3ad20c9d51f1499040e0cf819d00120e6437a81930206106c59c8ba52a3a2d7220dc009083608ec57c951d1619106e5aa8b5f0d7e23742cf423b9db62cc40f8d51d1711064e02784c506b60dec1ce88a120fa08ea081c1bb033a040c0cf81f102a20a7418c83990dea064c58583c916b9064e2bd81930836087457e89cb1605106e0108b8b1db62d820c9c1bb0dea067400485970ea62fbc4f485490eba545c0ec83cf09a63e640c983c915f2518c58143c986f626ca0c9c19316550e6652f8a4914ae3b6c52842218c5644b20f8cafb16962cfc76d8b448293025c32e821321ea10ba081c10305a6143c3cb80090b2e067c0a4881503e21de482f41f186662d7a0a7c355284105261698af907322cac1c0940c8207067c0ce81bb0afa040c19984c4820706ec0ce857d033e0b4c28780090b2e14244098371029e1d1c3ab83c902920c9c0cf859710260e440ce81bb03e227a40cd812f09be040ca5641f1833e165c409839105a606740dd8181001215240f8817902075084081864a83e315342a583710ae20464280888522d2088435886e882934aac3a38391030205240b7816d245e45a420d864903e10f260dd87570e8e0e442b8819d030200242cb800f0022003409a83dd245e28b49f791690aa20f2435893bb08d600f42698ce915b218ac577414f837606740048bef029e14640dd8571033a00242cb91990a0605d489e83cf09a6) (ReplayFast.packedGroup 6 0x120c37583e908f90496031807115ca2bc4256859f11ce41f4091c57f24ee0a4a058d08302f60e1c52181951131004e0588013160902c600980b1046a157c1508a4881ab035453d40b180260aea02cc5811879004e091801300c601c40048aeb00b202c409294b717262ccc5ca896717010496a9394c716ea357c13c8b1c8247004c11a806300e2048c52c8aeb028a52dc5ca8365135a202419281c1095e2d9c09293fc828b160414c412592be1c9c3b782328247004c03180710fa60164058952704f22baca638b751abe048a058c01300b201c457583a317210166009823514b1004e00980590162183409240b180e20024058836515be16044e88b3a8163002459e401f87f614b2009c013003e018ca368059101200241928657097e17ec2e185c10e4e257c3b7855f046a01c409283650fae24cc83e80b10182051492194af1ea22b9a0a2c55f06ca51b439387d7126641f4192895f0ede490c523412580b2157c11a807114c6049457a40b18cae202425c870f04f21b6a02dc1631409007e058855f00b601642c0801e824b18fc5c540b1846a016c2af82c114bd016e11a805900e207a202cc059046a016c05880632a4e0304401855f293609e47608c29163102c602d823500b2018ca93855f14aa295c244827a80b708d402c819d00e2018ca9380c1100652bc7604059851e157c038805904aa2bc202cc00900e2018c14782950abe12cc11d85810b3a239c474887d11a60164092907d210605ec2598361070e54d450d89c72736290ca8c81b30ee21dcc35e805b018e051442683ff190602c40e14059851e157c11d80590c7e2e2211dc23b051d0a5659c855f15be09cc29080d6833b08d40388a4680b3004c11a8059052a0a740ce855f29362c8a14ec0630966157c3ff90db0ede54d214ac23500b201c4578823b80c6157c038827314722b7202cc06300e20164523419d84e6018a02cc55f14be09cc52582df14ad004e009807100b206745b7929315ca16044e88b70833b067400980590abe018c257823b052a16043b6829d07da09e4593429d80122cf46388b3a852b01c40048af515e62b7c2eb8ae88477157c257823500c601c400481e90b021db44d183ed04e62c9a0f4c3a515e9067602c8013046a01c40f48a4680b308d4031805914a60674a9380c12a4e200c5b180b51d8106760388a5300c6157c5728b6d04e608ea02cc063046a165c02c88032a4e067414a84af0e990a5603195271006165c1968a5509421334800419daa4e200c69283de80b30a3c2af801300c601c400482950eda067414e8059054709cc5914059895e157c2c0859911ce41f494a92430c22420c52180c906c223a40bd83871a6a4e6c31f850f0d7a2e242af859911d2234c09289c70ee218d40a28059109a19ec641429d895e157c2c0859911ce41f43b6829d04e62c7a14ed51904e62c920cec4af0b021664473907d070e067214ac55f15e2242c149c27315b90a3e03182350abe297c485827b84e6292a11dc521162d004e00981058512018a016cd191685004e2af823500e2004c2bf859b0a7623a48458931003f18fc1514013803e08d403187ff157a004c1928fe50f3e002408283230c923e9431682ab042605cc7a2401f80c6002400f802c829f3f247f084ef1e6100b6192879f072a0eb47f28307112a44340828fa5029e00dc0168f4502e639ea0a7c1c9242e17ac82e92ad20a9041689e81f5040a081c8068fc31cf60414828401f8abe018c11a87ff157a004c2e68071001209cc19186490f121e2c9ec9051029e007c82c86e318d9053e19186490f1218ac828801f081240a200fc57f0b32239c83e801f029d08d60d38062846701ac3eb40f3966601ac922401f96662cd400f8b28805712a405a8681046603dc07981c300a600aa092c73509b2049498c41718f1205c2119c4a711020cd20e0c5810042320433c41bb8c62336a0ccc387019a12749af8199249e216c29b876f105611e201ccc7d1eea33ca005c039035e002c90640d1877a18c2031c06300e23bda031c07100c603420c7c14b0539053e5e78a3d01ad018e0388ef700c6053a0bec5111605018e2c08063018a0de40c7908311420024a3e8cd6829f0ccc0388adb04f60b52031c0710b2e018c0d640fda13a2d5206ad34114f1018e038806301a308ec57185e916290256841907d146d018e11d807101a2053c0dd859701aa025426380fd0cae018c0be81b72976070458d88c317150706244848f05d62c9a0bec071046903f6038817c80c715cc43287fb2a42254c9ea8447261e1a6c347859521f60cfc6ca806281ab08ec06880710012035400394bb0afe08cc0db80fd094216e206ac23b00e203440a781bb01aa05f600481c1051e0d6c0db856102f906de0db8b18851f035c2888b3081ab21943fd89530ede35740048309056603542278835036e29145a242358afe08ce56d8ae715d226e457a41c195be2b9c5748af312d6051a0bec3790b02166c1cd88e70602420c5c48ee3164903f658b8b650a1a2dc206ac0d71662035479340d185e208ec0a780d10375034e1c080d681a31304069854701a2035c59288b92a3a2c9c170828e81a70c6c0688235162d0346004858102f60dec2888b0317122cc44d2835d042a2b0445c951d06022284451886d17160a3c5f6817d178603f443e888d01a6))) (q (q (ReplayFast.packedGroup 6 0x166009805901a5027e0098a4a808700140ae809f01a2004c0278021019202cc05880130a162a3c02180d6813f004c45f8ac9013e2a1454780d7938a2a2a068c013191e2c541bd8005009e0d6c53f40c798721afc61840b1964e2c8c2b180b08167004c58a409f802622fc04f40b18afe0dec0de409f8afe004c002804f162a0dec0de8b22802702c404f89f901ce00140278021046e031c1ad8013114622a484588c513221b1431880b30ac627d45c08b7302e22d92059c0e7004208dc002804f002622a446289910afe0e14450907d0fee54741ad8a0713f202cc068857f06b6281c0108237020e07c4a948b8a81a3338c60d8d6119c102ce07382370c6233c467980b31ad633d2063c9f916a9027e0638005009e0d6c010815d046e035c08780d114b2010c1c28a570d9613941bb8265128a027c529410f800a013c06b815d004208dca8e857f06b6281c52f8a611ad6298a06bc15d14ae273c52a40d582a24762064c5971405031e0ae8a50816726440dd40b1833e00160ae8004813f122c4c340599ac20082004d527035900160028281004100160028009038a00240028add09664be451e401386b6263a004ca47000b1604002800906d602cc06a83830026016430d810f21062174473894b0c621b149de925f013e02c45d287ef124e0a5c30540b18c36420c47386311721027e004836b193e0d9c2788cec80b3297c009c005016602c4059838301aa00241b58013277a010c0d18a4f09e22982009c0d50166160493b894b118a18c452c400581922c8c119809f0192001402c84450fda004c2598197277a42741c380d70b0205ec2ce93291a7e06f413288e7018e1af4841939b0a2622ec4228219164e2c945898b1506c60c941c48d9e80b3016404f80c9000a12cc0cb909d004251a46284059813e0324002805901ae2c9c0688b1c80b3427402c855f1891016601084b3070e035c2c081bd0a1e2c5451f80588193001404f861b10ba252c4fc93b90ba203242b18107804208dc2ab9469174d03262af8cf08163186c84188e71481027e4c08a8f008609f2002c58102f60014083815501ae0c3c05887d30ac60d8c31d859d11d2422c3eb87d90e6e1cb41c3863f2652099469a86110cc6027c6418a770d2502c60588c45213a3102058c005163e2644473908327360c3c1c385611a7e099499486110ef6144c06380c901ae049c58a80b1164d049e2b08238816315841c381a3016251fc59240b1802605ec2b085811322239c8fb843921064e6c09e88e911a6035c58e897f078a13cc21d812705520ac40584155800a186c08780cb10ae2174845894b02aa1f4c2b185bb0c76320463a8a2f249e4a541b180130ef61dfc36387d70fb21cdc486883082ab186c42e894b2106239c065810f0b024ee49278cef19d61dbc3c087750c621b140108c9f19da0d9c669836f06324c3c3a9857323e20efa083ca4b02aa075411d8107119e242c11a423b8b0208ec54b8d0d158508ee2b0893f04722a720eacad7127e2b120aac00514b60554187819682ab010c1c180050346296a083cab3155a24fc54240bb86d60c3405d8107052e47cc0aa81d4843729c410d8bc8836716f40d9419984d20662002c005004108d65bd8a5f1646043c5784233846e008210ecc670437033c0658c0083d305049f48a5883874fcc89c9546838344c40bc41b786320df43e441b3932a2a4a0cec46923290666542845114d1058e0a093e88207040c7cc40d381a62c5202dc16300b62f120cac511198d05c624588f682bb09fc0104091812228b20adc64702e1041e1868106828b15c423741238ad625e2086c003048504160c1821a802708a400940d5854a056a059c2a5016502563e687e080e30d2c214406b81ca0b92031c56702b900ae35f8962804300ac0318013004208d404a806b14f2144413c8a7280d70e1c0358070812b0e1c03580d500e30434581406b8ac22c02015c07100262b6a010c0130042087411a8a491606004c038863f15b500860098b030026018c11a8a492a4e2c2c038909d15b5004e01582350246004c2b18581004233f44ce877d038100862c08a551372295a009c013020a01ac25c812306ca158c47b893d118a24cc11a80630a721a743e9802100561604004859d2a2a18ec0b0871d20fa160404a924313e605643b78311232d048e091806b00c608d4015814504f206dc2b08d5f0651051613c89a6824708d403580632a4e09e413a406b846a0084015806b14be2e945c386f5032e03346588b99249e420c3bb88e7169605640cc406b80c608d4015806b213a4ee41398b1a80d7010c1604059964a016458f402180c60c94009947f020a00ac0ca802128da257c393876f028a158c0354021805606542c081230ac6008412a4195846a018c192801328fe0414015804314c60654a36895f0e4e1dbc035c06b2a150656031801328fe08d415b8a62824b03345c44105820a04920a2d24f019a2e2a092c063046a00ac0928b6d14a64ee41398b16824b018c11a802b00e2049452f84af0b3e239c841861b05450496256859f11ce41f42c0927704e61cfa091c063002600ac11a947f14c62e9c84e8b8a805704140388af100e2018c0098235148e12cc0048adf024a1004274857f012e048c4a28949129621f4421882b12362314015859d15ce14dc1e78ae90d7e) (ReplayFast.packedGroup 6 0x10c2028c7d30dba076c004815d0df21fec31380511ad61a848fd89250aea1d1410b866f062e11c43e494fd0f1a4792028c6270fa61b740ed80091ace1be43fd821900a21e346c98c5a84331fec3e986dd03b6002418b87ca83b71bbc32c86f90ff615bc2d883631336439c3a2833b0672076c193809727aa1f2487b88e505da4f620edc7fb0ade439c19c833b13361d1432c86f906c6474c19387c927b2076c0b681c283b70bb40fe81c3866a0552067c3331ef23d842028f6a809f0994121823b019e013a0aac15503562d4412e8b6d03b62dc40e18b6f08ba2cb41ad8218838705540d48a5303562d4412e8b6d0386068457293b9162e09c44a6882d073e0bfc4d88b4084e309745b6815503422b940d48a5327722c5c2c681ab16a2070ca8c928116d21dbc3bb8481168109760aa81a115ca06ac5a881a914a6076c5b8926302fa0cc45b241c382aa06ac5a88b2d03422b940d481c31a95076e0ed8b510356055212ad21f2a1d076e0ed825515c9076e0ed81c329a909560d08154843341ec5b241db835205520e1c8a12106294c9da8b64837f0f8c6a783e0834f428430086f109fa10f41f140b38166069c14941a381660a4a0cdc1cd06a1065e40083ae818f00145c987391751001606381ab0009031e00281970342031a0cbcc8918ca0d7c00281a9020a2a7a061cb390782342439c8d00813f05643c7829f22aa0862004c2b3069609d404f80092a4e0a5407383270cb21fec13b81c30972249439395271ad6317c19c8da1032e023c9f980c3008a068c10981db0335068e00693f30186445c0df913d29ea09520cbc0e7064e19643fd8277038624943a28d6b18be0cf48fd8da10d424aac37c9213042e065c109862d0f91066e0d1827b04ba0a3a0cbcc5f067a1a843fd8da1064e19646b5827701ce065c0e186f9242647ec25c83e50916549c13c833900ee02240b687c90ede23ac0228271015e44e407b819b107e210c2bc907d114e09ec13982e104f909ce3fc86cb04fe25cc1394271a1ba1a9417241c38ff6317c19c91fb1ad61a842ba93f90f92455c06181c311d500261a580e704ea0acc004809f869609d404f80e7051206b20cfc2e31dad027e1a5809f04e9065e19386592895027e0cf829d0532027c147819712e6228445390ef108609c40be8a9104ee09ea138c27128ee09ea14ac09f053a039c16a8197052a0d6ca13828e8697057414940ab81560d5a19ad4b5066a0d2c72f43338666103c2048f5e87932ea439a8b9483f317140fc43c593ba46421e0c7310e6a340a0a1c56f02b9027e04f8142877f0a0489e43bd900e130c32b842b0f92451ca8143b3894a0eb605a8eb087570e2450b43a58c2a468a1d1c777167d0e6e05a8b528723528453143899272012ca7143859d0a1b7c74342b19e6a0ac479e438387be52cc22442b59d763aac2028eae8563101479942a98c8a232213cc37b070a09e212ac25505520ad415840b5816a05f217dcc7705f632821c0c6a713a50dde020916086d715dc1f0804102f10d9e7e48fd1081e3f721b1c58f038906565f3819518750d867e983611fda1b947f443619fa60d843718fe686c31b847e9435186d60a6c3a482c8869f5294879434b881239c219ac41512a10cb61968b7a83131c4c0c443339ef23dbc2018f64865b1b0435f8c4086530c3496f421f86a2087a192c39302190c8e93983e12142267a18dc1a914bd0c3e3fe930e8543147c506855a82fb05f456d81a1054105f618d8a49061e05f413b8af6861f0c3c585431b83520a82187d09d16050c2e185847e820f041c0634309976a2eb433f8bf4860f2ec45f842f18306153c2aa818513b20092175c34f00060b1a172c43f28c10b86877907d0b0a0e1436580cf0b061fe4154876f12b10b7e3e391f10ca6312a16ac29d0582050c18082948583027c14942bd87de33741d542bb864205644da82fc856f109c02083e4800b00144de42b3800a2e8a158c00519290aa60028cae8547001463942a1800a2c2214ec00516b50a660028b78852b00145d04293800a2972147c005170909fe0028ca484fb0014661427b800a2c8213cc005186d09d60028b9e84e7001463d4265800a335212ac00518d5090e0028c3e8477001460b4239800a2d244028b3f047600141bd8239149e2d245708b45196242748418b4b1142498ca058afa847700140d08b48847300140d48b48846f16bc21942358f8e203a10ac23514a6085452a423584662d8c24c8b72846712942498b6484331ae439240f9814203e4a2f4215894a123452b41f1a0b2446c82f41d58a52471c29541c58ade1ff42d841bd8f9e1f4410b41bb81ce00b206ac37d01a9068e3c08197800a2d220b8c06907f905760028b8e82ab00145b54143800a2cda09ec00503522e3a093c3cf27261f74281410f86f6006a083c107179a1cbc5e941078e622142082c379073a2284451908321164ed401cc03919f5035e4cb872711c20af482740d3a4c22534416933481a3118491440c99b32032481884112005032620a94e0818f16fc60640b3800a050a058c32727f5027e002868a80b31b043658cf8809f085443d404390b2031a010c7cd020a02ea002c00504da0082009cc87213a31f2002c0050042057411b4005800a067c02180d102ba143c059809f00b2004c002804f16362c9c24e85630bc5)) (q (ReplayFast.packedGroup 6 0x40ea215c42b0a8215ac1b581ac8857029c213d00d20760d5c73d436b9426470a0a1c54102b214fc20d852b0ada0c342b5836b0a52050c2d584270192199c0ac830d0853442410389c2884f106c0ac83c0883705740d14415836e16bc73d902906a24142209c4c3098e068a208c4fd2955103e3fa9038881b0aac79c440b9e263c2c19a8f1c88133aac18d8eae880f39841898e6c880b44ac75240a98ad6136c92c80a90ab5037e0d7861505ca198c437887701be480212bc47b0c2a0b9412b8f688807163c7754401819e062a1ffc06105c61e0a1fec00d07c90fd618080d287df3d6c7e685151fc50f2e1e5902487db130c0cb438d81d603bc717436594de08cc5f940bb871a02ea093c36502f9024612e83072061022e1e787cd024e0244281843d011622d20f8c58f03e2168c81a911b20710fae31286f08797185c82d43c3808206fa1e0c5411a4648f40c543bd96e62e1c00d8b8a87670de42e48b81171252845c543af8ad624a210dc58f043649621d2cfc71f120b8c836438f880218e20aac41302a901ee03d815486ff12640aa437d892e05521b3c48d02a90d8e258815486af10440aa4353881e05521a8c40d02a90d2e2058154866b10240aa4333880e055218dc40502a90c4e2018154861310540aa43078c6a0552144c289203d08ee1ae90988417082c11d42f785fe509a10fc353043d034e1bd80d285d70c9c47f42e580ba0e92128c51f0e3d070e0e1825085c328d412842db86820baa15bc5f7056d0b560a194f2858311741284149864e052215ac58511390256356809480e30cec0384113822619da159c1bd12ad0ac68ea952301910a8e2fb8d96843715ac2c78a3109b6538c315850521e600340d341b38366086a14fd15509b61aaa0cfc29f033e3b9c16c8f00833f0b6c0cf429f9daa3be214ec51d02f10a6690c817880ab439c02a87e4852b23d4022929b0c750a4e26d83a722aa0534048428f8f0a3372144cf7d0a2a413a142c6710ab509fe07281b6833b0c241834165925a43ec0b28217087a356c0128225033a28020b2c5e70f1e3d3495a843f02c909f6958855a84f70c6c13a4279835209d2139c91d276e11c4295843d0e9509c628e852308c901d631780750bb5076e72781db1c623a2a137c4db230e156a132c015131a29ba12fcb23050a2bc2064c0c90866055212ec4a302a909460ae82c08287050c2b782c08433000c458921f08aa3baa0f6c3eb02a907a6412829083b703b40758e2883870db440093be836f10c40e1416387860552054c0a904dd05062c784db02223d642ea41318b1e200499b4109a0ba41443d0905e8177429c05d406d87be0f940369336819f1504a9740518b1e0bda004c3270011013e52680b5165d002632c8008805b15bc4cd90e70e8a0cf469040098fa61b740288009036e1feca2587cb0f921d4406784bd07be00b48cd816d048500b63fd87d30dba014400487c90f961d440db944b019e12f41ef85a524c604243b781ab0352068422e804f008a232c3e986dd0012498c0aa8131056a050401681bb06fe058a016c38703d200b20a0c15116662a9c41a8ab08263035415a404f836e1f4c36e8051001215bc3fd845d009e23ac3c4868f21ce0cf433985510a5247146a840d58262291a067c7d30dba014400487fb0f961d443e49147289606ac0db81a90342498c22e836301aa33fc46583df03da076c12880e302aa033c0a0820529e905061b380c1008a084c0b98f8d05620aac594814114ca0ecc5e541ed9b3605b4955821283b71fec3e986dd00a200243e5926303b644c4a3241db8ff606dc3e986dd00a200243e58751289603541ef87c906c6232c8a38cff035206ac02281a108ba084c0b9827701c63e340ed8b41177a30b44fb8c2283b70ac41b380cf05562ca40a08bb6836f1f4c36e805100121fec02784c30cae0d8c06a870f0d1e0c9ca2587cb0f921bcc48483bc82a302d45ba40d5809e1fec35081db0e1d0146028868f0d361fec0db80d50ade01443fd86fd0c820bbca97878681ab035418980510d361a3c1be87fb0dfe1f2206ac15d035a014418c868f0d360e3c0a880d5130a07b417740518432013c3fd815d0992266c38787bd00a108663fd8219009e09748fd93bf06760ce419e921304ca085a12ec7fb04ba097c3a88659036d09961be83192519097e02787fb0cb21c3c4cd831927fa133212ec04f0ff61964387825d04be1f9419e854284bb013c12e856f0a8228042e587fb0cb21c3ca248d870512099212ec04f1402172c3fd86590e1e51246c390e725360cf4339855104ba09962668265035a05cc0a891db0bb90996266826504e206b40a88d9c84e352343dd90fa84cb10bca8081ad063205441bb425d809e1fec87385c30cb21c3ca2484c307be0c5c6ac878d2a7208ec121d4f502a908ee19c833b03fa05b417642198e8a1e1c2a087e483b71904326804f0ff624949df8745067a16a2027c659009d01463d78d58809f1f4c36e81db00121fec027869b0d1e06da027c0510fa61b740ed80091ace361c37c87fb009e1eec18c87cb0f921d44465837d02aa19bc19a815d05260a04102808f1b224284a61836701820aac1d982a2809f076c0ae82930ff61be402887d30dba00246b3827705020c5c3e587c90ede1e34465804f066a023c85081730561014637c8051012e) (q (ReplayFast.packedGroup 6 0x2ce059815d0359024602b90d080f3056416480010836163c2d780911462089492c878f0f2248f4879800d034e486c4008078834f03240d3824f8906349a048c159012214b48848237862a0bca048c2c905161f7c20d88010b5e1e4490d8091247a43cc064800d06450246164841b051620043c8921b0f1e1f7c3ee85af035604f40d08d2902b2062c0db855102e60bb411b94c324421da43698603049e0304685840b04da099404880871805024652f809114a9093e0db8329049e07f46c74329803a0ca452a817d16f60e6c76d846a85170b2420d8d290d720a2c0b9820b046d0ca62048eba851734a435c830d0592106c2d7815902f2475c064828b0cce14b2176c04106450b2620d8d2902b2163c16482ed0ad606a4088915524b21e3c3c8910921e600340a08179026e21541948c85286e084a194d0e706ea0e04267414189b6163c0ac91550ad60c341c5817502820eba176c315059234a40ac817923ae0bb4121910905e61e44879948d058a084a176c2ed051614b44be8400851717d4884886b0c420bcca46865f0f1e0a2c33342ed8b1e0bb4884886b05e65234874866685db17d429685290f1e199c2a0805485930b240ac81770e4214b43c8878f07820ca41c090e706760ce40fe82ec86530b240ac81770e4214b43c8878f0352163c1e085b1099e082c1ba42c982b205dc390852d0f1e54c40b98d290d720a5c1059396857729540be868714c50a2e1b6837484ab0c340b986d5059a0ce40fb8d38846f0c3414b82251886163c0ac83290daa47cca0485af057607dc9f282f322660d143c79495115a085c0cb86d70e424f3c33942258b1e0c340ac813724b21c8419440ab8f221e3c3c6830d052e05643b280ab1aee0d1c1a481eb044a04dc10d422586ea525412a81730e1212020f5c1591aee0d241a3858f03420c3420994430cb6025c1458137046e084c0db80e3244a18141f986f702c902ae3c7879106ea1e34186829702b202aca21865b012e04dc11b81f529560b22055c8b3052e1d940f58025030a0ba43c7879106ea163c3c6830d0002050c8ba80ab044a136c28d82a9292a09540b9824286eb20041df42f786ea27ea10ec43b05ee35f410e8a6288d702d45b9421da4c6002406c4015843a00521dfc56f1afd0ec60048a60866706ac20d428582c6405213cc3bf042509d62c2837b20f24a02101c3e701910786806849b1cf5077602b861c823713ec08d41b181560a1206fc56d2379021e1b1823316f5016679287a31e45015e0ff85f904ea015c7cc820d0bee17cc2fa864f0caa170402c8fd51ffa40fc7db803b242e218436c808705a23c5486580de810f09d402b85f300b217dc32a820f04f1016632790cb0bf209d402b8f99041a17dc2fa86550b82177c02c91c505a243cc90c844f027a021c7da80df1dfa3c5c2758edc81bf0b9481a408790de44347ab82290392071c7e882ad29fa3ada02cc2750bee1954107840680af083c32a813d115616bc32a813d115617dc24e85f5041a19542fb921900ae17e48068e7b1fca41747d28f85005e485c43192d880af17dc327865500ae125c02c80e709a63f0c884849c80b3125c0ee80578c9e195407384d30b5e170432a80df05a2194c3278f5501ce134c2f985f523ce06c42678445041a17e42fb85df00ae021c107846b1ca63a1c72e8e451cc6198c01d921710c221a436c82030c5201649134087841e3a2202bc07700f611ac02b9015066640ba02bc0570bbe07847e58f931ff2485c43086d9010e459480b82d31035078602b81b1066640b47e78f970c2a198c90b886110d21b6440c862903c201661d8872b00b1037e32986550c9e3d542f985f5041a17e42fb85df041e037c79385f90bee17d4250807b20ba01742fc8fe51f4a485c156884910c23c3c16986d910360b9483544a19ca63a1c7448e5d1c8a0b9401d8d3a81bf3c9c2508e871d123a1472e8e450076037a250c07b20ba3e9482c80df20a9087610e8269294234f4575449d9cf6309c24dc333205111ce878911108e5125e327865501ce47fa1ffc61907fd101e7fd8e650666406213cc2791ff909ee8bb88ca84f3406c1998e6884eb125c327865504ea2dec119827a84eb193c24b85f70caa170413c8a5f04ea101c8e28e5705a203b4783440784ea17dc32a849b041e395a13ac65506260d5c32985f30bee122c327849704f2297c1bf8cf7088a17e42fa85c10bbe09d4203820f1c8109d61ab837f04ea47141fb9109243224e4678820d093a2ce439a8e76893b0b54a778d7719f2329c3978e511c960b6471f4407807608341078e4d080e0ab490b8b3910d20b543148cf90e5e0ec224dc34b1fe909e6327849704f112661ab8e72892f106c0d4865500ff0d8c1be8a5680a7014c03f445788ae338c3408c20892b365c27f848f8b821236224801721e5122621d907a890f4cfc5f544839be60c246ff44818b5e032223fc47f1ce511c61bc847088ff0d2c810447d86fa4a0a23dc7fd289111e61c985b488e310ec4ef4407880e407473683331ffd11be0c2802488db3d8c03e43c987922cf2235ce8520560ccc809445da00a055482444578cfe19f460c445396f633e43438c1e815702ac2ad445186ae4012227cf992a2600ec72a4407880e3fdc1a58e5a880f0d5c20344498b860f6c221443b86ba05f221cd0510612) (ReplayFast.packedGroup 6 0x54406c8735009d0e0e7158e8d01da3ac2129ca5f02fa295c5308a5107ea2932124c833285904a60bb820d0191040e5bd8b39016a2e1c249810281df090c1c180c9002b05fc048812880230c7435a826d034205dc258813d019217f40ba9235071e0f9ca47801126ce1abc33691bf0d4606f435a816f05f20ccc33a80430492005452a8a5f159e295c52584910d86410200ac3491a1e094c1b9801501de319408384b30c260f22259c53310d903be7498f1901de38d2258c6a302de0ccc2f986af062a174c407879500a112be025911c895b0d2427e44a9a09640d419a9022894f18aca5280d6894b3f347e883131f91128e2518ffb1fea0cd480144a38946406418d903089470c4c1a9901e88373e641898f9481b7036c20d40ab8156106a035c06b0835050e0a1841a8943325c20d421d843a106a06fc0df08351276874841a8937127420d447b88f6106a0f8c1f108350f0e1e1841a8803100420d43ed87da106a0c5c18b08350ebe1d7841a892f478c20d44038806106a03ac0750835086e10d841a837306e420d41318262106a241d0eb083512068f0841a8893360420d443f926e106a067c0cf083501b6036841a87130e2420d41bf837e106a0cbc19708350eae1d5841a80a3014420d402d805a106a217c95d08350c3e187841a885749a420d41c5838a106a214cc27083510564f6841a8813272420d44059462106a0c8c1910835048e091841a87f322bc20d41118222106a1e6c7b108350f0638b841a849b093420d43bf9256106a1dcc93908350e3ea71841a871736bc20d4375a66e106a1b8d26308350db6496841a86d70f3420d43498b1e106a1a2c56b08350cee2c8841a8653202c20d41a5834a106a0d0c1a108350c4625e841a860712dc20d42e98ffa106a173c5b108350b262d7841a858716b420d42798b56106a12ac5a70835092e2d2841a848715bc20d42278ada106a05fc41b0b5e02fa0fac77504e907be20d858f02221ecc14f41eb89da106a095c41b1c1605cc7a1816d1f0605dc7f18e0d0082025c1f183e509d228c4095905b23aa409c19a90390b4a115427e412b822a04ac8af8fa303ee3f020d8c5c107c906be32c84ce80f3021c03c8a54835710bc12141a99af64e520d1c415083502a620d858f015106260d785ef0312485a0bfc0570cbd05968f683b882bb3b640a0c00d232501be037911081b715bc40085b08157138c0c5406b900206ac029c27700a5017e32d80048093012406d40538086016c40880050826056432d8097285a12041bb805303d609e2029c159000a010c02d88110cb6025c24083770b5a104c0db944303ea4bdc0a08053226a0b0c055405382b20014021805b1022104ca21865b012e12042d68377036e07d497b814105ce0ba43b787030dee0a040d4858f03420b4c0358341060a02ac2ef83d107aa030402980c700be0592035c65b0826025c0db851b050245dc0358371044e06c2035c65b0826025c0db876f05020ddc1f994430dba0a940358d85087e02941f385df00a605940bf860902ba0e3c48283f9080a038c13283031dfd05fe071817f01b20994748417f8f4e3f7a0b2c16502ba412a0b2c0e31d4e3a3c895826482bb036406a924f1fae03ac6894053882605740299063207a3e9c2258ec280a7104c36e8053071e182482b40539d7e241c41b8901221a036406a8faf038e493c8948e4301da014a0aed03f20d23e1c8308e8310723b1a0a0c58f256a28c4295855309c2138c0a9841129de3ba202dc8070835010e00281590086106c0d0858f00b606ac40795070f1a0fc41f986d712ca14aca21865d012e154c2aa848103520ddc8f5860101c6059202dc3110632203a021c13d034606ac00281a30b1e24dc0d086d701c63c9c82c853500b6010c0668387077901e612e808714bd004e0c281830049001620d80050b5e004a002c13d000a106c00980791a5205645189531071224e43c89109028243cc0bf8017028611540008402828724e4a7183890b1e00040f74005802601e42f38d2902b2106c0d0858f0356092c0bb825502e61c84296876f0f22057499b809120ba3d147f29051055e1e9c0a1800482bb133c0ae80f3a0ba031c0838c6507920d7c39880f28497004c0ac824b062a0b2420a849d05df0ddca6742c9a2121f04879424b802601e40ac800d049605d4a4682c9017e10546d7910913850b26a6784290939092e0ac824a82bb0bbc8f341438702479a05fce7b184e0554828401382b2004c199841b0b1e044402884010b621e4491e81a90ada050c879842b001a52340df80c8816754c44f780b2802734a40ac80bf0a5a004c0ae81b6835b200420d401382b202fc29680790bce34a40bb8093011e022420d81a12a62062c12a817309c600940d68091002601fe03f82a994be0dfc5c3428b9fba0cd47e64237953e0dfc63e40139fae40dc7e88f37055e2a7c0098bd0835b20040d682371fae031c81b4237844a0cd48268fdd1e7a2b3c157837f166108967e68f35204a407c15787a7000906b60ee86fb14020aa205fc159017e05dc39040bf82b2442411b91090f22146c87981ad017d07be2bb83e3089213fa05fcd2906d602cc2d681ab035203243c880790bce05640f78281062a084c0bc80bf227907be40781ef06de35520f7c28d062a084c0f7913c835b34a40aec7090121))))) (q (q (q (ReplayFast.packedGroup 6 0x2e22008c01104e2040c02783150d2a1ab41a4812706660b2c270933f114201645aa401184e2040c02783150d2a0d2409380cd00220b2c270852b0ede493a02cc43b28010046093858b019a09c4081804f062a1ab414880f1003600440d08333027a04ec0ab82ed050e0164238909d199d0a1e0b68271009e0c54353851f01ca0a1a176c6950f9a089c1a49111291e0bc42ad84e1059509c6081804f062a1ab41a4822705ce049c078801b0666001400a813b04e208e69cd885d1296490c3bb823884e32e242c5847116bd040e1a4804f044e0b9c18a87e3020609c417684a302060a441a4804f044e0b9c18a87e304e20bb40f4816d02e60014356812701e2006c00881a1066604f403491c5247a442417b80d7090603ec10282cd0642067c4db832314ae122455a432386c642747cc887118f90c865558cab213a32a2138c103062a1f340278011036e0324127927304e20dda081c3150f9a013c04b942d036e0324081838107e60f4c2ec8270862b013c1998349044e0b9c078801b101d0bde02783490aa211648c3930b0c42032202cc0591dfd0af61be837f14bd094e5308a5114c6094c52c42a9844e061485d42918692013c11382e701e2006c19987dd101d013e027833316a604f4199804f14a20ccc0278b55009e006c1998b5d118e049a077c0ef14aa2dec24f8cb281df03bc52f8491155d03be25584931989013e0938379003619d402780ef012a0ef49da88572116161c4638ba6812b0de45cd8095073903be0278127003603bc5bd909d16e503be027812701e2006c0778b89118e2e92077c34904860b9c3ee804f024e006c00881a10cea03bc1488b8704be0cc414dc26d02f90a4625591290dd903be027812706f2245c48f9083105a4d7c5118d4b02fa03bc598404f81e2006c008813d0cea0d2452f8a55009e090c17387dd14c2295c24891290dcd03be354843500220d2412182e70fba4d6c1f386970fc603c400d925d039a0a6c166821702e605a468d80ee809f006c09e8a5514be19d40274287844e0d24293842d088e116423483d3037a156c1788d0e84fb0d2491e930a8483062c0b681b6845b0d240bf80911341054617b8a66824f0dac0d0813d148e006c0d08af106f619d434f8ae881e3006c0d083330cea0d240e280f1024e05445f48c0b06f61a7c6004151870e049c0788349038a006c33a8ba70d3e2e2a093c0f100360ccc33a8151024e0e1c1a494d51142184c841933f0ace4ed426d8b8082a30dac0d080110cea0d7ca00837b1142228c309907d211614cc2b485670faa4a045758ae70e4e1dbc1dc83cf03de1f1a093c0fd16b903c61a481c500360ccc09e805194be298c528835f20f6295a00dc011066604f41a481970dfe1c0c173855d045a1f2c393801b14c65324528401b803605cc10280110e061bfc11687cb02a207ec0cb816d06920a3ca428085116617ec39382e706ea04f402884010c560af4060855d066619d40938b7f016a03c442088c125122e2a093c1270fb624ec42180f129922d4a078c077016a03dc0788233018a34542ee422d86921c0c173855d003605b40288375040a1bfc0b9815103f6065c00881a1066604f433a822d059a090413e8b3b1fae0a441438ade852331e42498c7e850f0a1c595427d953e2a6c5328aa1152a094e1bc80628483006c0b982050022065c0a881fb02da1c0c028822d059a04f41298acf0481094e0cb801b02e60814008815103f605b43818051045a0b341a483750dfe025c0f480c70e6a3f5c398823319cd09067f08f471f5108b62fd90ec83f7136c24b41e9a06e41341a9900882a3006c0b680410202025c939410181660404202401b80220d2400d81510dfe06dc12781fb068a136c000846503d2450a0fdd4b324e60ddc000827082a3196c381815083d30d2400783770a3a09f20a8c1b7003600441a4811105ce0dd4257922502f20564094c21304ee43d200dc0c90df6196c21340118022006c32d817702de006c1248011069203240db85fd07e606f409492cd052217640f4412982ee006c193816f0492004418a8281032e1adc3ca870300a1006e008816f02ea05dc1a480050036032409483f9079a52ca094c24f036e03240cb834902520d1420284db071e044401980650c561d3c1b484fc825303241a494b30e060dd200dc6ff00230ccc09e801b0022297c33a8a5108fa295a008c3490022089c173816f02ee0ccc10681030c79006e10681750692004411382e700361f741c787e302de05dc0d0813d019211a40818323291e50c41b182a8820706dc06487cd069209241e983f307021764412401b86660c9c1a48011044e203c173401182de05d417c81a1066604f41a48011038a0f34190801b02062ce45ae837b17221d0c5d34103820603f41b54103873e0dec451908b12da0e7c04ac8a1210632c41de401b94aa297c528837b0036298a027c37b00364a9c566401182de05d40bb81a1027a0d24008824305ce1f743f1838f01de04a423a85fd07ce003c124804f1a220904270852903f64c74a478095068e343c1358a5514be295c29a84911bf1013e09e8333034205dc0ba801102520d2412182e70fc61f741c785fd07ce489423a820d0d660c74334948f04a6040c0be804f02a208b47618eb70dc63b2a116c22d08d641ec1cd41519f320e3474e404f8706) (ReplayFast.packedGroup 6 0x740058279059205cc04b808f037e07ec002808902da05dc0d0813d003e1f34063809f01e6029487992bd01ad03ce29694470e0a1f92063c097027a133c005401f803a002c1648173012e023c0df81fb0d72007c07980c7050a2e4a079c173012e023c0df81fb003a1ae400582c902ee068419980d70ede03ca077c30720a1029613c80970112023c05280ef08de45da00fc17303f61ae4164817716fa035c91e86b9044a028c00f40ef8aa209f2052c4e304f90266271827d0155007e8018fc90f4e402200ec00b059205cc04b808f037e07ec044816d02ee068409e88b3004a007404c849d003e027c214818505b609e41649055089a3b0405280a3205245dc3cc40a38636414204fc4cf0502030406c827701c6099474640998016025c09e84cf0e0a002a043ca51043a295a00ec08f00160b240b98097000a05dc0d08333027a021c00e4093827a133a043c705099d00760df81fb003a2df200fc209059a199c00f401d96a612745ea801d1fca0bfc0318ca2803b327417f8fe4801705cc04b808f037e07ec002808902da05dc0d083330126007404f8087014622cc02f802501323fec7e88f371eee128c08a80ef17e632841da813f03ee002c7cc40ef9fae1d7c78640a39fa22d4c07782fa810f025c00e8087032e05cc04781bf03f6027c0498005011205b40bb83330146017c251834f03a1028e35c80a3018e3194077814f16e903be1808974814707a47f08f411f0208241008fa11f7e0aac16c8c5c803b00440b98097011e06fc09e8a55014601e400e80d385020302051c17303f6028c7fd4093827a024c07780d314bd03be0498173012e023c0df81fb013e034c5bd4093812e023c0b981bf03f6024c1a481c506662d4c5cd907b16e5024e077809281f30d241a284db02220ccc0b9930b00364cb403240ef812e0044222825d0cfa008c0518ffc81270d240e2809f0126298a069c0970692016c173816d0e29028e049809f012e058c52c409f841e025c044809f088a008c8e084a2813f025c22280230022027c07c801c813f025c11984450046024c1028f991ff6027c88484a2813f111481a801d1f6a3c4c06082e5045236b2038c071211a080a038c1d300ae084a02fc05f0c42006c0389315299d01c6038805f0c4205fc384842680e30fec02fc09f00be22cc00d8011069203bc038861f0742513c04883c705aa0c74051407181de068409e809f00be006c00883490a5a149c8c3813b02de05b40ab80cf09c2034c68e80cf101e0b542aa826d07261b5c07185c7269e01c41658a21066e01e420340d383fe203c16a87df051a081c04282c70686034c080810315d10406080812f024e1aec9e08be518122f5c21d82ff0b11049e339812705960af2097c633093e4d74093c67304d60b2ca4794cf080d040648b891f210620b4658805906d5034e52f817d14ae35145338a6f14d20bfc06940a3812e055c051842c81df065c04f805f00360d24077861f0cce0f1c0b78207059903be1a485270e12033a051c3490a3e199c166922505523c1204fc05f069205a4296861f078d017e00d8011069200140ac830d18860a5c0c5852d0a8215442aa809f02e604cc21685f705660f9c139805f2672028c36b9212813f0c340ac94428037027c00d8709022102a64d38a46813f027c0fd81730191027e04f84db0482006c0cb80ef015205b408040ef869205bc8aa862b289e0c3489a40a9813e180428084db0482006c1a2834902f2055c0a681590a4a02a40018f05009a0a4c0c283af0ab60fc422082170e9e013a05cd2cf140102d61a283af049e003c66c40a989b6027c280817902b2006c0948240813f136c120801b00220ee41c783c1071205d40b9809f09420f6c002804e813f0e3c0b984db0482027c1aa83f3049e050a04fc38f02d2136c120834922aa18ac0b9817507120f041dc801b032e0d1400b818521e60f540de91770882085c04f804f82520a040ec401b89b60d141a4801b009e05cc0b4813522aa02cc31580a9000208b412781a722ee032424683aa8153013c0b480b3069245543158135025e04dc0b98175003604441a281a109b604f400883f306aa061405c80c923d60f540de80a922ee203c22080a50fa6102410b86d306b23b441b78711024e076c0778b7b016a44ac604868319ed03be1a4815f01de127c2559401090e22820afcccd1fae3e6406c88671d6d049e52f8a5506c22a642488fd714c102e60c2862b068a46c41dc88930f9a02e4122404f8036136c1c78497009e0f5c09391b1049a02cc30f8159289d049e26d8497009e0f5c1c78601069209041f883f3037a049c48492fb09fa1104012815f289d049e1c784db092e1804027824107e206f41eb8349080a0a0c0c284fd0882091440781108117127c5bd404f89b6125c1c7801b0692000411683c3075e0904127800f001a078c27e401b89b60d2400d9423071e125c000822d07ba0a4c120862b238a069a00dc11109b60d141a4817302d204dc0979155003605841e7808b1126032200dc16901660d248aa862b026a05cc0ba811109b600440028001045a069c127910905a2032420183db087a085c866880f08120ce419e8ed104d63342008c349003603c402782910022136c0b09517071e0004116846502e6093a008c04f00360ccc09e83150d5a00441cc41038472)) (q (ReplayFast.packedGroup 6 0x38c3b7840b03664a840cc400b827a01fc0b68007027a011403c801d02e605dc11381a10b96170409e800b2112019c07191bd207609b417486b0801702240d0840f008217041f285cb001611a401b84df0262112201bc025183a4654358833d061d002e78980891e6e103c31686250c3e04f403b90330016297c028897b04da0814932817d1f324f744688231045608bc59c837301ee0aac15388411b92205a00ec13d008a103c0b9817700ca007407c8036803b010490f82b721420f94166801c806f04f4022840f0f3a05cc0bb8f37027a0114169840f040a3e6401b81318f5a40ea01bc0370f3e1682032c079027a0114207804124e611a42fe80f907021e7410b8065031e19b48ca83b680cb0b4c79b807908d23ac4018804124e6089c0d0813d0f3e038ca398297040a3e6403284f70b4101962078065207503e626e8719089101e609e804100462b448c988b107c61ccc23d85c10eae03e40b8817302ee1f2c02d8079003b3e6400e8b392196002e00584a8803b0074a9f40d19a4e37fc0aa8dd88107020c04d80d1069640ca041c083013611fc80d40d18106026c23f8e688107020c04d84992065026e164905481070344824809b026203440418e030c42548c4359219001a533c2018455026a04448b783290035026e068900f0c4248647b395230a1e44247d68131044e020c701809b062205fc3cf813522ee414c1ff871320221ee4809413586920a3c21e8653042d026e09f809a82630344041809b1c0604c48078135027f11447fe4135827a133c3839012826328641a48131037e003c00690f303c617041ef84fd0755020e7098ddf0bee020a016c6890059026e0688e591cfa17dc310809b262a0f8a04dc2270c4217dc6968e032a4621ac88482d1069200347248e3307ca100c22a845b1cd20b9c0f78e2d01d649f404d883b1d0103460688e72825b18044cc83e3001e003450c81e30959027604e812d026718ac465813121e600340df412d844e115413d40d181a204b2098c4950aed0346184903301a23c247de8ef5119628642a28f7f20a6118478f806108da3af2068c30920663814701834901a20d1426d855b08aa123c5cb40d191ae44247de80d11d7a0d242878e051c06089c22a855b22ee14748298f7f05c601844398875109e20dc8bf807d1e7e3c7c02581b105a104be88b83f70b820ff2096c63308b9031e0638eb0824f0a2c7e8410780b6041681d8e7b069640a2081cc2b182a27c465441018806151207ac345044e48a2079d051201a0d4c81d40ef9f323bb47cf8f8b04ae3e72070ce7b20a20554806405d80ba3f32061c0e11fa100d6164801101e603bc37d82c901ea077409e8079206a0b2407980ef01ea030c04786fb22f204b41368035065903d607982c90186023c8a18027246e22c407786fb0f3e1efc3dc813d00f23e640bc81a11b360b4c2d040c381e603bc2f980c30df60b2409e807911ea05b420740f3859203cc07a80ff800e475207ac0b5019103ce16480112a45038681c90371f6a18640c44035859204f407785f30df604b4061807902fe08a481c8eb10d461f4c3ee90370e2600d40478e65116252cc91b95131f3213a407081ca806b477410882091ff6129420d803502c60ab40e540ef8592128c56881a2818f3abc19a8eba81871bec4ad40b5816a050443540b5815e286400084db06920d14127855b091e0f8c6cb800d016902be05383df00460f842e09315036d02ae1bf836714a9019e0d08066813f083c047c407011e395c1898e5e81330ccc022408f880e0d2c1ab8ff480bb3f7418d8fc880ab304c591405193d6297a01dc05d1e1d007e10b83a901fd0076438840c801744bc37186e12091001e0b68173012e002c222801f00a2007416480070a5a015401c82090f5e1d0482e84290bda3e947a3803b039221a431489551e89015600a80398852028c81440078112023c04b8051003a0264012800b0592122c0b981fb003e089c002816d02ee0684199813d00ee0fec91e90f304fa1f242e685c1000e01543cd84630f3200e452b8a7d14be3b6c55a4039851a096406280f5107e420c5218af2800f43cc2e585c1000e02ac358400787f648f43e490f3294a129c884848b044e01dc23993bb183a02bc10282cd000e027ca0088a3114e422c421817d007203dc76d8a5e813f31941d28c9280a3025c044808f02da014491e90f3080a06c2028c089011e025c028809900160d24477821925ba0b2400f822702da05dc0b981a1066604f405982b721421f9404f80ab983a09b4071409f8f960b34003905d020e319456780c301de0412028c089003e002c04b8005011e05b40bb8173066604f403b83490022027c059852d031602ac15b83e5243e42843b7891d004a0b3405780b71036432c0e2800700a250045ae8a5106c644ba028c1a1066604f402888a71086228483e80f706fe490c574409f812e000404488ef011e05b40b990f3043606c200fc00b012e0014044808f02da0d2409883f9062203e400e83e50b82007a00ec0110016025c0b68349066e09f4294400b812e023c0b6817702e606fc00582c9003a027c3e4923d0a1e07f4063409982da0262063c429014a3f747be8f3d203e4bac7dd40a5863640a204fc01d0016025c09e81ae803b025c002808902da0d2400e80150c8a007e87983c6803b) (ReplayFast.packedGroup 6 0xa0415d4023803e05dc082801f02ee1c240db401f866600f400f80051e12445c1fb952323aa3bd400685c10502084c0bc83e5026e44f200fc005027a0114029801f036e008c01980370dee05b42548005027a011400b8037034206dc36e8289081e0cd438180df2042422410281fd089603ba01bc1b702da0a242078335205100ce01e801f036e010400281f907ca007c0db8205004600f400f81b70112005c0028797031e051422c8041004a068409e8033026e0214056827701c500ce011801f036e022400b80050f2e063c0a283bf078a1c0c06781730891008e01e801f036e0104029813d1162008c1f1860105024f6c06c8fd7024e02ac2358a98803f00f4002813d008a005c2fb87090dfe09dc03681a1068a467c17393b7054600dc019801e80a7005c025820f018d012e7588eaf069638aa01ec0050562027c251401f80963c4a00dc0731db1005e09e80d3003e005c00d8053094603d48bc803d027a0684a0c845b0112018a032d2a104d1018e25183db02da102c09e8005052a06844778063035a1fac387820b04ee455c13282890eea04aa031c17702e605b4199840b027a001414a81a100c6019413b826480cb05dc0b9816d09460014093806523220a243d2812a80cb17344ee82db0eea104412a870f0c4a417a031c40b027a112426e827704ca3f5c06b87750f2e1e4c8dd828b0c5a077c42a86d500c609a454c403d827a001400b8053094603d48bc8295003e00f400d90a107ca487c2e285c10f2605b40b98177081e0f2c48182cd01ae0fbc156823680a7083c00f404b827a5494132403381f20eea00fc017036e1c2400b81048037005c083800b0cb2128a00bc005050204f45194011827a02f488b40058502005c00f80330622012c1a483750652006c90f8007044e00440028053237a2474032800d00d605bc03b886b025101de00f80330622004402580170692001c1ba83290036014c48e8709048101ae1a481d480cb00141a483e50506206c2954053827a011ca7e94cf07ca48140d14033802e007c019805280bf08cc1d6403380be007c002806b00660ccc03c806500ed01e60358333003e00cc09e817d14aa06840028a4700ee021c5274077827a01ac01980c11d81017e00f801700be01ac16480ae80d70ca4025870d0035017e025813d00be00cc06c806a80670d1408884db002e007c458804b000a04f41a4821f00ee11241d581690b8214a48aa803321e604cc05e833f059d01de1a484db068a087c08888b123ae18041d788fb001e0b3c19f8341025a09bc150821a80d7017c09e80c100d601e400b801f09b6012c002834900ee136c00f801723ae0ebc006800f069245548e7816f03c60b6c6a684fc80f3005c00f91d709b6012c0028349010201dc8e78d4d025901de8eb83af001e0d14a2785cb08863502035c00709b6005c00f88b1000a0d2422482a302d205d4094852880bf007c00b805387be17041f0800d21e6007c00b80a70046068a00bc01f00a6001c05f801680a71c2c00bc0170096007c0298007011e21ac90c833300be5234106817880a7001c0644017868a136c281804b003e00141a48017053e1c649ef4017868a136c28181fb0096007c002834900a6005c00387cd01a2156c0b4875f2569014e0fd80b302d606aa00bc1fb026e012c1a284db0a06277400f80050692471487980d10192005c0ab83a7062200cc89b8a1122ed013e07580ed1c55012e02d801f0096001c32c816f0f9203940d1404b800e0c9c0bc805b003e0014058865923ae06ac14091310251007e00f8327003e05bc209833302ea014c02583ed00ee013c0354077866606840278ae280d72d5c5b08b55019a2d7c9278cb10746215c186908b1eea2caa027c413032e068400f833302de05d4029804b009e0be41d9404f85f22bac57a837b29422bca025c3330826007c0b7817500a60be40d0813d032e013c18c8a5106f6012c6a48aea80970e1c0254053879a006a027c01f064e104c09e81970666068452c8253009d007e32d801e809f29c4534815114dd012e530839114b1007e0038413036e032400f817902b2012c029804f009a04a2029c413036e03243028128809f0d24209833306da0f9c173805b0035012e2098007036e1474a1680c906924b341e88283037a0aa200fc413000e06dc1f9942d0192068409e819700220d2419981690096014c00d804f0aa2154c2aa80cf09c6138428d806b004a104406b807707a2247405b801f01f643d40ca8265033e040a03bc41300ee0322029c1b923d61052027c007082603240258169036e0fcca1680110692014c11383d1037a0aa40128d850306119c139804e80a7001c20980c90666006c025942d244a0f9c2e1807900a6079436d405388260ccc0cb801100a61c3a03cc00708260324199801b00ef489409481b680cf351c87d406588d606ec445839a806f02ac01b4063a5422e2a01bc065003a122c574821500c62e2c0d2803716a9018e0d28b5506f62dcc19d819117021594a6a86132992018c45086750e4e2e2483e8db30cae1dbc93c870e80cb007452b8333042a26945b98b55006e044c5c5403780120dc41f68b89087607d45c1401d806e00740458a54806f2e1c52b84ab16e50076248849314bd002e199817700f203fc005813d037201141fc833b0012016c32c82770f92))) (q (q (ReplayFast.packedGroup 6 0x24e18193128033146c00c409188320572047c31f0335010e002804280ff090c4b740558e36046a028c0050469011601e8553116e06f201ec333027a001419d803d00a20d240228af3148e2bc457487750d7e127c0f84051807a001419d8ae315e22ba483d835b1a0a0b0456f403d827a00f41c38349000a011419d807f00a24d5442e894b00a9022e0b6827e80ff01fc01e909d27722c6a03fc13d134e00f609e807f14a200f44508089865e0a6a01ec13d0692011403f800514be4ef41c38579210641f49aa818d24c24a5492180c5027600f4552407f827a01fc044909d069201149de83870af22d1404588a1210641f49aa818d252a490c062813b007b1aec3b78255218243dc01e408b8a9a52f402c835b01762cc2044c0fd00ff00145ae808904aa01fa044c005170e0e1c9af9083114253540028ba6810f00145c3407f80fe04f41a4804509ae0e1c0bd80050af22e1c9af833102fa217c3cd853d16f501fe09e8349000a01145c38b91019a0cc4777817d08562e9203ec13d15ce2d4c52a800501290186888855a80b70b240b6800c8077003490c849a80630d14996402fa49e3412014c0970019008e30782d903524512006c00d005e00a407f8022805300341fd802f006204f40068007013200f400280910f5e4174104803b1f0a10a4a9e8028807b224482f403b82e60032018c02f01e600341fd809f005f04f40068f85005e001400580070132475481d90290a2a0cd482f809120a100be0068279000e092c0bb817300023e1401e845508c24754017838b03ee13a470790291e8a3f947608fc300f2045401888e320ba21bc1578846805f0034003803d23aa115496e8279052a092c0bb81731f0a00bc15b84e90002383c014807920b900be0008e0f205241447d28f451fca01e40f682ab20ba1f2c16687a718f900a67d289191e8900360068015820a109c04384391cf500360008f85001a03847078e7b20a20d44814801520be00e422a845f08c2442404d8ec11f8601844378875221a20dc0e3807d1f4a3c9c080838a802b39ec1a890291c1e000404e400d801a0fa40f0921d1f0a001409e8015013201fc82f80910f5e1d043cf905d2aa239ec760802910920b6408b4015800a005429680b30f6e0bba006c02f001a2bfc814402fa052548c7c2800500b602243cf841d1e4e143c1a4802f0f7a1ebc7f2905f0a56455427191091f8600ec30c82a5122604e47a2402f8a1e001402d905d0116417c3a081171cf64034017800500b61e7c06e408ba0ba001402d879f0e2644241ff8fc28113464c2fb836d299e117c22a921d0c660014245813d0002107488f952306920a7c26d8403184a1d043c6818127ae370c47e82d914be1aec4a08a66810f21aca91800d0222533a040d17721f901fe28a8f8480f33d34300855b09fa1ca202ec1ab02ee01740b981ab00f23cf480f900300fe3e6c90688610db207f47dd88e302da3df203fc205035501e603c8ff509460b24052407989460c6c2144077849a07aca6e891c80eb04f4a7e406d844e085c34c954680d706f41e8800080cb10b4047401d827a001400e406380e606840b34019a6620064948405f96a62b9c5cd873d2801016e310817e80a71ad406a819d1d65013e22b845280830c0c21291eb02f100f600284ce807300140494033819202d40db40178902027c3109523243204d2004c0e700ca06ca002c0170012195c02d8005012e00cc058832705021f2407290f702f244c41754009808200f40d0833315c60ccc01c80090eea50745aa4041807a0ccc5af403d802e104c01e80db06e206b404b865b0066032403a8041042644f40e188df00e1010601e8041007200241b8843b0342039c17c837b04ee0e5c13288a121064d545d98bc717fe096a020c03d00720dc421d81f4807b00e4004803d00821dd477792a1019609dc593404180820d7c5d44041807a00e40048125279900f601c81a11a0a07d45794039800a0ccc01bc13d0089002609e8009002e196c199803700b60c9c3e4876f2542294201bc00900660fa419980370342298401c85850eea54644a388d90a2e296201cca6914de132c5364037802e196c209809701920f3c0d08a55148e00241c38a6114560a040be40098012298a00fc33314a100261998009003e070c0c94033802e104c04b8878803f0ccc004801f05c2064a00fc1ad06e206841d88a570182295421b8ec101aa0e1c52c817b0569005e00f870b002d007e00280170622007c8ea8a19017d007e09e80050132005c00f82c90071007e0d1801f000a005c188804111620f8c30081f9059205b40b981770212240c1e582cd07de0ab459d401f800a016c00f83270f92232c0d1401f82ee016c00b83110f96007c0209266804740a4051900c803f005c00291d500b600e200bc005002e016c00f800b02ee008c25182f50f91008e32c8016803f005c02d8005003e548c082401f802e016c00281b711962bba00bc005002e007c0bb816f0046548c0648033222e0fdc8e98a19001a1c3c1df9273006e048a019c005002e0ccc00f82f9034205dc0ba80232a4600cc0d680c902de1c0c48e812f07ee112401bd2d313b900ce064813d008a00d4458808300660a0402f817d006e26bc758403782fa04f4027803708764f3411d8364806f32ec7778bdc806700d404181ad027a) (ReplayFast.packedGroup 6 0xc0008005006a00cc07f8007001601740349153225d001600280070016475402e4005864e0b0c0d1824f0192001400487c70032466c27c8178801315448eb829d003d0016064824f01fe00f4075805301dd000e00682c30046040c0508395001204ec0b7816d02d210cc2188073000a00dc007801501260f4400e80130006041401280e521ee052c08e805105d60dec393802704da10eca0088a11146420c83e908b269612140518aea8007000c18282ea803b047c00e4015872a0b0c0b7816d02d2003c0028037086210cc09d802900c6047c00a83e72a020482014c2c302de05b40b4800f000a10c403984330206052c0128185005215442a9801d01d2022c3e34029886201cc1ca8037086604ec0338015820600c400a400f800a10c403984330206003c1eb804707a60f6487d85cb0c56110c079805101a211dc067401d84a2139c38d8050802b007404f8379002900761ca807c802b4d2c84188a1073a0d6c1af8b3c800b10c40398433020603c428e942d0a4a014430081bd00c2005400285d30e8e0f9c00780470886034406540058c0206f400a801d06f604ec10b802907ae011c026876b264210ec002858d13bd00a614192fb017100561e981050505002600682c30046040c050839501560c9c04b843302f210c41bb8009002a03c407e83f30492007404983d1005201ac10b80b301ae10f40f380f722ee19cc0288267007d00561938431086603041bb817902060e5400a809307a200b4017876b058a43dc175402f87a2024c3e384470f3a01ac10b843d01ee039c185925d016500b61ca8037005a1d2404787c708761dbc13a402d8b9a523487d4015872a47ac3e3876f00bd002605083950046025c0558009002900a61e8806b013a01b422d80f4802b00dc124843107e603f4078832708660ddc0bc8103002a0bac17e86050572085c97d80270132079c9698071057e099c9094027864a02ca00ac0150086135200ac263225d00260508023012e003419384310866143c0bc8103072a43dc175800300120144179913103e635a4136823d08f100261ca876f002a0264004802f04e900560e6804e801b008c00a800d004e00b40148432805b005432e800c804f003404080270ca20db41068376804f020411380f9064e0ddca8087ca802b008c0b7816d002a009c32e8081044e03e437985250f91009e040822701f2005401386f30f9218ac8d040278cba0052011c0a101560b240118303013605b4013803b05920c0c1ca809b02da009c193865302d2000413c848b08c2117c22a8039008a00b43e2861f01c623c49098223016500b622a845f064e03a41c586490ca600b40204045859206148be80da8083032c0768217010a484a01cc6330d76496c044808c804f0c9c164805b23361f22011c2c90072008c01380d3084a108c20b8327270606d402083eb22c61f4433782eb1996013407480cd01b5009e01c802308460b240508395015601240138037064e1f243b78395008a013e21d8274808b09b403f919f00123cb479586df1e51009e0508023009200e419384250846105c164827901561f2c3e480410c0223ac0ab851f008a28040308283004e011c058838502021b7c2f0892f2059012601c84250846105c16482790bfa042c0248045064e1f2c3e48165008219ac0ab851f00c2036c05b404985920c9c01c84250846105c3e587c9228e010416e8395009202cc12382ea80931f2c13682eb199602fc3b0913c804700e40568c6f014202ac1ca82c9015a012401c80af009e43f420f80e5044218ac87b80bd059202c406d8f8504f20c9c9c182eb228e05e40708003039e091c02a8217016e19bc1c281010dbe17840118fc4807b00f450e4053827a01ba00fc03d00f10016002813d00a50026004801e820b00f415440b9807a02e2081c03d03890406764801e81ff0d8c00f40fd807a0a3a03dc07b003d03ee198801e81f300f421740f7807a054a07ac03d1ab503ce09e948e81df50c400f402b8056007a05ec13d017903b601e852e81d700f423340e9807a13f2073c03d0699038e01e82b281c33aa400f40dfa13a007a06ed2a3003d036e9eb801e81b34ee400f40d7827a4bc206ad36b003d034e09e92f281a3343c00f40cf807a250a066c13d2229032e01e8f4c818f00f429540c18956007a05fc0050d6902ee074801e816f00f42ad40b5800a2d72059c005027a0a32046c0050dad020601e82e6809f04f4002828d064e025c9c181ab21fa03940e0808c809304f400f80a1015602b40578039059209e41ca80070f76056c3c281ab01ca0fcc193938328860124060913105d60524130826327ae02c402787cd01020da41c28ec90dbe3cb40748ecc809f04f400f800501821ad41c28ec90912013a024c3f301ca0c9ca2187bb2706046413683930292012425a92fb021902c600f8e7f1e5203a476240af80720b240da40ad8cba00e2030c13d007a435403040ab814200140548af1010e007c198817c815309b4002825e814b001457840a38ace3e3a050c333000a2d741998ae301fa007a04fc00515e2043c57a405b80b6068a04ec025183a028406f409b807a10fc006401f8342007c136809a803f007c002813d14be05f476d8a56803f04f400f409b827a02a2028c33300a10266136913c805b090c0164095862e0b7a027c005009d)) (q (ReplayFast.packedGroup 4 0x51c02c8d0515be2b840108add01ba2ba2003c37b114241f43f9400581561afc5744003800a037c00140058006061c19980b501f602a40be4003800605f4136808701b22c6a001c33316aa000451188a120fa420c1ae858d05ae4e6c52180d525024a545a2813b018a2c6c3b786bb288900060d080ab0002000c06f8b8880072bcc000c023001a00043df87b30006001407880070cba005c90c8076800f03c429680c7080a0cdc20c82ee800b02840558023001a00043d98005072a00dc003840f0cba548a003c0ab00460004002816d0cba006c03285f7000e0f94a6e80f301dd001e0558023001a00043df87b900061ecc002816d02d2197400d8e6500f6112426f84dd000e059c10381ff00120252003c0650bee4f44077807508d208fc1368649011a16a2002c65d01fd000e000865d001a00043d9802301420e5405580ff0006001c0b68421081e00da001c00d006a02ac07f80010f721efc01180a10106000c0328005002227340774005814202ac011800d000200140b487bf0f661ee401a8083000603fc07e80650c42015c10381ff042e113c004cf990cc2030a002c7bf0f7200d4041800305320192001c0ff02060e5445885f7014e0a8c7cc94f9071e1ccc2db803701222cf4732804b06be19f405d93cd1795000600680230156) (q (ReplayFast.packedGroup 1 0xdec00280a515d200ac3d2839e800f000c1bd88a120fa075c052400580060ccc5718003000a001c1bd87f31292221c000800306f60e74195839f05fe) (ReplayFast.packedGroup 0 0xd0833300062b8c0018001000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31209 : (runProg 6 (evenMask 217) (s31209,get4 s31209 0) p31209).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4157 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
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
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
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
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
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
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6501 := (m.poolC false [27, 39] [12] 0 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h44 h63 h64 h76 h78 h80 h84 h88 h103 h108 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s31209 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3304,(R Z7747 u64 64),(R u1 Z3 1)⟩,⟨(R u84 Z1025 84),(R Z4438 u103 103),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1818,(R Z5290 u103 103),Z1818,Z1818⟩,⟨(R u113 Z2556 113),(R (R Z6632 u44 44) u108 108),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z164 u20 20),Z3534,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u88 (R u84 Z1240 84) 88),Z4813,(R u88 (R u84 Z1240 84) 88),(R u88 (R u84 Z1240 84) 88)⟩,⟨Z1996,Z5633,Z1996,Z1996⟩,⟨Z2750,Z6874,Z2750,Z2750⟩⟩,⟨⟨(R u88 (R u80 Z387 80) 88),Z3794,(R u88 (R u80 Z387 80) 88),(R u88 (R u80 Z387 80) 88)⟩,⟨Z1426,(R (R Z5093 u14 14) u78 78),Z1426,Z1426⟩,⟨Z2182,Z5847,Z2182,Z2182⟩,⟨Z2880,Z7126,Z2880,Z2880⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4134 u14 14) u78 78),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R (R (R Z5165 u14 14) u78 78) u103 103),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u45 Z2386 45),Z6244,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u63 Z3018 63),(R (R Z7380 u44 44) u108 108),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3325,(R (R Z7777 u44 44) u108 108),(R u65 Z29 65)⟩,⟨(R u93 Z1082 93),Z4570,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1854,(R Z5486 u103 103),Z1854,Z1854⟩,⟨(R u113 Z2604 113),(R Z6700 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3614,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1299 93),Z4836,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2041,Z5677,Z2041,Z2041⟩,⟨Z2774,(R Z6970 u64 64),Z2774,Z2774⟩⟩,⟨⟨Z455,Z3843,Z455,Z455⟩,⟨(R u76 Z1455 76),(R (R Z5110 u14 14) u78 78),(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨Z2232,Z5998,Z2232,Z2232⟩,⟨(R u113 Z2934 113),(R (R Z7154 u44 44) u108 108),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R (R Z4155 u14 14) u78 78),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z5184 u14 14) u78 78),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R Z6376 u44 44) u108 108),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨Z3054,(R (R Z7549 u44 44) u108 108),Z3054,Z3054⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3393,Z7812,(R u65 Z65 65)⟩,⟨(R u88 Z1125 88),Z4688,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R u109 Z1917 109),(R Z5551 u103 103),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2659,Z6797,Z2659,Z2659⟩⟩,⟨⟨(R Z297 u78 78),Z3672,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1351,Z4869,Z1351,Z1351⟩,⟨Z2072,(R Z5726 u103 103),Z2072,Z2072⟩,⟨(R u63 Z2796 63),(R (R (R Z7021 u44 44) u64 64) u108 108),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨Z531,Z3880,Z531,Z531⟩,⟨(R u93 Z1488 93),(R (R Z5128 u14 14) u78 78),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2314 109),(R (R Z6074 u44 44) u108 108),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2971,(R (R Z7275 u44 44) u108 108),Z2971,Z2971⟩⟩,⟨⟨Z900,(R (R Z4172 u14 14) u78 78),Z900,Z900⟩,⟨Z1712,Z5229,Z1712,Z1712⟩,⟨(R u113 Z2506 113),Z6444,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3099 u108 108),(R (R Z7616 u44 44) u108 108),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3488,Z7834,(R u1 Z102 1)⟩,⟨(R u88 Z1180 88),(R (R Z4765 u14 14) u78 78),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1963,Z5599,Z1963,Z1963⟩,⟨Z2681,Z6853,Z2681,Z2681⟩⟩,⟨⟨(R Z349 u103 103),Z3739,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1378,(R (R Z5061 u14 14) u78 78),Z1378,Z1378⟩,⟨(R u109 Z2121 109),(R Z5793 u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2843,Z7062,Z2843,Z2843⟩⟩,⟨⟨Z555,Z3998,Z555,Z555⟩,⟨(R u29 Z1505 29),(R (R Z5146 u14 14) u78 78),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2331 45),Z6140,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z2991,Z7354,Z2991,Z2991⟩⟩,⟨⟨(R Z959 u20 20),Z4232,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1760,Z5261,Z1760,Z1760⟩,⟨(R u49 Z2523 49),Z6564,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3198,(R (R Z7715 u44 44) u108 108),Z3198,Z3198⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3308,(R (R Z7751 u44 44) u108 108),(R u1 Z11 1)⟩,⟨(R u84 Z1031 84),Z4476,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1824,Z5307,Z1824,Z1824⟩,⟨(R u49 Z2576 49),(R (R Z6644 u44 44) u108 108),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u84 (R u76 Z175 76) 84),Z3542,(R u84 (R u76 Z175 76) 84),(R u84 (R u76 Z175 76) 84)⟩,⟨(R u88 (R u84 Z1245 84) 88),Z4817,(R u88 (R u84 Z1245 84) 88),(R u88 (R u84 Z1245 84) 88)⟩,⟨Z2002,Z5650,Z2002,Z2002⟩,⟨Z2757,(R Z6882 u64 64),Z2757,Z2757⟩⟩,⟨⟨(R u80 Z394 80),Z3800,(R u80 Z394 80),(R u80 Z394 80)⟩,⟨Z1440,(R (R Z5097 u14 14) u78 78),Z1440,Z1440⟩,⟨(R Z2186 u108 108),Z5869,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u88 Z2884 88),Z7137,(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z4140 u14 14) u78 78),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1580 93),(R (R (R Z5169 u14 14) u78 78) u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u63 (R u45 Z2396 45) 63),Z6264,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3033,(R Z7396 u64 64),Z3033,Z3033⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3333,(R (R (R Z7781 u44 44) u64 64) u108 108),(R u1 Z36 1)⟩,⟨Z1095,(R Z4592 u103 103),Z1095,Z1095⟩,⟨Z1863,Z5528,Z1863,Z1863⟩,⟨(R u113 Z2614 113),Z6720,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3618,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1317,Z4845,Z1317,Z1317⟩,⟨Z2045,(R Z5684 u103 103),Z2045,Z2045⟩,⟨Z2778,(R Z6991 u64 64),Z2778,Z2778⟩⟩,⟨⟨(R (R Z480 u12 12) u14 14),Z3857,(R (R Z480 u12 12) u14 14),(R (R Z480 u12 12) u14 14)⟩,⟨(R u29 Z1468 29),(R (R Z5115 u14 14) u78 78),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R Z2237 u108 108),(R (R Z6004 u44 44) u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z2950,(R Z7162 u64 64),Z2950,Z2950⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),(R (R (R Z4159 u14 14) u78 78) u103 103),(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R u88 Z1650 88),(R (R Z5190 u14 14) u78 78),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2475,Z6392,Z2475,Z2475⟩,⟨(R (R Z3075 u44 44) u64 64),(R Z7565 u64 64),(R (R Z3075 u44 44) u64 64),(R (R Z3075 u44 44) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3417,(R (R Z7818 u44 44) u108 108),(R u65 Z69 65)⟩,⟨(R u88 Z1136 88),(R (R Z4753 u14 14) u78 78),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1937,(R Z5559 u103 103),Z1937,Z1937⟩,⟨(R u84 Z2663 84),Z6813,(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨Z305,Z3680,Z305,Z305⟩,⟨Z1355,(R Z4879 u103 103),Z1355,Z1355⟩,⟨Z2076,Z5734,Z2076,Z2076⟩,⟨(R u63 Z2805 63),(R Z7030 u64 64),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨(R u76 Z539 76),Z3884,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u93 Z1492 93),(R (R Z5133 u14 14) u78 78),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2318 109),Z6092,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z2976,Z7311,Z2976,Z2976⟩⟩,⟨⟨(R Z907 u20 20),(R (R Z4178 u14 14) u78 78),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1735,Z5233,Z1735,Z1735⟩,⟨(R u113 Z2510 113),Z6501,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3103 u108 108),(R (R Z7690 u44 44) u108 108),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3495,Z7843,(R u65 Z118 65)⟩,⟨(R u88 Z1184 88),Z4773,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1969,Z5606,Z1969,Z1969⟩,⟨(R u113 Z2708 113),Z6858,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z354,Z3759,Z354,Z354⟩,⟨Z1404,(R (R (R Z5065 u14 14) u78 78) u103 103),Z1404,Z1404⟩,⟨Z2136,Z5802,Z2136,Z2136⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z7067 u64 64),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4016,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u93 Z1530 93),(R (R Z5151 u14 14) u78 78),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2337 45),Z6156,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z2996,Z7358,Z2996,Z2996⟩⟩,⟨⟨(R u84 Z969 84),Z4314,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1765,Z5266,Z1765,Z1765⟩,⟨(R u49 Z2527 49),Z6580,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3207,Z7719,Z3207,Z3207⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3313 u127 127),Z7760,(R u65 Z21 65)⟩,⟨(R u84 Z1035 84),Z4515,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1831,(R Z5435 u103 103),Z1831,Z1831⟩,⟨(R u49 Z2586 49),(R (R (R Z6652 u44 44) u64 64) u108 108),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u76 Z182 76),Z3575,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u29 Z1255 29),Z4823,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2033,Z5659,Z2033,Z2033⟩,⟨Z2763,Z6897,Z2763,Z2763⟩⟩,⟨⟨(R u88 Z398 88),Z3821,(R u88 Z398 88),(R u88 Z398 88)⟩,⟨(R u76 Z1445 76),(R (R Z5102 u14 14) u78 78),(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨Z2203,Z5956,Z2203,Z2203⟩,⟨Z2893,Z7143,Z2893,Z2893⟩⟩,⟨⟨Z750,(R (R Z4146 u14 14) u78 78),Z750,Z750⟩,⟨(R u93 Z1593 93),(R (R Z5174 u14 14) u78 78),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2412 109),Z6284,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3045,(R (R Z7524 u44 44) u108 108),Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3351,(R (R Z7797 u44 44) u108 108),(R u1 Z40 1)⟩,⟨Z1114,(R Z4624 u103 103),Z1114,Z1114⟩,⟨(R Z1869 u108 108),(R Z5534 u103 103),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2626,Z6737,Z2626,Z2626⟩⟩,⟨⟨Z259,Z3639,Z259,Z259⟩,⟨Z1326,Z4852,Z1326,Z1326⟩,⟨Z2049,Z5714,Z2049,Z2049⟩,⟨Z2782,(R (R Z7009 u44 44) u108 108),Z2782,Z2782⟩⟩,⟨⟨Z495,Z3868,Z495,Z495⟩,⟨(R u29 Z1474 29),(R (R (R Z5119 u14 14) u78 78) u103 103),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2241,Z6024,Z2241,Z2241⟩,⟨Z2959,(R (R Z7241 u44 44) u108 108),Z2959,Z2959⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4163 u14 14) u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5218,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2482 u108 108),Z6412,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3082,(R (R Z7598 u44 44) u108 108),Z3082,Z3082⟩⟩⟩,⟨⟨⟨Z88,Z3428,(R (R (R Z7822 u44 44) u64 64) u108 108),Z88⟩,⟨Z1148,(R (R Z4757 u14 14) u78 78),Z1148,Z1148⟩,⟨Z1948,(R Z5563 u103 103),Z1948,Z1948⟩,⟨Z2668,Z6836,Z2668,Z2668⟩⟩,⟨⟨Z314,Z3691,Z314,Z314⟩,⟨Z1359,Z4886,Z1359,Z1359⟩,⟨(R Z2080 u103 103),Z5750,(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨Z2820,(R (R Z7046 u44 44) u108 108),Z2820,Z2820⟩⟩,⟨⟨(R u76 Z544 76),(R (R Z3978 u14 14) u78 78),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u93 Z1496 93),(R (R Z5138 u14 14) u78 78),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2322 109),Z6104,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2983,Z7323,Z2983,Z2983⟩⟩,⟨⟨(R u84 Z923 84),(R (R Z4183 u14 14) u78 78),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1750,Z5244,Z1750,Z1750⟩,⟨(R u113 Z2514 113),Z6524,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7705 u44 44) u108 108),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3501,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 Z1231 88),Z4782,(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨Z1974,(R Z5617 u103 103),Z1974,Z1974⟩,⟨(R u113 Z2726 113),(R (R Z6863 u44 44) u108 108),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3763,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1409,(R (R Z5069 u14 14) u78 78),Z1409,Z1409⟩,⟨(R Z2157 u44 44),(R Z5819 u103 103),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2871,Z7097,Z2871,Z2871⟩⟩,⟨⟨(R u76 Z599 76),Z4036,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R Z1552 u78 78),(R (R Z5155 u14 14) u78 78),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u109 Z2360 109),Z6170,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u63 Z3000 63),Z7365,(R u63 Z3000 63),(R u63 Z3000 63)⟩⟩,⟨⟨Z980,Z4378,Z980,Z980⟩,⟨Z1799,Z5281,Z1799,Z1799⟩,⟨(R u49 Z2532 49),(R Z6600 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7731 u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3318,(R (R Z7769 u44 44) u108 108),(R u65 Z25 65)⟩,⟨Z1065,Z4554,Z1065,Z1065⟩,⟨Z1847,(R Z5473 u103 103),Z1847,Z1847⟩,⟨(R u49 Z2590 49),Z6676,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z194,Z3589,Z194,Z194⟩,⟨(R u93 Z1286 93),(R Z4830 u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2037,Z5669,Z2037,Z2037⟩,⟨Z2770,Z6909,Z2770,Z2770⟩⟩,⟨⟨(R u65 Z440 65),Z3827,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u76 Z1449 76),(R (R Z5106 u14 14) u78 78),(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R Z2212 u44 44),Z5976,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u113 Z2921 113),Z7149,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u80 Z759 80),(R (R Z4151 u14 14) u78 78),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z5179 u14 14) u78 78),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R (R Z2456 u44 44) u64 64),Z6350,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3049,(R (R Z7539 u44 44) u108 108),Z3049,Z3049⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3359,(R (R Z7801 u44 44) u108 108),(R u1 Z44 1)⟩,⟨(R Z1119 u24 24),(R Z4636 u103 103),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u45 Z1879 45),Z5538,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R Z2651 u20 20),Z6766,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z292,Z3651,Z292,Z292⟩,⟨Z1341,(R Z4860 u103 103),Z1341,Z1341⟩,⟨Z2068,Z5721,Z2068,Z2068⟩,⟨Z2786,(R Z7015 u64 64),Z2786,Z2786⟩⟩,⟨⟨(R Z510 u78 78),Z3876,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1484 93),(R (R Z5123 u14 14) u78 78),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2303 45),Z6036,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2965,Z7269,Z2965,Z2965⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4167 u14 14) u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5223,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2494 49),Z6428,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3089,(R Z7611 u64 64),Z3089,Z3089⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3463,(R (R (R Z7829 u44 44) u64 64) u108 108),(R u1 Z92 1)⟩,⟨(R Z1169 u24 24),(R (R Z4761 u14 14) u78 78),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1956,Z5581,Z1956,Z1956⟩,⟨(R u84 Z2672 84),Z6843,(R u84 Z2672 84),(R u84 Z2672 84)⟩⟩,⟨⟨Z340,Z3719,Z340,Z340⟩,⟨Z1368,Z4901,Z1368,Z1368⟩,⟨(R u45 Z2090 45),Z5784,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R (R Z2838 u103 103) u127 127),Z7058,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨(R u76 Z548 76),Z3984,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨Z1500,(R (R Z5142 u14 14) u78 78),Z1500,Z1500⟩,⟨(R u109 Z2326 109),Z6120,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z2987,Z7344,Z2987,Z2987⟩⟩,⟨⟨Z934,Z4216,Z934,Z934⟩,⟨Z1754,Z5255,Z1754,Z1754⟩,⟨(R u113 Z2518 113),(R (R Z6542 u44 44) u108 108),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R (R Z3182 u61 61) u64 64),Z7709,(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨Z148,Z3524,Z148,Z148⟩,⟨(R u88 Z1236 88),(R Z4805 u103 103),(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨Z1984,Z5623,Z1984,Z1984⟩,⟨Z2743,(R (R Z6867 u44 44) u108 108),Z2743,Z2743⟩⟩,⟨⟨Z380,Z3769,Z380,Z380⟩,⟨Z1413,(R (R Z5089 u14 14) u78 78),Z1413,Z1413⟩,⟨Z2171,(R Z5833 u103 103),Z2171,Z2171⟩,⟨(R u88 Z2876 88),Z7105,(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R (R Z4124 u14 14) u78 78),(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R u29 Z1556 29),(R (R Z5160 u14 14) u78 78),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2382,(R (R Z6208 u44 44) u108 108),Z2382,Z2382⟩,⟨Z3009,Z7371,Z3009,Z3009⟩⟩,⟨⟨(R u84 Z1019 84),Z4402,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R Z1813 u103 103),(R Z5286 u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2552 113),Z6614,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨(R u63 (R Z3237 u61 61) 63),(R Z7740 u64 64),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3305,(R (R Z7748 u44 44) u108 108),(R u1 Z5 1)⟩,⟨(R u88 (R u84 Z1026 84) 88),Z4450,(R u88 (R u84 Z1026 84) 88),(R u88 (R u84 Z1026 84) 88)⟩,⟨Z1819,Z5295,Z1819,Z1819⟩,⟨(R u113 Z2557 113),(R (R Z6634 u44 44) u108 108),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),Z3536,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u88 Z1242 88),Z4814,(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨Z1998,Z5644,Z1998,Z1998⟩,⟨Z2751,Z6875,Z2751,Z2751⟩⟩,⟨⟨(R u80 Z388 80),Z3795,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨(R (R Z1437 u12 12) u20 20),(R (R (R Z5094 u14 14) u78 78) u103 103),(R (R Z1437 u12 12) u20 20),(R (R Z1437 u12 12) u20 20)⟩,⟨(R Z2183 u108 108),Z5848,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u88 Z2881 88),(R Z7127 u64 64),(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4136 u14 14) u78 78),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1567 29),(R (R (R Z5166 u14 14) u78 78) u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2393 45),Z6252,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3023,(R (R Z7381 u44 44) u108 108),Z3023,Z3023⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3326,(R (R Z7778 u44 44) u108 108),(R u65 Z30 65)⟩,⟨(R u93 Z1083 93),Z4576,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1856,Z5511,Z1856,Z1856⟩,⟨(R u113 Z2605 113),Z6704,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3615,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1304,Z4838,Z1304,Z1304⟩,⟨Z2042,Z5678,Z2042,Z2042⟩,⟨Z2775,Z6984,Z2775,Z2775⟩⟩,⟨⟨Z459,Z3847,Z459,Z459⟩,⟨(R u84 Z1457 84),(R (R Z5111 u14 14) u78 78),(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨Z2233,Z6000,Z2233,Z2233⟩,⟨(R u113 Z2939 113),(R (R Z7155 u44 44) u108 108),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u80 Z811 80),(R (R Z4156 u14 14) u78 78),(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R u88 (R u80 Z1640 80) 88),(R (R Z5185 u14 14) u78 78),(R u88 (R u80 Z1640 80) 88),(R u88 (R u80 Z1640 80) 88)⟩,⟨Z2469,Z6380,Z2469,Z2469⟩,⟨Z3056,(R (R Z7550 u44 44) u108 108),Z3056,Z3056⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3395,(R Z7814 u64 64),(R u65 Z66 65)⟩,⟨(R u88 Z1132 88),Z4696,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R Z1920 u103 103),Z5552,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2660,Z6803,Z2660,Z2660⟩⟩,⟨⟨(R Z299 u78 78),Z3675,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1352,Z4872,Z1352,Z1352⟩,⟨Z2073,(R Z5727 u103 103),Z2073,Z2073⟩,⟨Z2797,Z7024,Z2797,Z2797⟩⟩,⟨⟨(R Z535 u12 12),Z3881,(R Z535 u12 12),(R Z535 u12 12)⟩,⟨(R u93 Z1489 93),(R (R Z5129 u14 14) u78 78),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2315 109),(R (R Z6076 u44 44) u108 108),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2972,(R (R Z7276 u44 44) u108 108),Z2972,Z2972⟩⟩,⟨⟨Z901,(R (R Z4174 u14 14) u78 78),Z901,Z901⟩,⟨Z1723,Z5230,Z1723,Z1723⟩,⟨(R u113 Z2507 113),(R Z6446 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3100,(R (R (R Z7617 u44 44) u64 64) u108 108),Z3100,Z3100⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3489,Z7837,(R u1 Z103 1)⟩,⟨(R u88 Z1181 88),(R (R Z4766 u14 14) u78 78),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1966,(R Z5600 u103 103),Z1966,Z1966⟩,⟨(R u49 Z2682 49),(R Z6855 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z350 u103 103),Z3741,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1380,(R (R Z5062 u14 14) u78 78),Z1380,Z1380⟩,⟨(R u109 Z2122 109),(R Z5794 u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2846,Z7063,Z2846,Z2846⟩⟩,⟨⟨Z557,Z4006,Z557,Z557⟩,⟨(R u29 Z1507 29),(R (R Z5148 u14 14) u78 78),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2332 45),(R (R Z6144 u44 44) u108 108),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z2993,(R (R Z7355 u44 44) u108 108),Z2993,Z2993⟩⟩,⟨⟨(R Z960 u20 20),Z4240,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1761,Z5262,Z1761,Z1761⟩,⟨(R u49 Z2524 49),(R Z6568 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3199,(R (R Z7716 u44 44) u108 108),Z3199,Z3199⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3310,(R (R Z7752 u44 44) u108 108),(R u1 Z18 1)⟩,⟨(R u88 (R u84 Z1032 84) 88),Z4488,(R u88 (R u84 Z1032 84) 88),(R u88 (R u84 Z1032 84) 88)⟩,⟨Z1825,Z5308,Z1825,Z1825⟩,⟨(R u49 Z2577 49),(R (R Z6646 u44 44) u108 108),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u76 Z176 76),Z3543,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u88 (R u84 Z1246 84) 88),(R Z4818 u103 103),(R u88 (R u84 Z1246 84) 88),(R u88 (R u84 Z1246 84) 88)⟩,⟨Z2030,Z5653,Z2030,Z2030⟩,⟨Z2758,Z6890,Z2758,Z2758⟩⟩,⟨⟨(R u88 Z395 88),Z3811,(R u88 Z395 88),(R u88 Z395 88)⟩,⟨(R u84 Z1441 84),(R (R Z5098 u14 14) u78 78),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2187,Z5874,Z2187,Z2187⟩,⟨(R u88 Z2885 88),(R (R Z7138 u44 44) u108 108),(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4142 u14 14) u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1582 93),(R (R (R Z5170 u14 14) u78 78) u103 103),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2397 45),(R (R Z6268 u44 44) u108 108),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3034,(R (R Z7494 u44 44) u108 108),Z3034,Z3034⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3335,(R Z7790 u64 64),(R u1 Z37 1)⟩,⟨Z1102,Z4600,Z1102,Z1102⟩,⟨(R Z1865 u108 108),Z5529,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2615 113),(R (R Z6724 u44 44) u108 108),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3619,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1321,Z4846,Z1321,Z1321⟩,⟨Z2046,Z5702,Z2046,Z2046⟩,⟨Z2779,(R (R Z6994 u44 44) u108 108),Z2779,Z2779⟩⟩,⟨⟨(R Z483 u12 12),Z3860,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u29 Z1470 29),(R (R Z5116 u14 14) u78 78),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R Z2238 u108 108),Z6008,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z2952,(R Z7166 u64 64),Z2952,Z2952⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R (R (R Z4160 u14 14) u78 78) u103 103),(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u80 Z1651 80),Z5208,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u80 Z2476 80),Z6396,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R (R Z3078 u44 44) u64 64),(R (R Z7590 u44 44) u108 108),(R (R Z3078 u44 44) u64 64),(R (R Z3078 u44 44) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3418,(R (R Z7819 u44 44) u108 108),(R u65 Z70 65)⟩,⟨(R u88 Z1137 88),(R (R Z4754 u14 14) u78 78),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1940,(R Z5560 u103 103),Z1940,Z1940⟩,⟨(R u84 Z2664 84),Z6815,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z308,Z3682,Z308,Z308⟩,⟨Z1356,(R Z4880 u103 103),Z1356,Z1356⟩,⟨(R Z2077 u103 103),Z5735,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R u63 Z2807 63),Z7031,(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R u76 Z541 76),Z3885,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u93 Z1493 93),(R (R Z5134 u14 14) u78 78),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2319 109),Z6096,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2978,(R (R Z7313 u44 44) u108 108),Z2978,Z2978⟩⟩,⟨⟨Z908,(R (R Z4179 u14 14) u78 78),Z908,Z908⟩,⟨Z1736,Z5238,Z1736,Z1736⟩,⟨(R u113 Z2511 113),(R (R Z6506 u44 44) u108 108),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3104 u108 108),(R Z7696 u64 64),(R Z3104 u108 108),(R Z3104 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3496,(R Z7851 u64 64),(R u65 Z125 65)⟩,⟨Z1200,(R Z4776 u103 103),Z1200,Z1200⟩,⟨Z1971,Z5612,Z1971,Z1971⟩,⟨(R u113 Z2713 113),Z6859,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z357,Z3760,Z357,Z357⟩,⟨Z1406,(R (R Z5066 u14 14) u78 78),Z1406,Z1406⟩,⟨Z2144,Z5803,Z2144,Z2144⟩,⟨(R (R Z2865 u24 24) u64 64),Z7086,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4020 u103 103),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 Z1531 93),(R (R Z5152 u14 14) u78 78),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2356 109),Z6164,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z2997,Z7362,Z2997,Z2997⟩⟩,⟨⟨(R u84 Z970 84),Z4326,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1770,(R Z5277 u103 103),Z1770,Z1770⟩,⟨(R u49 Z2529 49),Z6584,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3208,(R Z7722 u64 64),Z3208,Z3208⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3314 u127 127),(R Z7762 u64 64),(R u65 Z22 65)⟩,⟨(R u84 Z1039 84),(R Z4522 u103 103),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1834,Z5441,Z1834,Z1834⟩,⟨(R u49 Z2587 49),Z6656,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u84 (R u76 Z184 76) 84),Z3581,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨(R u29 Z1260 29),Z4824,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2034,Z5660,Z2034,Z2034⟩,⟨Z2764,Z6898,Z2764,Z2764⟩⟩,⟨⟨(R u88 (R u80 Z399 80) 88),Z3823,(R u88 (R u80 Z399 80) 88),(R u88 (R u80 Z399 80) 88)⟩,⟨Z1446,(R (R Z5103 u14 14) u78 78),Z1446,Z1446⟩,⟨Z2205,Z5958,Z2205,Z2205⟩,⟨(R u49 Z2895 49),(R (R Z7145 u44 44) u108 108),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u80 Z755 80),(R (R Z4147 u14 14) u78 78),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R Z1604 u127 127),(R (R Z5175 u14 14) u78 78),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u109 Z2421 109),Z6288,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R Z3046 u127 127),(R Z7530 u64 64),(R Z3046 u127 127),(R Z3046 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3352,(R (R Z7798 u44 44) u108 108),(R u1 Z41 1)⟩,⟨(R Z1116 u24 24),(R Z4628 u103 103),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R Z1870 u108 108),Z5535,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2628,Z6743,Z2628,Z2628⟩⟩,⟨⟨Z260,Z3641,Z260,Z260⟩,⟨Z1327,Z4855,Z1327,Z1327⟩,⟨Z2050,(R Z5717 u103 103),Z2050,Z2050⟩,⟨Z2783,Z7011,Z2783,Z2783⟩⟩,⟨⟨(R u76 Z499 76),Z3873,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u29 Z1475 29),(R (R Z5120 u14 14) u78 78),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2297 45),(R Z6026 u64 64),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2961,(R (R Z7250 u44 44) u108 108),Z2961,Z2961⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4164 u14 14) u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5219,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2490 49),Z6416,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3083,(R Z7604 u64 64),Z3083,Z3083⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3430,(R (R Z7825 u44 44) u108 108),(R u1 Z89 1)⟩,⟨Z1161,(R (R Z4758 u14 14) u78 78),Z1161,Z1161⟩,⟨Z1950,(R Z5564 u103 103),Z1950,Z1950⟩,⟨(R u84 Z2669 84),(R Z6838 u64 64),(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨Z317,Z3708,Z317,Z317⟩,⟨Z1360,Z4887,Z1360,Z1360⟩,⟨(R Z2081 u103 103),Z5757,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R (R Z2834 u103 103) u127 127),Z7054,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R u76 Z545 76),(R (R Z3979 u14 14) u78 78),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u93 Z1497 93),(R (R Z5139 u14 14) u78 78),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2323 109),Z6108,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z2984,Z7324,Z2984,Z2984⟩⟩,⟨⟨(R u84 Z924 84),(R (R Z4184 u14 14) u78 78),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1751,Z5245,Z1751,Z1751⟩,⟨(R u113 Z2515 113),Z6528,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3158,Z7706,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3503,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 (R u84 Z1232 84) 88),Z4799,(R u88 (R u84 Z1232 84) 88),(R u88 (R u84 Z1232 84) 88)⟩,⟨Z1975,Z5620,Z1975,Z1975⟩,⟨Z2731,(R (R Z6864 u44 44) u108 108),Z2731,Z2731⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3764,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1410,(R (R Z5070 u14 14) u78 78),Z1410,Z1410⟩,⟨(R Z2158 u44 44),(R Z5820 u103 103),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2872,Z7098,Z2872,Z2872⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4044,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨Z1553,(R (R (R Z5157 u14 14) u78 78) u103 103),Z1553,Z1553⟩,⟨(R u109 Z2361 109),Z6180,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u63 Z3004 63),Z7366,(R u63 Z3004 63),(R u63 Z3004 63)⟩⟩,⟨⟨Z988,Z4381,Z988,Z988⟩,⟨Z1800,Z5282,Z1800,Z1800⟩,⟨(R u113 Z2549 113),(R (R Z6602 u44 44) u108 108),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7732 u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3319,Z7771,(R u65 Z26 65)⟩,⟨(R u93 Z1070 93),Z4556,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1848,Z5475,Z1848,Z1848⟩,⟨(R u49 Z2591 49),Z6680,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3591,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1287 93),Z4831,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2038,Z5670,Z2038,Z2038⟩,⟨Z2771,(R Z6931 u64 64),Z2771,Z2771⟩⟩,⟨⟨(R u65 Z441 65),Z3829,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u76 Z1451 76),(R (R (R Z5107 u14 14) u78 78) u103 103),(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨Z2229,Z5980,Z2229,Z2229⟩,⟨(R u113 Z2927 113),(R Z7151 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z776,(R (R Z4152 u14 14) u78 78),Z776,Z776⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5180 u14 14) u78 78),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z6352,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨(R Z3050 u127 127),(R (R Z7546 u44 44) u108 108),(R Z3050 u127 127),(R Z3050 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3385,(R (R (R Z7802 u44 44) u64 64) u108 108),(R u1 Z45 1)⟩,⟨(R Z1121 u24 24),(R Z4644 u103 103),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1894,Z5539,Z1894,Z1894⟩,⟨(R Z2652 u20 20),Z6770,(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨(R Z294 u78 78),Z3663,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1342,Z4861,Z1342,Z1342⟩,⟨Z2069,Z5722,Z2069,Z2069⟩,⟨Z2787,(R (R Z7016 u44 44) u108 108),Z2787,Z2787⟩⟩,⟨⟨Z512,Z3877,Z512,Z512⟩,⟨(R u93 Z1485 93),(R (R Z5124 u14 14) u78 78),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2306 45),Z6040,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2968,(R Z7271 u64 64),Z2968,Z2968⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4168 u14 14) u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5224,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2496 49),Z6432,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3091,(R (R Z7612 u44 44) u108 108),Z3091,Z3091⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3464,(R (R Z7830 u44 44) u108 108),(R u1 Z99 1)⟩,⟨(R Z1172 u24 24),(R (R Z4762 u14 14) u78 78),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1957,Z5588,Z1957,Z1957⟩,⟨(R u84 Z2673 84),Z6845,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z343,Z3722,Z343,Z343⟩,⟨Z1369,(R (R Z5058 u14 14) u78 78),Z1369,Z1369⟩,⟨(R u109 Z2110 109),(R Z5789 u103 103),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R (R Z2839 u103 103) u127 127),Z7059,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z550,Z3990,Z550,Z550⟩,⟨(R u29 Z1501 29),(R (R Z5143 u14 14) u78 78),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2328 109),Z6128,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z2988,(R (R Z7346 u44 44) u108 108),Z2988,Z2988⟩⟩,⟨⟨Z936,Z4220,Z936,Z936⟩,⟨Z1755,Z5256,Z1755,Z1755⟩,⟨(R u113 Z2519 113),(R (R Z6544 u44 44) u108 108),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R Z3183 u61 61),(R Z7711 u64 64),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩⟩,⟨⟨⟨Z154,Z3527,Z154,Z154⟩,⟨(R u88 Z1237 88),Z4809,(R u88 Z1237 88),(R u88 Z1237 88)⟩,⟨Z1987,(R Z5627 u103 103),Z1987,Z1987⟩,⟨Z2747,(R (R (R Z6868 u44 44) u64 64) u108 108),Z2747,Z2747⟩⟩,⟨⟨(R u80 Z381 80),Z3773,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1414,(R (R Z5090 u14 14) u78 78),Z1414,Z1414⟩,⟨Z2172,(R Z5835 u103 103),Z2172,Z2172⟩,⟨Z2877,Z7119,Z2877,Z2877⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4130 u14 14) u78 78),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R (R Z5161 u14 14) u78 78),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u45 Z2383 45),Z6224,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u63 Z3011 63),(R Z7376 u64 64),(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨(R u88 (R u84 Z1020 84) 88),Z4407,(R u88 (R u84 Z1020 84) 88),(R u88 (R u84 Z1020 84) 88)⟩,⟨(R Z1814 u103 103),(R Z5287 u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2553 113),Z6616,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3301,(R (R Z7741 u44 44) u108 108),Z3301,Z3301⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3306,(R (R Z7749 u44 44) u108 108),(R u1 Z9 1)⟩,⟨(R u88 (R u84 Z1027 84) 88),Z4455,(R u88 (R u84 Z1027 84) 88),(R u88 (R u84 Z1027 84) 88)⟩,⟨Z1821,Z5296,Z1821,Z1821⟩,⟨(R u113 Z2558 113),(R (R Z6636 u44 44) u108 108),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R (R Z166 u12 12) u20 20),Z3538,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R u88 Z1243 88),Z4815,(R u88 Z1243 88),(R u88 Z1243 88)⟩,⟨Z1999,Z5645,Z1999,Z1999⟩,⟨Z2752,(R Z6877 u64 64),Z2752,Z2752⟩⟩,⟨⟨(R u88 Z389 88),Z3797,(R u88 Z389 88),(R u88 Z389 88)⟩,⟨(R (R Z1438 u12 12) u20 20),(R (R Z5095 u14 14) u78 78),(R (R Z1438 u12 12) u20 20),(R (R Z1438 u12 12) u20 20)⟩,⟨(R Z2184 u108 108),Z5853,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u88 Z2882 88),Z7128,(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4138 u14 14) u78 78),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R (R (R Z5167 u14 14) u78 78) u103 103),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6256,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3028,(R (R (R Z7382 u44 44) u64 64) u108 108),Z3028,Z3028⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3328,(R (R Z7779 u44 44) u108 108),(R u65 Z34 65)⟩,⟨(R u93 Z1088 93),Z4580,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1857,Z5521,Z1857,Z1857⟩,⟨(R u113 Z2612 113),(R Z6706 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3616,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1307,(R Z4841 u103 103),Z1307,Z1307⟩,⟨Z2043,(R Z5682 u103 103),Z2043,Z2043⟩,⟨Z2776,(R (R Z6985 u44 44) u108 108),Z2776,Z2776⟩⟩,⟨⟨Z469,Z3849,Z469,Z469⟩,⟨(R u76 Z1458 76),(R (R Z5112 u14 14) u78 78),(R u76 Z1458 76),(R u76 Z1458 76)⟩,⟨Z2235,(R (R Z6001 u44 44) u108 108),Z2235,Z2235⟩,⟨Z2942,(R (R Z7156 u44 44) u108 108),Z2942,Z2942⟩⟩,⟨⟨(R u80 Z813 80),(R (R (R Z4157 u14 14) u78 78) u103 103),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u88 (R u80 Z1646 80) 88),(R (R Z5187 u14 14) u78 78),(R u88 (R u80 Z1646 80) 88),(R u88 (R u80 Z1646 80) 88)⟩,⟨(R u80 Z2470 80),Z6384,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3061,(R (R (R Z7551 u44 44) u64 64) u108 108),Z3061,Z3061⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3401,(R Z7816 u64 64),(R u65 Z67 65)⟩,⟨(R u88 Z1133 88),Z4711,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1924,Z5555,Z1924,Z1924⟩,⟨(R u84 Z2661 84),(R Z6805 u64 64),(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨Z300,Z3677,Z300,Z300⟩,⟨Z1353,Z4873,Z1353,Z1353⟩,⟨Z2074,(R Z5728 u103 103),Z2074,Z2074⟩,⟨(R u63 Z2801 63),(R Z7026 u64 64),(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨(R Z536 u12 12),Z3882,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1490 93),(R (R (R Z5130 u14 14) u78 78) u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2316 109),Z6080,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2973,(R (R (R Z7277 u44 44) u64 64) u108 108),Z2973,Z2973⟩⟩,⟨⟨(R Z904 u20 20),(R (R Z4175 u14 14) u78 78),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1729,Z5231,Z1729,Z1729⟩,⟨(R u113 Z2508 113),(R Z6448 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3101 u108 108),(R Z7629 u64 64),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3491,(R Z7841 u64 64),(R u1 Z104 1)⟩,⟨(R u88 Z1182 88),Z4771,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1967,Z5601,Z1967,Z1967⟩,⟨(R u49 Z2693 49),(R (R Z6856 u44 44) u108 108),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R Z351 u103 103),Z3756,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1383,(R (R Z5063 u14 14) u78 78),Z1383,Z1383⟩,⟨(R u109 Z2128 109),Z5798,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2852,Z7064,Z2852,Z2852⟩⟩,⟨⟨Z558,Z4008,Z558,Z558⟩,⟨(R u29 Z1509 29),(R (R (R Z5149 u14 14) u78 78) u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2334 45),Z6148,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z2994,Z7356,Z2994,Z2994⟩⟩,⟨⟨(R u84 Z967 84),Z4244,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1762,Z5264,Z1762,Z1762⟩,⟨(R u49 Z2525 49),(R (R Z6574 u44 44) u108 108),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3205,(R (R (R Z7717 u44 44) u64 64) u108 108),Z3205,Z3205⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3311 u127 127),(R (R (R Z7753 u44 44) u64 64) u108 108),(R u65 Z19 65)⟩,⟨(R u88 (R u84 Z1033 84) 88),Z4494,(R u88 (R u84 Z1033 84) 88),(R u88 (R u84 Z1033 84) 88)⟩,⟨Z1828,Z5310,Z1828,Z1828⟩,⟨(R u49 Z2578 49),(R (R Z6648 u44 44) u108 108),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u84 Z177 84),Z3564,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u88 Z1251 88),Z4819,(R u88 Z1251 88),(R u88 Z1251 88)⟩,⟨Z2031,Z5654,Z2031,Z2031⟩,⟨Z2760,(R (R Z6894 u44 44) u108 108),Z2760,Z2760⟩⟩,⟨⟨(R u88 (R u80 Z396 80) 88),Z3813,(R u88 (R u80 Z396 80) 88),(R u88 (R u80 Z396 80) 88)⟩,⟨(R u76 Z1442 76),(R (R Z5099 u14 14) u78 78),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R Z2188 u108 108),Z5938,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u88 Z2886 88),Z7139,(R u88 Z2886 88),(R u88 Z2886 88)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4143 u14 14) u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1590 93),(R (R Z5172 u14 14) u78 78),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6272,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3035,(R (R Z7515 u44 44) u108 108),Z3035,Z3035⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3339,(R Z7793 u64 64),(R u1 Z38 1)⟩,⟨Z1112,Z4602,Z1112,Z1112⟩,⟨(R Z1866 u108 108),Z5532,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u113 Z2616 113),Z6726,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z244,Z3620,Z244,Z244⟩,⟨Z1322,Z4850,Z1322,Z1322⟩,⟨Z2047,(R Z5709 u103 103),Z2047,Z2047⟩,⟨Z2780,(R Z7000 u64 64),Z2780,Z2780⟩⟩,⟨⟨(R u76 Z488 76),Z3861,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u29 Z1471 29),(R (R Z5117 u14 14) u78 78),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R Z2239 u108 108),Z6012,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z2953,(R Z7169 u64 64),Z2953,Z2953⟩⟩,⟨⟨(R u80 (R Z827 u78 78) 80),(R (R Z4161 u14 14) u78 78),(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨(R u88 (R u80 Z1652 80) 88),Z5213,(R u88 (R u80 Z1652 80) 88),(R u88 (R u80 Z1652 80) 88)⟩,⟨(R u80 Z2477 80),(R Z6398 u64 64),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3079,Z7592,Z3079,Z3079⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3424,(R (R Z7820 u44 44) u108 108),(R u65 Z71 65)⟩,⟨Z1138,(R (R Z4755 u14 14) u78 78),Z1138,Z1138⟩,⟨Z1943,(R Z5561 u103 103),Z1943,Z1943⟩,⟨Z2665,Z6830,Z2665,Z2665⟩⟩,⟨⟨Z309,Z3684,Z309,Z309⟩,⟨Z1357,(R Z4881 u103 103),Z1357,Z1357⟩,⟨(R Z2078 u103 103),Z5736,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨Z2810,(R Z7033 u64 64),Z2810,Z2810⟩⟩,⟨⟨(R u76 Z542 76),Z3886,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u93 Z1494 93),(R (R Z5135 u14 14) u78 78),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2320 109),(R Z6098 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z2979,Z7315,Z2979,Z2979⟩⟩,⟨⟨(R u84 Z920 84),(R (R Z4180 u14 14) u78 78),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1737,Z5240,Z1737,Z1737⟩,⟨(R u113 Z2512 113),(R (R Z6508 u44 44) u108 108),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7698 u44 44) u108 108),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3498,(R Z7852 u64 64),(R u65 Z126 65)⟩,⟨(R u88 (R u84 Z1228 84) 88),Z4777,(R u88 (R u84 Z1228 84) 88),(R u88 (R u84 Z1228 84) 88)⟩,⟨Z1972,Z5613,Z1972,Z1972⟩,⟨(R u113 Z2714 113),Z6860,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z360,Z3761,Z360,Z360⟩,⟨Z1407,(R (R Z5067 u14 14) u78 78),Z1407,Z1407⟩,⟨Z2153,Z5811,Z2153,Z2153⟩,⟨(R (R Z2866 u24 24) u64 64),(R (R Z7088 u44 44) u108 108),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4030,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u93 Z1533 93),(R (R Z5153 u14 14) u78 78),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2357 109),(R Z6166 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z2998,(R (R Z7363 u44 44) u108 108),Z2998,Z2998⟩⟩,⟨⟨(R u84 Z971 84),(R Z4340 u103 103),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1788,Z5278,Z1788,Z1788⟩,⟨(R u49 Z2530 49),Z6588,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3209,Z7723,Z3209,Z3209⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3315 u127 127),(R Z7767 u64 64),(R u65 Z23 65)⟩,⟨(R u29 Z1044 29),Z4534,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1837,Z5451,Z1837,Z1837⟩,⟨(R u49 Z2588 49),Z6660,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u76 Z185 76),Z3582,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u29 Z1261 29),Z4827,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2035,Z5667,Z2035,Z2035⟩,⟨Z2768,(R Z6900 u64 64),Z2768,Z2768⟩⟩,⟨⟨(R u1 Z408 1),Z3825,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u84 (R u76 Z1447 76) 84),(R (R Z5104 u14 14) u78 78),(R u84 (R u76 Z1447 76) 84),(R u84 (R u76 Z1447 76) 84)⟩,⟨Z2209,Z5960,Z2209,Z2209⟩,⟨(R u49 Z2901 49),Z7147,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u80 Z757 80),(R (R Z4148 u14 14) u78 78),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1606,(R (R Z5176 u14 14) u78 78),Z1606,Z1606⟩,⟨(R (R Z2433 u103 103) u127 127),(R Z6290 u64 64),(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,⟨(R Z3047 u127 127),(R (R Z7532 u44 44) u108 108),(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3355,(R (R Z7799 u44 44) u108 108),(R u1 Z42 1)⟩,⟨(R Z1117 u24 24),(R Z4630 u103 103),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1871,Z5536,Z1871,Z1871⟩,⟨Z2645,Z6745,Z2645,Z2645⟩⟩,⟨⟨Z263,Z3642,Z263,Z263⟩,⟨Z1329,Z4856,Z1329,Z1329⟩,⟨Z2051,Z5718,Z2051,Z2051⟩,⟨Z2784,Z7012,Z2784,Z2784⟩⟩,⟨⟨(R u76 Z500 76),Z3874,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u29 Z1477 29),(R (R Z5121 u14 14) u78 78),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2298 45),(R Z6028 u64 64),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2962,(R (R Z7258 u44 44) u108 108),Z2962,Z2962⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4165 u14 14) u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5220,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2491 49),Z6420,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3085,(R (R Z7605 u44 44) u108 108),Z3085,Z3085⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3460,(R (R (R Z7826 u44 44) u64 64) u108 108),(R u1 Z90 1)⟩,⟨Z1166,(R (R Z4759 u14 14) u78 78),Z1166,Z1166⟩,⟨Z1951,Z5569,Z1951,Z1951⟩,⟨(R u84 Z2670 84),Z6840,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z320,Z3716,Z320,Z320⟩,⟨Z1362,Z4890,Z1362,Z1362⟩,⟨Z2082,(R Z5763 u103 103),Z2082,Z2082⟩,⟨(R Z2835 u127 127),Z7055,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R u76 Z546 76),(R (R Z3980 u14 14) u78 78),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u93 Z1498 93),(R (R (R Z5140 u14 14) u78 78) u103 103),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2324 109),Z6116,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z2985,(R (R Z7325 u44 44) u108 108),Z2985,Z2985⟩⟩,⟨⟨Z926,Z4198,Z926,Z926⟩,⟨Z1752,Z5249,Z1752,Z1752⟩,⟨(R u113 Z2516 113),(R Z6532 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R (R Z3180 u61 61) u64 64),Z7707,(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3505,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 (R u84 Z1233 84) 88),Z4800,(R u88 (R u84 Z1233 84) 88),(R u88 (R u84 Z1233 84) 88)⟩,⟨Z1976,Z5621,Z1976,Z1976⟩,⟨Z2734,(R (R Z6865 u44 44) u108 108),Z2734,Z2734⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3765,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1411,(R (R Z5071 u14 14) u78 78),Z1411,Z1411⟩,⟨(R Z2159 u44 44),(R Z5821 u103 103),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2874,Z7099,Z2874,Z2874⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R (R Z4122 u14 14) u78 78),(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨(R u29 Z1554 29),(R (R Z5158 u14 14) u78 78),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2363 109),Z6182,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u63 Z3005 63),Z7368,(R u63 Z3005 63),(R u63 Z3005 63)⟩⟩,⟨⟨(R u88 (R u84 Z1016 84) 88),(R Z4390 u103 103),(R u88 (R u84 Z1016 84) 88),(R u88 (R u84 Z1016 84) 88)⟩,⟨Z1811,Z5283,Z1811,Z1811⟩,⟨(R u113 Z2550 113),(R (R Z6604 u44 44) u108 108),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z7734 u44 44) u108 108),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3320,Z7773,(R u65 Z27 65)⟩,⟨(R u93 Z1076 93),(R Z4559 u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1850,(R Z5482 u103 103),Z1850,Z1850⟩,⟨(R u113 Z2602 113),(R Z6688 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3595,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u93 Z1292 93),Z4834,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2039,Z5673,Z2039,Z2039⟩,⟨Z2772,Z6956,Z2772,Z2772⟩⟩,⟨⟨(R u65 Z446 65),Z3830,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u84 (R u76 Z1453 76) 84),(R (R Z5108 u14 14) u78 78),(R u84 (R u76 Z1453 76) 84),(R u84 (R u76 Z1453 76) 84)⟩,⟨Z2230,Z5992,Z2230,Z2230⟩,⟨(R u113 Z2928 113),(R (R Z7152 u44 44) u108 108),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),(R (R Z4153 u14 14) u78 78),(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z5181 u14 14) u78 78),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6360,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R Z3051 u127 127),(R (R Z7547 u44 44) u108 108),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3390,Z7805,(R u65 Z62 65)⟩,⟨(R u88 Z1122 88),Z4660,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R u109 Z1905 109),Z5542,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2653 u20 20),(R (R Z6772 u44 44) u108 108),(R Z2653 u20 20),(R Z2653 u20 20)⟩⟩,⟨⟨(R Z295 u78 78),Z3665,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1343,Z4864,Z1343,Z1343⟩,⟨Z2070,Z5723,Z2070,Z2070⟩,⟨(R u63 Z2789 63),(R (R Z7017 u44 44) u108 108),(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨Z525,Z3878,Z525,Z525⟩,⟨(R u93 Z1486 93),(R (R Z5125 u14 14) u78 78),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6048,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z2969,(R (R Z7272 u44 44) u108 108),Z2969,Z2969⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4170 u14 14) u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5225,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2502 49),Z6436,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3093,(R (R Z7613 u44 44) u108 108),Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3465,(R (R (R Z7831 u44 44) u64 64) u108 108),(R u1 Z100 1)⟩,⟨(R Z1173 u24 24),(R (R Z4763 u14 14) u78 78),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1961,Z5589,Z1961,Z1961⟩,⟨(R u84 Z2674 84),(R Z6847 u64 64),(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨Z347,Z3733,Z347,Z347⟩,⟨Z1370,(R (R Z5059 u14 14) u78 78),Z1370,Z1370⟩,⟨(R u109 Z2115 109),(R Z5790 u103 103),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2840,Z7060,Z2840,Z2840⟩⟩,⟨⟨Z551,Z3992,Z551,Z551⟩,⟨(R u29 Z1502 29),(R (R Z5144 u14 14) u78 78),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2329,Z6136,Z2329,Z2329⟩,⟨Z2989,(R Z7352 u64 64),Z2989,Z2989⟩⟩,⟨⟨(R Z957 u20 20),(R Z4222 u103 103),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1756,Z5259,Z1756,Z1756⟩,⟨(R u113 Z2521 113),Z6548,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3195,(R (R Z7712 u44 44) u108 108),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3528,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u88 (R u84 Z1238 84) 88),Z4810,(R u88 (R u84 Z1238 84) 88),(R u88 (R u84 Z1238 84) 88)⟩,⟨Z1989,(R Z5629 u103 103),Z1989,Z1989⟩,⟨Z2748,Z6869,Z2748,Z2748⟩⟩,⟨⟨(R u88 Z382 88),Z3774,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1417,(R (R Z5091 u14 14) u78 78),Z1417,Z1417⟩,⟨Z2179,Z5844,Z2179,Z2179⟩,⟨Z2878,Z7120,Z2878,Z2878⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4131 u14 14) u78 78),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1564 29),(R (R Z5162 u14 14) u78 78),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2384 45),Z6228,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R u63 Z3012 63),(R (R Z7377 u44 44) u108 108),(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨(R u88 (R u84 Z1021 84) 88),Z4409,(R u88 (R u84 Z1021 84) 88),(R u88 (R u84 Z1021 84) 88)⟩,⟨Z1815,(R Z5288 u103 103),Z1815,Z1815⟩,⟨(R u113 Z2554 113),(R Z6628 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3302,Z7743,Z3302,Z3302⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3307,(R (R Z7750 u44 44) u108 108),(R u1 Z10 1)⟩,⟨(R u88 (R u84 Z1028 84) 88),Z4462,(R u88 (R u84 Z1028 84) 88),(R u88 (R u84 Z1028 84) 88)⟩,⟨Z1822,Z5301,Z1822,Z1822⟩,⟨Z2575,(R (R Z6640 u44 44) u108 108),Z2575,Z2575⟩⟩,⟨⟨(R (R Z167 u12 12) u20 20),Z3540,(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨(R u88 (R u84 Z1244 84) 88),Z4816,(R u88 (R u84 Z1244 84) 88),(R u88 (R u84 Z1244 84) 88)⟩,⟨Z2001,Z5647,Z2001,Z2001⟩,⟨Z2754,(R Z6880 u64 64),Z2754,Z2754⟩⟩,⟨⟨(R u88 (R u80 Z393 80) 88),Z3799,(R u88 (R u80 Z393 80) 88),(R u88 (R u80 Z393 80) 88)⟩,⟨(R (R Z1439 u12 12) u20 20),(R (R Z5096 u14 14) u78 78),(R (R Z1439 u12 12) u20 20),(R (R Z1439 u12 12) u20 20)⟩,⟨(R Z2185 u108 108),Z5866,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2883,(R (R Z7130 u44 44) u108 108),Z2883,Z2883⟩⟩,⟨⟨Z724,(R (R Z4139 u14 14) u78 78),Z724,Z724⟩,⟨(R u63 (R u29 Z1569 29) 63),(R (R (R Z5168 u14 14) u78 78) u103 103),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u45 Z2395 45),Z6260,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3029,Z7389,Z3029,Z3029⟩⟩⟩,⟨⟨⟨Z35,Z3331,(R (R Z7780 u44 44) u108 108),Z35⟩,⟨Z1091,Z4583,Z1091,Z1091⟩,⟨Z1860,Z5522,Z1860,Z1860⟩,⟨(R u113 Z2613 113),(R Z6712 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3617,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1315,Z4842,Z1315,Z1315⟩,⟨Z2044,(R Z5683 u103 103),Z2044,Z2044⟩,⟨Z2777,Z6986,Z2777,Z2777⟩⟩,⟨⟨Z479,Z3854,Z479,Z479⟩,⟨(R u84 (R u76 Z1459 76) 84),(R (R Z5113 u14 14) u78 78),(R u84 (R u76 Z1459 76) 84),(R u84 (R u76 Z1459 76) 84)⟩,⟨(R Z2236 u108 108),(R (R Z6002 u44 44) u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2946,(R (R (R Z7157 u44 44) u64 64) u108 108),Z2946,Z2946⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),(R (R (R Z4158 u14 14) u78 78) u103 103),(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨(R u88 (R u80 Z1649 80) 88),(R (R Z5188 u14 14) u78 78),(R u88 (R u80 Z1649 80) 88),(R u88 (R u80 Z1649 80) 88)⟩,⟨(R u80 Z2471 80),Z6388,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3067,Z7554,Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3413,(R Z7817 u64 64),(R u65 Z68 65)⟩,⟨(R u88 Z1134 88),(R (R Z4751 u14 14) u78 78),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1936,Z5556,Z1936,Z1936⟩,⟨Z2662,Z6809,Z2662,Z2662⟩⟩,⟨⟨Z302,Z3679,Z302,Z302⟩,⟨Z1354,Z4874,Z1354,Z1354⟩,⟨Z2075,(R Z5729 u103 103),Z2075,Z2075⟩,⟨(R u63 Z2802 63),Z7028,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R Z537 u12 12),Z3883,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u93 Z1491 93),(R (R Z5131 u14 14) u78 78),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2317 109),Z6084,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z2975,(R Z7291 u64 64),Z2975,Z2975⟩⟩,⟨⟨(R Z906 u20 20),(R (R Z4176 u14 14) u78 78),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1730,Z5232,Z1730,Z1730⟩,⟨(R u113 Z2509 113),Z6500,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3102 u108 108),(R Z7631 u64 64),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3493,(R Z7842 u64 64),(R u65 Z115 65)⟩,⟨(R u88 Z1183 88),Z4772,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z1968,Z5605,Z1968,Z1968⟩,⟨(R u49 Z2694 49),Z6857,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z353,Z3758,Z353,Z353⟩,⟨Z1401,(R (R Z5064 u14 14) u78 78),Z1401,Z1401⟩,⟨Z2133,Z5800,Z2133,Z2133⟩,⟨(R Z2861 u64 64),Z7066,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z564,Z4012,Z564,Z564⟩,⟨(R u93 Z1527 93),(R (R Z5150 u14 14) u78 78),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2335 45),Z6154,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z2995,Z7357,Z2995,Z2995⟩⟩,⟨⟨(R u84 Z968 84),Z4248,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1763,Z5265,Z1763,Z1763⟩,⟨(R u49 Z2526 49),(R (R Z6576 u44 44) u108 108),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3206,Z7718,Z3206,Z3206⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3312 u127 127),Z7754,(R u65 Z20 65)⟩,⟨(R u88 (R u84 Z1034 84) 88),Z4499,(R u88 (R u84 Z1034 84) 88),(R u88 (R u84 Z1034 84) 88)⟩,⟨Z1830,Z5432,Z1830,Z1830⟩,⟨(R u49 Z2579 49),(R (R (R Z6650 u44 44) u64 64) u108 108),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u84 (R u76 Z181 76) 84),Z3566,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨Z1254,Z4822,Z1254,Z1254⟩,⟨Z2032,(R Z5655 u103 103),Z2032,Z2032⟩,⟨Z2762,Z6895,Z2762,Z2762⟩⟩,⟨⟨(R u80 Z397 80),Z3820,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨Z1443,(R (R Z5100 u14 14) u78 78),Z1443,Z1443⟩,⟨Z2189,Z5954,Z2189,Z2189⟩,⟨Z2887,Z7140,Z2887,Z2887⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4144 u14 14) u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1591 93),(R (R Z5173 u14 14) u78 78),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2409 109),Z6280,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3041,(R Z7521 u64 64),Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3341,(R Z7795 u64 64),(R u1 Z39 1)⟩,⟨Z1113,Z4605,Z1113,Z1113⟩,⟨(R Z1868 u108 108),Z5533,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u113 Z2617 113),Z6734,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z247,Z3633,Z247,Z247⟩,⟨Z1323,(R Z4851 u103 103),Z1323,Z1323⟩,⟨Z2048,Z5712,Z2048,Z2048⟩,⟨Z2781,(R (R Z7002 u44 44) u108 108),Z2781,Z2781⟩⟩,⟨⟨(R u76 Z489 76),Z3866,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u29 Z1473 29),(R (R Z5118 u14 14) u78 78),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R Z2240 u108 108),Z6016,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z2958,Z7240,Z2958,Z2958⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4162 u14 14) u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1659,Z5216,Z1659,Z1659⟩,⟨(R u80 Z2481 80),(R Z6400 u64 64),(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3080,Z7597,Z3080,Z3080⟩⟩⟩,⟨⟨⟨Z87,Z3427,(R (R Z7821 u44 44) u108 108),Z87⟩,⟨Z1146,(R (R Z4756 u14 14) u78 78),Z1146,Z1146⟩,⟨Z1947,(R Z5562 u103 103),Z1947,Z1947⟩,⟨(R u84 Z2667 84),Z6831,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨Z310,Z3688,Z310,Z310⟩,⟨Z1358,Z4885,Z1358,Z1358⟩,⟨(R Z2079 u103 103),Z5747,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨Z2817,(R Z7035 u64 64),Z2817,Z2817⟩⟩,⟨⟨(R u76 Z543 76),(R Z3942 u103 103),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u93 Z1495 93),(R (R Z5136 u14 14) u78 78),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2321 109),(R Z6100 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z2982,Z7316,Z2982,Z2982⟩⟩,⟨⟨(R u84 Z922 84),(R (R Z4182 u14 14) u78 78),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1749,Z5243,Z1749,Z1749⟩,⟨(R u113 Z2513 113),Z6520,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7704 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3500,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 Z1229 88),Z4781,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1973,Z5614,Z1973,Z1973⟩,⟨(R u113 Z2719 113),(R Z6862 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z366,Z3762,Z366,Z366⟩,⟨Z1408,(R (R Z5068 u14 14) u78 78),Z1408,Z1408⟩,⟨Z2156,Z5812,Z2156,Z2156⟩,⟨(R u88 Z2870 88),Z7096,(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),Z4032,(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u93 Z1535 93),(R (R Z5154 u14 14) u78 78),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2358 109),(R Z6168 u64 64),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z2999,Z7364,Z2999,Z2999⟩⟩,⟨⟨Z979,Z4362,Z979,Z979⟩,⟨Z1789,Z5279,Z1789,Z1789⟩,⟨(R u49 Z2531 49),Z6596,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R u63 Z3229 63),Z7730,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3317,(R Z7768 u64 64),(R u65 Z24 65)⟩,⟨(R u29 Z1057 29),Z4539,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1845,Z5468,Z1845,Z1845⟩,⟨(R u49 Z2589 49),Z6668,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u84 (R u76 Z187 76) 84),Z3585,(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨(R u93 Z1281 93),Z4829,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2036,Z5668,Z2036,Z2036⟩,⟨Z2769,Z6907,Z2769,Z2769⟩⟩,⟨⟨Z429,Z3826,Z429,Z429⟩,⟨(R u84 Z1448 84),(R (R Z5105 u14 14) u78 78),(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R Z2210 u44 44),Z5968,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u49 Z2908 49),Z7148,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u80 Z758 80),(R (R Z4150 u14 14) u78 78),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z5178 u14 14) u78 78),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨Z2435,(R Z6292 u64 64),Z2435,Z2435⟩,⟨(R Z3048 u127 127),(R Z7538 u64 64),(R Z3048 u127 127),(R Z3048 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3357,(R (R Z7800 u44 44) u108 108),(R u1 Z43 1)⟩,⟨(R Z1118 u24 24),(R Z4632 u103 103),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u45 Z1873 45),Z5537,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R Z2650 u20 20),(R (R Z6757 u44 44) u108 108),(R Z2650 u20 20),(R Z2650 u20 20)⟩⟩,⟨⟨Z283,Z3649,Z283,Z283⟩,⟨Z1330,Z4859,Z1330,Z1330⟩,⟨Z2067,Z5719,Z2067,Z2067⟩,⟨Z2785,Z7013,Z2785,Z2785⟩⟩,⟨⟨(R u76 Z501 76),Z3875,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R Z5122 u14 14) u78 78),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2299 45),Z6030,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2964,(R (R Z7265 u44 44) u108 108),Z2964,Z2964⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4166 u14 14) u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5222,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2492 49),(R (R Z6424 u44 44) u108 108),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3087,Z7607,Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3462,(R (R Z7827 u44 44) u108 108),(R u1 Z91 1)⟩,⟨Z1167,(R (R (R Z4760 u14 14) u78 78) u103 103),Z1167,Z1167⟩,⟨Z1953,Z5574,Z1953,Z1953⟩,⟨Z2671,(R (R Z6841 u44 44) u108 108),Z2671,Z2671⟩⟩,⟨⟨Z323,Z3718,Z323,Z323⟩,⟨Z1365,Z4898,Z1365,Z1365⟩,⟨(R u45 Z2084 45),(R Z5764 u103 103),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R Z2837 u103 103) u127 127),Z7057,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨(R u76 Z547 76),Z3982,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u93 Z1499 93),(R (R Z5141 u14 14) u78 78),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2325 109),Z6118,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z2986,(R Z7331 u64 64),Z2986,Z2986⟩⟩,⟨⟨Z927,Z4202,Z927,Z927⟩,⟨Z1753,Z5254,Z1753,Z1753⟩,⟨(R u113 Z2517 113),Z6540,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R (R Z3181 u61 61) u64 64),Z7708,(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨Z141,Z3506,Z141,Z141⟩,⟨(R u88 (R u84 Z1234 84) 88),Z4804,(R u88 (R u84 Z1234 84) 88),(R u88 (R u84 Z1234 84) 88)⟩,⟨Z1983,Z5622,Z1983,Z1983⟩,⟨Z2742,(R (R Z6866 u44 44) u108 108),Z2742,Z2742⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3767,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1412,(R (R Z5088 u14 14) u78 78),Z1412,Z1412⟩,⟨Z2170,(R Z5832 u103 103),Z2170,Z2170⟩,⟨(R u88 Z2875 88),(R (R Z7100 u44 44) u108 108),(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R (R Z4123 u14 14) u78 78),(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u29 Z1555 29),(R (R Z5159 u14 14) u78 78),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R Z2381 u78 78),Z6192,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨(R u63 Z3006 63),(R (R Z7370 u44 44) u108 108),(R u63 Z3006 63),(R u63 Z3006 63)⟩⟩,⟨⟨(R u84 Z1018 84),(R Z4392 u103 103),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R Z1812 u103 103),(R Z5285 u103 103),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2551 113),Z6608,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7738,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3324,(R (R Z7776 u44 44) u108 108),(R u65 Z28 65)⟩,⟨(R u93 Z1077 93),(R Z4560 u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1851,(R Z5484 u103 103),Z1851,Z1851⟩,⟨(R u113 Z2603 113),Z6696,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3613,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u93 Z1293 93),Z4835,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2040,Z5676,Z2040,Z2040⟩,⟨Z2773,(R Z6958 u64 64),Z2773,Z2773⟩⟩,⟨⟨(R u65 Z447 65),Z3832,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u84 Z1454 84),(R (R Z5109 u14 14) u78 78),(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨Z2231,Z5996,Z2231,Z2231⟩,⟨(R u113 Z2933 113),(R (R Z7153 u44 44) u108 108),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R (R Z4154 u14 14) u78 78),(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R Z5183 u14 14) u78 78),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),Z6368,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨Z3052,(R (R Z7548 u44 44) u108 108),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3392,Z7809,(R u65 Z64 65)⟩,⟨(R u88 Z1124 88),Z4680,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R u109 Z1906 109),Z5546,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2654 u20 20),Z6776,(R Z2654 u20 20),(R Z2654 u20 20)⟩⟩,⟨⟨Z296,Z3668,Z296,Z296⟩,⟨Z1350,(R Z4868 u103 103),Z1350,Z1350⟩,⟨Z2071,(R Z5725 u103 103),Z2071,Z2071⟩,⟨(R u63 Z2795 63),(R (R Z7019 u44 44) u108 108),(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨Z529,Z3879,Z529,Z529⟩,⟨(R u93 Z1487 93),(R (R Z5127 u14 14) u78 78),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2313 109),Z6070,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2970,(R (R Z7273 u44 44) u108 108),Z2970,Z2970⟩⟩,⟨⟨Z883,(R (R Z4171 u14 14) u78 78),Z883,Z883⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5227 u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2505 49),Z6440,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3096,(R (R Z7615 u44 44) u108 108),Z3096,Z3096⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3467,(R (R (R Z7832 u44 44) u64 64) u108 108),(R u1 Z101 1)⟩,⟨(R u88 Z1175 88),(R (R Z4764 u14 14) u78 78),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1962,Z5598,Z1962,Z1962⟩,⟨Z2675,(R (R Z6849 u44 44) u108 108),Z2675,Z2675⟩⟩,⟨⟨(R Z348 u103 103),Z3735,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1376,(R (R Z5060 u14 14) u78 78),Z1376,Z1376⟩,⟨(R u109 Z2116 109),(R Z5792 u103 103),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2841,(R (R Z7061 u44 44) u108 108),Z2841,Z2841⟩⟩,⟨⟨Z554,Z3996,Z554,Z554⟩,⟨(R u29 Z1504 29),(R (R Z5145 u14 14) u78 78),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2330 45),Z6138,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z2990,Z7353,Z2990,Z2990⟩⟩,⟨⟨(R Z958 u20 20),(R Z4224 u103 103),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1759,(R Z5260 u103 103),Z1759,Z1759⟩,⟨Z2522,Z6552,Z2522,Z2522⟩,⟨Z3197,(R (R Z7714 u44 44) u108 108),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3531,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u88 (R u84 Z1239 84) 88),Z4811,(R u88 (R u84 Z1239 84) 88),(R u88 (R u84 Z1239 84) 88)⟩,⟨Z1993,(R Z5630 u103 103),Z1993,Z1993⟩,⟨Z2749,(R Z6873 u64 64),Z2749,Z2749⟩⟩,⟨⟨Z386,Z3793,Z386,Z386⟩,⟨Z1420,(R (R Z5092 u14 14) u78 78),Z1420,Z1420⟩,⟨Z2180,Z5845,Z2180,Z2180⟩,⟨(R u88 Z2879 88),(R (R Z7121 u44 44) u108 108),(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z4133 u14 14) u78 78),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1565 29),(R (R Z5163 u14 14) u78 78),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6238,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨(R u63 Z3016 63),(R (R Z7378 u44 44) u108 108),(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩,⟨⟨(R u88 (R u84 Z1022 84) 88),Z4426,(R u88 (R u84 Z1022 84) 88),(R u88 (R u84 Z1022 84) 88)⟩,⟨(R Z1817 u103 103),(R Z5289 u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2555 113),(R (R Z6630 u44 44) u108 108),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3303,Z7745,Z3303,Z3303⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31209 ok31209)
