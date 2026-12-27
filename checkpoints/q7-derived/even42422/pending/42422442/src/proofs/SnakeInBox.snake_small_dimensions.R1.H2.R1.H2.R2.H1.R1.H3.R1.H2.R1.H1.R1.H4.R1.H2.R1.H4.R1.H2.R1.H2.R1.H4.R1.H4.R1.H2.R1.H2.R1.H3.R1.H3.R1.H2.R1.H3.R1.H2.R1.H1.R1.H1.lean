import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s34169 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359007) (lf 8560181044298291658772) (lf 57349)) (node (lf 1417261) (lf 1080971125167358006) (lf 1417261) (lf 1417261)) (node (lf 57729796874309) (lf 8855301941074556616748) (lf 57729796874309) (lf 57729796874309)) (node (lf 1908841) (lf 828753601303609382) (lf 1908841) (lf 1908841))) (node (node (lf 7305658333200028598407) (lf 3375445) (lf 8560181054193896308774) (lf 7305658333200028598407)) (node (lf 16174817457) (lf 12080021532) (lf 16174817457) (lf 16174817457)) (node (lf 44535523156041) (lf 963870381587415094) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129856700463) (lf 1107993270875504708) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 116560313360516) (lf 12080930868) (lf 130857722298476) (lf 116560313360516)) (node (lf 8120639543) (lf 12214452278) (lf 8120639543) (lf 8120639543)) (node (lf 135804116164759) (lf 828747552714588168) (lf 135804116164759) (lf 135804116164759)) (node (lf 139104933028083) (lf 96766150443016) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1400995) (lf 963859941058854942) (lf 1400995) (lf 1400995)) (node (lf 12953575607) (lf 900819985864507420) (lf 12953575607) (lf 12953575607)) (node (lf 15101305041) (lf 1107970730014720014) (lf 15101305041) (lf 15101305041)) (node (lf 2072827) (lf 8707800028486463782924) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1335435) (lf 3326247) (lf 7305658333195195957270) (lf 1335435)) (node (lf 8707655931444491223180) (lf 1135012670153392192) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 936859236700815496) (lf 8855256906177794457646) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 136904835899593) (lf 1098969578946330662) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 42333143932939) (lf 3408225) (lf 130853695766576) (lf 42333143932939)) (node (lf 64324987297813) (lf 109961766567966) (lf 64324987297813) (lf 64324987297813)) (node (lf 132506252353741) (lf 9150503900445091135552) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129856946225) (lf 13959913552) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 118209782210711) (lf 1597518) (lf 118209782210711) (lf 118209782210711)) (node (lf 516157) (lf 112163608428616) (lf 516157) (lf 516157)) (node (lf 12765570287955020955674) (lf 698139315498287116) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 9298276040563618513108) (lf 8707908112678497615880) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 30239724199943) (lf 94568939372588) (lf 30239724199943) (lf 30239724199943)) (node (lf 565315) (lf 1080976068271767580) (lf 565315) (lf 565315)) (node (lf 1990891) (lf 10403086356) (lf 1990891) (lf 1990891)) (node (lf 1024065) (lf 8707538820807587446798) (lf 1024065) (lf 1024065)))) (node (node (node (lf 9463472261) (lf 3424567) (lf 127553416003606) (lf 9463472261)) (node (lf 91277957943849737030778894) (lf 117653516173379) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 59928551661581) (lf 7084369478396991160372) (lf 59928551661581) (lf 59928551661581)) (node (lf 68727060930637) (lf 1062946279485440048) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 9961593105863866925062) (lf 3277173) (lf 8707755023276515573828) (lf 9961593105863866925062)) (node (lf 31339772698647) (lf 116559775957036) (lf 31339772698647) (lf 31339772698647)) (node (lf 8929188018558074372242) (lf 9298122893429356281928) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 111225344864161882050265136) (lf 16375832692) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 237595) (lf 16913031292) (lf 237595) (lf 237595)) (node (lf 1400987) (lf 14362001486) (lf 1400987) (lf 1400987)) (node (lf 1810525) (lf 16845471756) (lf 1810525) (lf 1810525)) (node (lf 136905775440087) (lf 8781316788803793485836) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 11208532105) (lf 900815593925050414) (lf 11208532105) (lf 11208532105)) (node (lf 112713432342661) (lf 9297969747952281223198) (lf 112713432342661) (lf 112713432342661)) (node (lf 15906709733) (lf 1130511268676403222) (lf 15906709733) (lf 15906709733)) (node (lf 3162371) (lf 8707800029585975410702) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1543626759) (lf 3342661) (lf 7305739405685070168100) (lf 1543626759)) (node (lf 62125695688749) (lf 1080987066810892384) (lf 62125695688749) (lf 62125695688749)) (node (lf 130306960629901) (lf 7822338320538517733428) (lf 130306960629901) (lf 130306960629901)) (node (lf 139104396091597) (lf 1071957876786708536) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 14161436819) (lf 3383707) (lf 129755660517446) (lf 14161436819)) (node (lf 100617327796375) (lf 136351119769646) (lf 100617327796375) (lf 100617327796375)) (node (lf 1098999269653364932) (lf 1117009263874179150) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 7986913395) (lf 1130538762373087342) (lf 7986913395) (lf 7986913395))) (node (node (lf 12819095703) (lf 131948912074780) (lf 12819095703) (lf 12819095703)) (node (lf 16980123837) (lf 138553498501216) (lf 16980123837) (lf 16980123837)) (node (lf 16980353229) (lf 792718756098211854) (lf 16980353229) (lf 16980353229)) (node (lf 8121147449) (lf 7231952416195958210572) (lf 8121147449) (lf 8121147449))) (node (node (lf 15637815433) (lf 918841538447507508) (lf 15637815433) (lf 15637815433)) (node (lf 98531217821735768159698950) (lf 8855355976573503766558) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7449927751) (lf 792723704772952100) (lf 7449927751) (lf 7449927751)) (node (lf 3293449) (lf 7674593213570546450452) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 155659) (lf 3490079) (lf 9002947938064399990804) (lf 155659)) (node (lf 59926672416805) (lf 1135014320695902262) (lf 59926672416805) (lf 59926672416805)) (node (lf 12101532530700077006856) (lf 900814488709169196) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 13282160193960349040712) (lf 891803996086911014) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1188989884648439812) (lf 3359063) (lf 129753513033766) (lf 1188989884648439812)) (node (lf 12282405043) (lf 13690830876) (lf 12282405043) (lf 12282405043)) (node (lf 62127843434569) (lf 8855401025763917086774) (lf 62127843434569) (lf 62127843434569)) (node (lf 110620845065368920025317422) (lf 13288824902) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 5838659603) (lf 12886237248) (lf 135256305746036) (lf 5838659603)) (node (lf 8120705081) (lf 131953610063926) (lf 8120705081) (lf 8120705081)) (node (lf 135804116066455) (lf 1130512367248523272) (lf 135804116066455) (lf 135804116066455)) (node (lf 139104664576181) (lf 107761266884616) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10773348927599370608674) (lf 1116979577060089886) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 12819292319) (lf 918839882200645660) (lf 12819292319) (lf 12819292319)) (node (lf 827459) (lf 738675560972320788) (lf 827459) (lf 827459)) (node (lf 8389566573) (lf 130851279847436) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 7158066364012550996100) (lf 3457327) (lf 96767089967126) (lf 7158066364012550996100)) (node (lf 1433647) (lf 918844288233209928) (lf 1433647) (lf 1433647)) (node (lf 1044949476249731208) (lf 864786791201767470) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16175145161) (lf 828759098861748272) (lf 16175145161) (lf 16175145161))) (node (node (lf 9887797121270128132100) (lf 3211625) (lf 7674737348549831868472) (lf 9887797121270128132100)) (node (lf 134702591025331) (lf 117658348077086) (lf 134702591025331) (lf 134702591025331)) (node (lf 131956429430988) (lf 1116998268757852224) (lf 131956429430988) (lf 131956429430988)) (node (lf 7584211025) (lf 1071971070926241872) (lf 7584211025) (lf 7584211025))) (node (node (lf 963870385950048390) (lf 14362001475) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1564861) (lf 123158724870216) (lf 1564861) (lf 1564861)) (node (lf 2056413) (lf 747682759690207244) (lf 2056413) (lf 2056413)) (node (lf 9298262528114529304756) (lf 7674485122781442850828) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 10847144912192639614982) (lf 1080958479508570156) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1614019) (lf 138546787237916) (lf 1614019) (lf 1614019)) (node (lf 1990819) (lf 1130534358286712852) (lf 1990819) (lf 1990819)) (node (lf 925793) (lf 7305649321597894688782) (lf 925793) (lf 925793)))) (node (node (node (lf 10000375941) (lf 3473723) (lf 135249997512726) (lf 10000375941)) (node (lf 131403519221903) (lf 963886874261880899) (lf 131403519221903) (lf 131403519221903)) (node (lf 100344827939107644646129676) (lf 7379562419573154644020) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 110016824881924623630630988) (lf 1098975076504469552) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 96217938911367) (lf 3252619) (lf 9002947964452679057476) (lf 96217938911367)) (node (lf 65424633258023) (lf 136350985551916) (lf 65424633258023) (lf 65424633258023)) (node (lf 12544308438262509879364) (lf 954875276826361932) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 132507192074449) (lf 1062977065811017832) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1269899) (lf 95668450738204) (lf 1269899) (lf 1269899)) (node (lf 1548349) (lf 16912449614) (lf 1548349) (lf 1548349)) (node (lf 6510321693) (lf 1130533258238197772) (lf 6510321693) (lf 6510321693)) (node (lf 135805189939383) (lf 6789140486433576091660) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 15637815463) (lf 918841538044854318) (lf 15637815463) (lf 15637815463)) (node (lf 117111747289221) (lf 9150404802561591132190) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443613413) (lf 1130517865746268182) (lf 16443613413) (lf 16443613413)) (node (lf 3293443) (lf 135249460641806) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4764917767) (lf 3342663) (lf 8560172045895129923620) (lf 4764917767)) (node (lf 1369155862660497452) (lf 1117024659922944112) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 8707854109071898132620) (lf 9298113875234985246772) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104127590573) (lf 891820488761327684) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 46731190509587) (lf 3506559) (lf 8707908146763358076998) (lf 46731190509587)) (node (lf 7010591510958326464662) (lf 109963242962996) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9003002017000365523092) (lf 1135039055815114830) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577880275) (lf 78074452492296) (lf 16577880275) (lf 16577880275))) (node (node (lf 15101075615) (lf 138549404860444) (lf 15101075615) (lf 15101075615)) (node (lf 1135012671898681516) (lf 900806791724777500) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 6376054863) (lf 1130511268139532302) (lf 6376054863) (lf 6376054863)) (node (lf 66528306077753) (lf 9002839847275296391180) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1044931881714614408) (lf 1080971125033140276) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1035945575462789314) (lf 1134993975838097438) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 6912794663) (lf 882795697320525860) (lf 6912794663) (lf 6912794663)) (node (lf 3162383) (lf 8560081965106489327636) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1204357) (lf 3227941) (lf 130851816718356) (lf 1204357)) (node (lf 130303739125925) (lf 954868685058244672) (lf 130303739125925) (lf 130303739125925)) (node (lf 128107132035271) (lf 8855355984270085161004) (lf 128107132035271) (lf 128107132035271)) (node (lf 136905372803303) (lf 11141341222) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1006739467) (lf 3359067) (lf 8707691961886615994416) (lf 1006739467)) (node (lf 16308953267) (lf 15033171996) (lf 16308953267) (lf 16308953267)) (node (lf 62128917192781) (lf 7822320312737077985344) (lf 62128917192781) (lf 62128917192781)) (node (lf 1080995317913796782) (lf 1062958374113345606) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 30238650327059) (lf 13423108168) (lf 30238650327059) (lf 30238650327059)) (node (lf 12953526455) (lf 112163071557696) (lf 12953526455) (lf 12953526455)) (node (lf 1108003719927611542) (lf 1044920334828765192) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 139104933028021) (lf 114358336749576) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 12148121765) (lf 783720904101576748) (lf 12148121765) (lf 12148121765)) (node (lf 11806208975238779568176) (lf 1135012667535654940) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1925349) (lf 792718756500865044) (lf 1925349) (lf 1925349)) (node (lf 1139548161054572732) (lf 9003074034455920082956) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 2483101701) (lf 3244337) (lf 101165136543766) (lf 2483101701)) (node (lf 61026184060943) (lf 1135017070347386952) (lf 61026184060943) (lf 61026184060943)) (node (lf 1053954476615417994) (lf 9150485876150976970798) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16040960235) (lf 891809493645049904) (lf 16040960235) (lf 16040960235))) (node (node (lf 918828891447050372) (lf 3178861) (lf 8781587028970692018232) (lf 918828891447050372)) (node (lf 134702322458773) (lf 138549069316126) (lf 134702322458773) (lf 134702322458773)) (node (lf 7718215763) (lf 9150548936441364922432) (lf 7718215763) (lf 7718215763)) (node (lf 62129722695761) (lf 1107999867945271376) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 3825393685) (lf 16107462768) (lf 3825393685) (lf 3825393685)) (node (lf 2056381) (lf 13690847308) (lf 2056381) (lf 2056381)) (node (lf 2056415) (lf 828747552983023628) (lf 2056415) (lf 2056415)) (node (lf 8121147447) (lf 6124985642184786214924) (lf 8121147447) (lf 8121147447))) (node (node (lf 15503581351) (lf 1116999921515298860) (lf 15503581351) (lf 15503581351)) (node (lf 1613893) (lf 1135043453861691420) (lf 1613893) (lf 1613893)) (node (lf 7852597349) (lf 1130538756333289492) (lf 7852597349) (lf 7852597349)) (node (lf 8389599329) (lf 96766553096206) (lf 8389599329) (lf 8389599329)))) (node (node (node (lf 13221666949) (lf 3375425) (lf 7231871364596804927524) (lf 13221666949)) (node (lf 7010555477762724118670) (lf 1117009263874179139) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 112713566560397) (lf 7896071253637961613364) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507057873101) (lf 882806692436803640) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 95668115988618) (lf 3187075) (lf 134153572876356) (lf 95668115988618)) (node (lf 93696104730989123407855638) (lf 105564793733166) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12544308438262509764628) (lf 1135019264605536332) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 132507057856689) (lf 1099005862830047336) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10478164998020038606860) (lf 100060054863900) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4094074925) (lf 136353669906516) (lf 4094074925) (lf 4094074925)) (node (lf 8389369933) (lf 1130537656284774412) (lf 8389369933) (lf 8389369933)) (node (lf 9150697582724241866934) (lf 8707601870102859120652) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12416589989) (lf 1080971124630487086) (lf 12416589989) (lf 12416589989)) (node (lf 8412670170696942895236) (lf 8855301933377975222302) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443547813) (lf 1130531059885998102) (lf 16443547813) (lf 16443547813)) (node (lf 3449251) (lf 82473304375316) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11208302727) (lf 3457357) (lf 114360215797796) (lf 11208302727)) (node (lf 106114751783085) (lf 1135039055815114819) (lf 106114751783085) (lf 106114751783085)) (node (lf 44535523106831) (lf 7527136373262611120182) (lf 44535523106831) (lf 44535523106831)) (node (lf 9298240007368016167084) (lf 16845930564) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 5704687637) (lf 548892) (lf 134154378182736) (lf 5704687637)) (node (lf 9076653869361651826838) (lf 117659824472116) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12618104422856248672326) (lf 698134917183275016) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2007157) (lf 8781316786604770230280) (lf 2007157) (lf 2007157))) (node (node (lf 15033958558) (lf 783715955963707422) (lf 15033958558) (lf 15033958558)) (node (lf 4362592287) (lf 1135001672419213340) (lf 4362592287) (lf 4362592287)) (node (lf 6375989279) (lf 10403037198) (lf 6375989279) (lf 6375989279)) (node (lf 136905775554745) (lf 107761535320076) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1400875) (lf 1135014320561684532) (lf 1400875) (lf 1400875)) (node (lf 1035945575395639430) (lf 8855220876281263800364) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638257831) (lf 1044925283906158628) (lf 15638257831) (lf 15638257831)) (node (lf 3408153) (lf 8707691946493453205524) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1204359) (lf 3162407) (lf 9076843000750429503508) (lf 1204359)) (node (lf 130304812884133) (lf 1080969471201927232) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912455598217) (lf 9298239971626505338924) (lf 114912455598217) (lf 114912455598217)) (node (lf 16712016103) (lf 1062940781927301158) (lf 16712016103) (lf 16712016103))) (node (node (lf 13624500363) (lf 3490139) (lf 114361021104176) (lf 13624500363)) (node (lf 64324987412517) (lf 94568603549726) (lf 64324987412517) (lf 64324987412517)) (node (lf 12396716473473078771784) (lf 9150485886046581620800) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 131407344877742) (lf 1098987171132375110) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 118208171532435) (lf 13690830915) (lf 118208171532435) (lf 118208171532435)) (node (lf 136902151184565) (lf 123158187999296) (lf 136902151184565) (lf 136902151184565)) (node (lf 761939) (lf 1071941932593037320) (lf 761939) (lf 761939)) (node (lf 139104664461525) (lf 129751499767816) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 15369412773) (lf 878307491996762156) (lf 15369412773) (lf 15369412773)) (node (lf 12953559217) (lf 1080973869248479260) (lf 12953559217) (lf 12953559217)) (node (lf 1925351) (lf 1130511268542185492) (lf 1925351) (lf 1925351)) (node (lf 1720439936224313406) (lf 81373390077966) (lf 1720439936224313406) (lf 1720439936224313406)))) (node (node (node (lf 4630618117) (lf 3424565) (lf 7674728322658879438870) (lf 4630618117)) (node (lf 61027123585063) (lf 1117004865827602499) (lf 61027123585063) (lf 61027123585063)) (node (lf 42336231399437) (lf 1135002771931119662) (lf 42336231399437) (lf 42336231399437)) (node (lf 15772246187) (lf 11812429872) (lf 15772246187) (lf 15772246187))) (node (node (lf 1171471) (lf 3244399) (lf 134152767569976) (lf 1171471)) (node (lf 9002839869819446395028) (lf 105564659515436) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14295916691) (lf 7822338331533634011208) (lf 14295916691) (lf 14295916691)) (node (lf 7584161873) (lf 15838961772) (lf 7584161873) (lf 7584161873))) (node (node (lf 153933104447496) (lf 16643981379) (lf 153933104447496) (lf 153933104447496)) (node (lf 2056383) (lf 131955086458956) (lf 2056383) (lf 2056383)) (node (lf 1728667) (lf 1130512367516958732) (lf 1728667) (lf 1728667)) (node (lf 7986667575) (lf 7305577262904345001996) (lf 7986667575) (lf 7986667575))) (node (node (lf 127005875364007) (lf 810743601377476654) (lf 127005875364007) (lf 127005875364007)) (node (lf 97926681115941660810297348) (lf 7379481342685233922078) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315693605) (lf 792718756635082774) (lf 7315693605) (lf 7315693605)) (node (lf 8121098337) (lf 8781478919489890746382) (lf 8121098337) (lf 8121098337)))) (node (node (node (lf 1006706695) (lf 3178821) (lf 7231916400593078714404) (lf 1006706695)) (node (lf 8781505959783715618958) (lf 1135023667417153620) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 130306155323533) (lf 7822320306140008218676) (lf 130306155323533) (lf 130306155323533)) (node (lf 130307900154029) (lf 936849887965347896) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10134659219) (lf 3441021) (lf 114362497499206) (lf 10134659219)) (node (lf 101717107957927) (lf 116559910174766) (lf 101717107957927) (lf 101717107957927)) (node (lf 134705007206597) (lf 9298122895628379537484) (lf 134705007206597) (lf 134705007206597)) (node (lf 1085498367919587504) (lf 1130534364192292972) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10551960982613777399830) (lf 116559171977244) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8389107757) (lf 136353804124246) (lf 8389107757) (lf 8389107757)) (node (lf 15101305037) (lf 698140415144149006) (lf 15101305037) (lf 15101305037)) (node (lf 8121147509) (lf 8707610877302113878028) (lf 8121147509) (lf 8121147509))) (node (node (lf 15637880997) (lf 1135014320159031342) (lf 15637880997) (lf 15637880997)) (node (lf 56630687899719) (lf 8265042151815214858270) (lf 56630687899719) (lf 56630687899719)) (node (lf 7449944167) (lf 1130537656955863062) (lf 7449944167) (lf 7449944167)) (node (lf 3383707) (lf 7305649324896429572116) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13355835527) (lf 3457359) (lf 96768163708966) (lf 13355835527)) (node (lf 132504104607919) (lf 1135043458626453624) (lf 132504104607919) (lf 132504104607919)) (node (lf 61028197523471) (lf 8265042165009354391606) (lf 61028197523471) (lf 61028197523471)) (node (lf 9298240007367613317292) (lf 1071964473856475204) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 116558232961156) (lf 11543273516) (lf 129757942218856) (lf 116558232961156)) (node (lf 3825655861) (lf 138550545711156) (lf 3825655861) (lf 3825655861)) (node (lf 12618104422856248573974) (lf 738675560167014408) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 66528305913909) (lf 8707538817509052563464) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 352291) (lf 900806791724818462) (lf 352291) (lf 352291)) (node (lf 516151) (lf 918833285130780700) (lf 516151) (lf 516151)) (node (lf 14967038111) (lf 1062934733740933134) (lf 14967038111) (lf 14967038111)) (node (lf 1121531563521933496) (lf 8560181039900245147660) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 15772000427) (lf 954863182198366262) (lf 15772000427) (lf 15772000427)) (node (lf 40136939708425) (lf 9150395803058917769260) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577781959) (lf 1098968479434702884) (lf 16577781959) (lf 16577781959)) (node (lf 3440925) (lf 107762072190996) (lf 3440925) (lf 3440925)))))) (node (node (node (node (node (lf 90117) (lf 3408159) (lf 114359142055956) (lf 90117)) (node (lf 26941055131685) (lf 1116992774085738550) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535120437257) (lf 9150449846254446313516) (lf 44535120437257) (lf 44535120437257)) (node (lf 66528037642313) (lf 1130504672680280102) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1122313) (lf 3391829) (lf 114360350015526) (lf 1122313)) (node (lf 1080969475564880044) (lf 12214255644) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 53331750412365) (lf 1080963973643878454) (lf 53331750412365) (lf 53331750412365)) (node (lf 7449960495) (lf 1130538759554515012) (lf 7449960495) (lf 7449960495))) (node (node (lf 1237015) (lf 12080144436) (lf 134156257230956) (lf 1237015)) (node (lf 4362543157) (lf 116560447045686) (lf 4362543157) (lf 4362543157)) (node (lf 135804653068487) (lf 882790748243132424) (lf 135804653068487) (lf 135804653068487)) (node (lf 136905641320661) (lf 101164197019656) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1466531) (lf 963857187447791646) (lf 1466531) (lf 1466531)) (node (lf 12953575599) (lf 954863182198259740) (lf 12953575599) (lf 12953575599)) (node (lf 123709958095056) (lf 1130538755930636302) (lf 123709958095056) (lf 123709958095056)) (node (lf 2056435) (lf 9002947933666353479692) (lf 2056435) (lf 2056435)))) (node (node (node (lf 1597579) (lf 3375405) (lf 91269531746326) (lf 1597579)) (node (lf 8707709976289488486540) (lf 1135012667535679552) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8560226109437932765320) (lf 9150404811357684154414) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16712016101) (lf 1130537658029604902) (lf 16712016101) (lf 16712016101))) (node (node (lf 42334217805837) (lf 3514795) (lf 135251742343216) (lf 42334217805837)) (node (lf 93089501971846011145191444) (lf 112160789856286) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 132506252353737) (lf 9298077853035035983936) (lf 132506252353737) (lf 132506252353737)) (node (lf 7584211049) (lf 16846028880) (lf 7584211049) (lf 7584211049))) (node (node (lf 819742003734659206) (lf 14228414548) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 516147) (lf 13422411848) (lf 516147) (lf 516147)) (node (lf 1827037) (lf 698140415009931276) (lf 1827037) (lf 1827037)) (node (lf 9298276040563618513076) (lf 5460875833932270125068) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10846928735012479320070) (lf 107213927071788) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 581699) (lf 1117004865827602460) (lf 581699) (lf 581699)) (node (lf 1925315) (lf 16845537300) (lf 1925315) (lf 1925315)) (node (lf 991345) (lf 6125057700878335901710) (lf 991345) (lf 991345)))) (node (node (node (lf 10000343173) (lf 3506487) (lf 129752439291926) (lf 10000343173)) (node (lf 97318524510351) (lf 136352529055822) (lf 97318524510351) (lf 97318524510351)) (node (lf 100344827939109294114947140) (lf 7527091336166825705524) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 68727060930605) (lf 1130533260654116912) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 9961593105864873598982) (lf 3309941) (lf 114362363281476) (lf 9961593105864873598982)) (node (lf 65424767508519) (lf 117659287601196) (lf 65424767508519) (lf 65424767508519)) (node (lf 1744981) (lf 9150593976835685220424) (lf 1744981) (lf 1744981)) (node (lf 132507192107241) (lf 16846323828) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 253979) (lf 89620801110044) (lf 253979) (lf 253979)) (node (lf 2056363) (lf 15033172046) (lf 2056363) (lf 2056363)) (node (lf 6510321749) (lf 1044920335097200652) (lf 6510321749) (lf 6510321749)) (node (lf 136905775440055) (lf 82472767504396) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 15637733541) (lf 900815587818102830) (lf 15637733541) (lf 15637733541)) (node (lf 125908377215173) (lf 7379517371482252951582) (lf 125908377215173) (lf 125908377215173)) (node (lf 16443580645) (lf 891797948437413910) (lf 16443580645) (lf 16443580645)) (node (lf 3187075) (lf 127552879132686) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2617368583) (lf 3162439) (lf 101166076067876) (lf 2617368583)) (node (lf 62126769446959) (lf 1080987068958376032) (lf 62126769446959) (lf 62126769446959)) (node (lf 8707854109071898132676) (lf 9150503893848021368884) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104396091565) (lf 1130534360702631992) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 7748434236364146507923) (lf 3408255) (lf 130855172161606) (lf 7748434236364146507923)) (node (lf 135801968418967) (lf 138550143057966) (lf 135801968418967) (lf 135801968418967)) (node (lf 990909030104334484) (lf 1135023662652096590) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16577896691) (lf 1130538762775740532) (lf 16577896691) (lf 16577896691))) (node (node (lf 12819095695) (lf 131954482479132) (lf 12819095695) (lf 12819095695)) (node (lf 12685058221) (lf 136355548954736) (lf 12685058221) (lf 12685058221)) (node (lf 1826911) (lf 828747553117241358) (lf 1826911) (lf 1826911)) (node (lf 66528440295481) (lf 101164465455116) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 15637880969) (lf 954862087988478004) (lf 15637880969) (lf 15637880969)) (node (lf 127008023060679) (lf 9298077834343338311710) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449927719) (lf 1130500274499485732) (lf 7449927719) (lf 7449927719)) (node (lf 3326217) (lf 91269397528596) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522847) (lf 9076734914359372414996) (lf 77978150488493595035746308)) (node (lf 59926672416781) (lf 900825489529700416) (lf 59926672416781) (lf 59926672416781)) (node (lf 114912455614661) (lf 7822320301741961707564) (lf 114912455614661) (lf 114912455614661)) (node (lf 13282196222757368004680) (lf 1130512369261789222) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 13490004103) (lf 3424599) (lf 130853024677926) (lf 13490004103)) (node (lf 12148170899) (lf 639004) (lf 12148170899) (lf 12148170899)) (node (lf 62128917192783) (lf 9298276005921082507318) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507192090799) (lf 16845946950) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 3691241495) (lf 12885450816) (lf 3691241495) (lf 3691241495)) (node (lf 106115288719541) (lf 136351656640566) (lf 106115288719541) (lf 106115288719541)) (node (lf 1108007568553951430) (lf 936833943771676680) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 134706483601589) (lf 8707745983091911983112) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 10773348923200854310916) (lf 1134996726899245086) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12819226783) (lf 105558351282204) (lf 12819226783) (lf 12819226783)) (node (lf 843843) (lf 1130493676355878932) (lf 843843) (lf 843843)) (node (lf 14020088509751603462204) (lf 134149814779916) (lf 14020088509751603462204) (lf 14020088509751603462204)))) (node (node (node (lf 1089541) (lf 3506479) (lf 8560081966206000955414) (lf 1089541)) (node (lf 26941189349415) (lf 963880284506996808) (lf 26941189349415) (lf 26941189349415)) (node (lf 5302231115) (lf 8855301942174068244526) (lf 5302231115) (lf 5302231115)) (node (lf 16712016073) (lf 1130504673351368752) (lf 16712016073) (lf 16712016073))) (node (node (lf 112711552835717) (lf 3228009) (lf 108863999754296) (lf 112711552835717)) (node (lf 101716973625493) (lf 123155906297886) (lf 101716973625493) (lf 101716973625493)) (node (lf 131956429430984) (lf 1135012667535769664) (lf 131956429430984) (lf 131956429430984)) (node (lf 7584210993) (lf 1130534362313244752) (lf 7584210993) (lf 7584210993))) (node (node (lf 963870386419851398) (lf 15033720928) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1548467) (lf 131954818023496) (lf 1548467) (lf 1548467)) (node (lf 1810587) (lf 1130494775330652172) (lf 1810587) (lf 1810587)) (node (lf 9298276040562678857908) (lf 78074720927756) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 88859811120685952352403462) (lf 1080971124496269356) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1630403) (lf 1080980466318344220) (lf 1630403) (lf 1630403)) (node (lf 8929278100447367282850) (lf 1098963531162615828) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 925761) (lf 90169483231246) (lf 925761) (lf 925761)))) (node (node (node (lf 11074117765) (lf 3506491) (lf 8781695096670051434518) (lf 11074117765)) (node (lf 96218744414351) (lf 1008922875703066708) (lf 96218744414351) (lf 96218744414351)) (node (lf 114912724082885) (lf 7527136372163099492404) (lf 114912724082885) (lf 114912724082885)) (node (lf 110016824881924623630630956) (lf 1130537658700693552) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 783713206178758790) (lf 3342711) (lf 127556503011396) (lf 783713206178758790)) (node (lf 65424633159703) (lf 138550008840236) (lf 65424633159703) (lf 65424633159703)) (node (lf 12544200348022960848916) (lf 963882476215320652) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 132507192074417) (lf 1130533264412213352) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10478020865789331144716) (lf 107214061027356) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4362575925) (lf 117661971955796) (lf 4362575925) (lf 4362575925)) (node (lf 6241820749) (lf 1071941932861472780) (lf 6241820749) (lf 6241820749)) (node (lf 1117028513516142806) (lf 7231862344203410636812) (lf 1117028513516142806) (lf 1117028513516142806))) (node (node (lf 12416508041) (lf 107214061289518) (lf 12416508041) (lf 12416508041)) (node (lf 8412670172896167502018) (lf 9297978755151535980574) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906676933) (lf 10403102742) (lf 15906676933) (lf 15906676933)) (node (lf 3318163) (lf 6124994653782087483412) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4765048839) (lf 3457353) (lf 8707745998485074772004) (lf 4765048839)) (node (lf 1369155863667154990) (lf 1117024657037197379) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 8707854107422429315212) (lf 9298122882434240004148) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 130307497500845) (lf 1130512371275055172) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1946329093) (lf 3539327) (lf 127557308317776) (lf 1946329093)) (node (lf 9076653869361651925158) (lf 112162266251316) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1098999269653250196) (lf 1135043453861691470) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16577880243) (lf 81372987424776) (lf 16577880243) (lf 16577880243))) (node (node (lf 1573022) (lf 138551552344092) (lf 1573022) (lf 1573022)) (node (lf 1564735) (lf 810742494416699420) (lf 1564735) (lf 1564735)) (node (lf 778327) (lf 891797947900542990) (lf 778327) (lf 778327)) (node (lf 8121032761) (lf 9076626823570268815372) (lf 8121032761) (lf 8121032761))) (node (node (lf 1044936279761125512) (lf 1116991674574110772) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 963880284776317062) (lf 9298239963929923944478) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16040927463) (lf 891802896575283236) (lf 16040927463) (lf 16040927463)) (node (lf 3211535) (lf 9076590799171296296980) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1335429) (lf 3260709) (lf 134150351650836) (lf 1335429)) (node (lf 97318390243469) (lf 954868679756505152) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912455614601) (lf 1080958476085739564) (lf 114912455614601) (lf 114912455614601)) (node (lf 132506789404873) (lf 16845684774) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 9597722763) (lf 3391835) (lf 107763951239216) (lf 9597722763)) (node (lf 16308920467) (lf 16107044892) (lf 16308920467) (lf 16308920467)) (node (lf 62128917192777) (lf 7896107289032050409536) (lf 62128917192777) (lf 62128917192777)) (node (lf 1080995317913796782) (lf 1130533262130511942) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 47830836371475) (lf 13423370312) (lf 47830836371475) (lf 47830836371475)) (node (lf 136902151184567) (lf 12885540928) (lf 136902151184567) (lf 136902151184567)) (node (lf 1108007568553853078) (lf 1130531058946473992) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 136905641205973) (lf 8560226073697495678984) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 11611185285) (lf 878297596391964716) (lf 11611185285) (lf 11611185285)) (node (lf 12953575609) (lf 918844280247222300) (lf 12953575609) (lf 12953575609)) (node (lf 1990885) (lf 828747553519894548) (lf 1990885) (lf 1990885)) (node (lf 1139548160517701820) (lf 6493920524759159963662) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 4630585349) (lf 3309873) (lf 8707691947592964833302) (lf 4630585349)) (node (lf 25841409253391) (lf 954875282128011340) (lf 25841409253391) (lf 25841409253391)) (node (lf 1679437) (lf 8855355985369596788782) (lf 1679437) (lf 1679437)) (node (lf 15906726091) (lf 1130512369932877872) (lf 15906726091) (lf 15906726091))) (node (node (lf 112161729912970) (lf 3244397) (lf 127555697705016) (lf 112161729912970)) (node (lf 6936804533563976614036) (lf 95669054717996) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 7718232147) (lf 9150666030031676768320) (lf 7718232147) (lf 7718232147)) (node (lf 62129722695729) (lf 1130538760359821392) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 3825393673) (lf 16107044931) (lf 3825393673) (lf 3825393673)) (node (lf 1564851) (lf 116561923440716) (lf 1564851) (lf 1564851)) (node (lf 1826971) (lf 882790748511567884) (lf 1826971) (lf 1826971)) (node (lf 66528440148023) (lf 6493920523659648335884) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 12282290311) (lf 1135001675037114412) (lf 12282290311) (lf 12282290311)) (node (lf 46734412161093) (lf 7527046288075924013086) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047258181) (lf 738675561106538518) (lf 7047258181) (lf 7047258181)) (node (lf 8389599297) (lf 7305739393590442262542) (lf 8389599297) (lf 8389599297)))) (node (node (node (lf 13221798021) (lf 3408193) (lf 7305658340891777351716) (lf 13221798021)) (node (lf 8781505959783715651750) (lf 1117009268907638868) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 121510062301381) (lf 9150449850652492824628) (lf 121510062301381) (lf 121510062301381)) (node (lf 132507057873069) (lf 1130511270958104632) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 95668115988614) (lf 3219847) (lf 135253084520516) (lf 95668115988614)) (node (lf 93696104703966975552176150) (lf 109962840309806) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 134704470319301) (lf 8855392030659290234956) (lf 134704470319301) (lf 134704470319301)) (node (lf 132507057660081) (lf 1108013062084804712) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 85837127663780156267462668) (lf 105557613084700) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4094074909) (lf 138552693194836) (lf 4094074909) (lf 4094074909)) (node (lf 6241755165) (lf 1107970729880502284) (lf 6241755165) (lf 6241755165)) (node (lf 1117028512710705334) (lf 9002749775282748817420) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 11879620745) (lf 1116988376039227438) (lf 11879620745) (lf 11879620745)) (node (lf 8412670172895966150788) (lf 9298023791147809767454) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15369543845) (lf 1130533258909286422) (lf 15369543845) (lf 15369543845)) (node (lf 3482023) (lf 8707538824106122330132) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13355786375) (lf 3539277) (lf 127554355527716) (lf 13355786375)) (node (lf 132503030849709) (lf 1135039060579942512) (lf 132503030849709) (lf 132503030849709)) (node (lf 61028331806735) (lf 9150449851752004452406) (lf 61028331806735) (lf 61028331806735)) (node (lf 8855504637150434525356) (lf 1044942876092203076) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 46732801187861) (lf 10940039198) (lf 135253889826896) (lf 46732801187861)) (node (lf 9076653868811560468630) (lf 123157382692916) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12617996332616565440534) (lf 698136016694919176) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 66528306159701) (lf 6124994647185017716744) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1835200) (lf 810737553727979550) (lf 1835200) (lf 1835200)) (node (lf 532543) (lf 819754091852234780) (lf 532543) (lf 532543)) (node (lf 778271) (lf 16845488142) (lf 778271) (lf 778271)) (node (lf 136905775456441) (lf 8707745985290935238668) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 3154485291) (lf 900827140072210486) (lf 3154485291) (lf 3154485291)) (node (lf 1646665) (lf 7379508371979579588652) (lf 1646665) (lf 1646665)) (node (lf 16577847527) (lf 1062939682415673380) (lf 16577847527) (lf 16577847527)) (node (lf 3424537) (lf 9002839851673342902292) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1335431) (lf 3211559) (lf 9003074038853966594068) (lf 1335431)) (node (lf 130303739076749) (lf 1080971125838446656) (lf 130303739076749) (lf 130303739076749)) (node (lf 128106595131529) (lf 9298276000423524368428) (lf 128106595131529) (lf 128106595131529)) (node (lf 136905372803301) (lf 1130533259983028262) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 7453250302387237781643) (lf 3539291) (lf 8707800048277673082928) (lf 7453250302387237781643)) (node (lf 31339638464533) (lf 95668115193886) (lf 31339638464533) (lf 31339638464533)) (node (lf 12396716473473078755400) (lf 9298059838636526469184) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 1974385) (lf 1130537660177088582) (lf 1974385) (lf 1974385))) (node (node (lf 118209782145171) (lf 13691805772) (lf 118209782145171) (lf 118209782145171)) (node (lf 16711622837) (lf 131954281152576) (lf 16711622837) (lf 16711622837)) (node (lf 761931) (lf 1130534357481406472) (lf 761931) (lf 761931)) (node (lf 139104664461493) (lf 130851011411976) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 15369281669) (lf 900814494413422636) (lf 15369281669) (lf 15369281669)) (node (lf 12953526449) (lf 1135017065582231580) (lf 12953526449) (lf 12953526449)) (node (lf 1990887) (lf 891797948303196180) (lf 1990887) (lf 1990887)) (node (lf 1024121) (lf 8559955861018387841038) (lf 1024121) (lf 1024121)))) (node (node (node (lf 2483200005) (lf 3506485) (lf 107762206408726) (lf 2483200005)) (node (lf 61026049777679) (lf 1117004870861127756) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928820162629) (lf 9150539919346505515054) (lf 59928820162629) (lf 59928820162629)) (node (lf 9224444023324234301610) (lf 16845766704) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 43433863667727) (lf 3285391) (lf 135252279214136) (lf 43433863667727)) (node (lf 9002857884217955877012) (lf 109962706092076) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16309215443) (lf 954873077803106376) (lf 16309215443) (lf 16309215443)) (node (lf 7584161841) (lf 16846258284) (lf 7584161841) (lf 7584161841))) (node (node (lf 153935386165268) (lf 16644595832) (lf 153935386165268) (lf 153935386165268)) (node (lf 1466539) (lf 136353133035596) (lf 1466539) (lf 1466539)) (node (lf 2056395) (lf 936833944040112140) (lf 2056395) (lf 2056395)) (node (lf 113038991888536552793096246) (lf 7674512144379207122956) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 8486322024707295297670) (lf 819750800632234030) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 97926681115943859833552900) (lf 783713201815928862) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852564549) (lf 1130500273559961622) (lf 7852564549) (lf 7852564549)) (node (lf 8121098305) (lf 107761669537806) (lf 8121098305) (lf 8121098305)))) (node (node (node (lf 1543577607) (lf 3195205) (lf 7305703376888051138596) (lf 1543577607)) (node (lf 8781505959233624260750) (lf 1117010366271782998) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130306960629957) (lf 7896107282434980642868) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104396091621) (lf 12349300792) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 14161191059) (lf 3506557) (lf 8560226107782356140102) (lf 14161191059)) (node (lf 101717107859607) (lf 117659421818926) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510330671253) (lf 9150666036628746534988) (lf 121510330671253) (lf 121510330671253)) (node (lf 1085498367919390896) (lf 1130537662727225452) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10551960982613777399822) (lf 116553870237724) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8389107741) (lf 138552827412566) (lf 8389107741) (lf 8389107741)) (node (lf 16980386013) (lf 738675560569667598) (lf 16980386013) (lf 16980386013)) (node (lf 66528440393833) (lf 6789194529629104635916) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 15637717129) (lf 819754099167117364) (lf 15637717129) (lf 15637717129)) (node (lf 47833655336967) (lf 8855337962174994251806) (lf 47833655336967) (lf 47833655336967)) (node (lf 7986815079) (lf 1107970730551590934) (lf 7986815079) (lf 7986815079)) (node (lf 3178761) (lf 90169885884436) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11208417415) (lf 3178833) (lf 107763280150566) (lf 11208417415)) (node (lf 12953460909) (lf 10603446300) (lf 12953460909) (lf 12953460909)) (node (lf 100949364644900102929465414) (lf 8855337975369133785142) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1957999) (lf 1130534361507938372) (lf 1957999) (lf 1957999))) (node (node (lf 116560313360530) (lf 13087637548) (lf 130857453863016) (lf 116560313360530)) (node (lf 66524279136309) (lf 105565330604086) (lf 66524279136309) (lf 66524279136309)) (node (lf 103367511432038389123694614) (lf 747682759421771784) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 68727329169461) (lf 90169080578056) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 417827) (lf 918823944785068062) (lf 417827) (lf 417827)) (node (lf 4228243487) (lf 954862082686615580) (lf 4228243487) (lf 4228243487)) (node (lf 1843297) (lf 1071941932995690510) (lf 1843297) (lf 1843297)) (node (lf 136905708437688) (lf 8707754992490189996044) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 11745452171) (lf 963877534855512118) (lf 11745452171) (lf 11745452171)) (node (lf 57729796874311) (lf 9297969755648862617644) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577781927) (lf 1130537657895387172) (lf 16577781927) (lf 16577781927)) (node (lf 3473693) (lf 8560172037099036901396) (lf 3473693) (lf 3473693)))))) (node (node (node (node (node (lf 155653) (lf 3440927) (lf 8560226080294565445652) (lf 155653)) (node (lf 24741897609229) (lf 1116999922186387510) (lf 24741897609229) (lf 24741897609229)) (node (lf 57729259970569) (lf 9298023798844391161900) (lf 57729259970569) (lf 57729259970569)) (node (lf 108807751488355205487820872) (lf 882796796832153638) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 4899020807) (lf 3424597) (lf 8707800042780114944038) (lf 4899020807)) (node (lf 1466419) (lf 12885426204) (lf 1466419) (lf 1466419)) (node (lf 62127843434573) (lf 1135007169977630774) (lf 62127843434573) (lf 62127843434573)) (node (lf 7449927727) (lf 936857584546742342) (lf 7449927727) (lf 7449927727))) (node (node (lf 2080563219) (lf 12215148598) (lf 135255768875116) (lf 2080563219)) (node (lf 66524816023605) (lf 117659958689846) (lf 66524816023605) (lf 66524816023605)) (node (lf 122609976533143) (lf 1130511267736879112) (lf 122609976533143) (lf 122609976533143)) (node (lf 136905641320629) (lf 8707691939896383438856) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1351717) (lf 1008895937332641822) (lf 1351717) (lf 1351717)) (node (lf 12953575583) (lf 1116992771199516700) (lf 12953575583) (lf 12953575583)) (node (lf 843877) (lf 698140415546802196) (lf 843877) (lf 843877)) (node (lf 2056427) (lf 127552744914956) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1335443) (lf 3457325) (lf 9076545764274534137878) (lf 1335443)) (node (lf 8707709974640019669132) (lf 1135014321366990912) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1044945627757707400) (lf 9297978763947629002798) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 136905372803273) (lf 1107976778201088038) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 9887652997285959254020) (lf 3162467) (lf 107764488110136) (lf 9887652997285959254020)) (node (lf 93091568025198314593337380) (lf 10603839518) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 123159329734856) (lf 963875879145553984) (lf 123159329734856) (lf 123159329734856)) (node (lf 62129856913489) (lf 1044949473161969744) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 963857191810515078) (lf 14227767363) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 417835) (lf 116561655005256) (lf 417835) (lf 417835)) (node (lf 1810643) (lf 738675560435449868) (lf 1810643) (lf 1810643)) (node (lf 9298276040563618382004) (lf 6051171644292049518604) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 10847144912193109418018) (lf 954857689941966892) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 614467) (lf 1135019264605519900) (lf 614467) (lf 614467)) (node (lf 1925283) (lf 1044920335634071572) (lf 1925283) (lf 1925283)) (node (lf 991329) (lf 6493992582353198022670) (lf 991329) (lf 991329)))) (node (node (node (lf 11074084997) (lf 3359035) (lf 130851950936086) (lf 11074084997)) (node (lf 97318524477583) (lf 138549404860494) (lf 97318524477583) (lf 97318524477583)) (node (lf 100344237589254090412032012) (lf 7822239241346715402292) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 62129722466349) (lf 1071953478740197424) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 81605370723245044522893318) (lf 3342709) (lf 8560226106682844512324) (lf 81605370723245044522893318)) (node (lf 65424767508503) (lf 123156845821996) (lf 65424767508503) (lf 65424767508503)) (node (lf 64327135158341) (lf 9298239987019668127816) (lf 64327135158341) (lf 64327135158341)) (node (lf 132507192107217) (lf 16510050422) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1302683) (lf 86865915133980) (lf 1302683) (lf 1302683)) (node (lf 2056347) (lf 16107044942) (lf 2056347) (lf 2056347)) (node (lf 6510321741) (lf 1062926485121359884) (lf 6510321741) (lf 6510321741)) (node (lf 136905775308983) (lf 9076473701182937939980) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 12416589991) (lf 900827139535339566) (lf 12416589991) (lf 12416589991)) (node (lf 125907571875973) (lf 819741998834958366) (lf 125907571875973) (lf 125907571875973)) (node (lf 15638241477) (lf 1130512368188047382) (lf 15638241477) (lf 15638241477)) (node (lf 3195139) (lf 129751902421006) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4764852231) (lf 3227975) (lf 7305793448880598712356) (lf 4764852231)) (node (lf 62126769446957) (lf 1117015863829921888) (lf 62126769446957) (lf 62126769446957)) (node (lf 8117504253868195217548) (lf 1135006070466002996) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507057627309) (lf 1130537659237564472) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1220629) (lf 3441023) (lf 134153707094086) (lf 1220629)) (node (lf 135802505322647) (lf 100067638165556) (lf 135802505322647) (lf 135802505322647)) (node (lf 1098999269653364884) (lf 1080981565829988430) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16443662547) (lf 76974940848136) (lf 16443662547) (lf 16443662547))) (node (node (lf 14966841503) (lf 136347495456796) (lf 14966841503) (lf 14966841503)) (node (lf 16980091061) (lf 138554572243056) (lf 16980091061) (lf 16980091061)) (node (lf 6510338135) (lf 1130504671069667342) (lf 6510338135) (lf 6510338135)) (node (lf 8121131113) (lf 8560117989505461846028) (lf 8121131113) (lf 8121131113))) (node (node (lf 828759099600830600) (lf 1008905283517022260) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 118210990497927) (lf 963857187447881758) (lf 118210990497927) (lf 118210990497927)) (node (lf 7986798663) (lf 828752501791981604) (lf 7986798663) (lf 7986798663)) (node (lf 3195149) (lf 7674638249566820237332) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1106053) (lf 3178789) (lf 127553281785876) (lf 1106053)) (node (lf 59926403915789) (lf 900827140743299136) (lf 59926403915789) (lf 59926403915789)) (node (lf 128106595147973) (lf 7896107278036934131756) (lf 128106595147973) (lf 128106595147973)) (node (lf 13282196226605860044872) (lf 936839992360697894) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 13490004101) (lf 3490135) (lf 135251071254566) (lf 13490004101)) (node (lf 16308936883) (lf 14227767324) (lf 16308936883) (lf 16308936883)) (node (lf 53331750395977) (lf 7527172407557188288576) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507192058031) (lf 1044943975603830854) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 5838725143) (lf 13087801408) (lf 5838725143) (lf 5838725143)) (node (lf 12416639157) (lf 138550679928886) (lf 12416639157) (lf 12416639157)) (node (lf 999917328870719638) (lf 10402988040) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 139104933028069) (lf 7674737322161552801800) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10773348927598900822020) (lf 1134993975838007326) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1581121) (lf 954868679756480540) (lf 1581121) (lf 1581121)) (node (lf 106994141370981130044981282) (lf 747682760227078164) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1139548161054703836) (lf 135249326424076) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 872488965) (lf 3178801) (lf 8781442895090918227990) (lf 872488965)) (node (lf 26941189316623) (lf 1080973874818842696) (lf 26941189316623) (lf 26941189316623)) (node (lf 15772262603) (lf 7527172397661583638574) (lf 15772262603) (lf 15772262603)) (node (lf 9150666052579048063176) (lf 882802294390292528) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 94567463469188) (lf 3309929) (lf 8781541992974418231352) (lf 94567463469188)) (node (lf 134702591025317) (lf 131951999451166) (lf 134702591025317) (lf 134702591025317)) (node (lf 1728595) (lf 9150539929242110165056) (lf 1728595) (lf 1728595)) (node (lf 62129856716849) (lf 1098992668690514000) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 7896026205551422750854) (lf 15033172035) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1548459) (lf 136352864600136) (lf 1548459) (lf 1548459)) (node (lf 1827027) (lf 792718755963994124) (lf 1827027) (lf 1827027)) (node (lf 2023543) (lf 8707502790911056789516) (lf 2023543) (lf 2023543))) (node (node (lf 12282355879) (lf 1116987276527599660) (lf 12282355879) (lf 12282355879)) (node (lf 1663171) (lf 1117009263874179100) (lf 1663171) (lf 1663171)) (node (lf 1876069) (lf 1130537656821645332) (lf 1876069) (lf 1876069)) (node (lf 794689) (lf 8560027918612425900046) (lf 794689) (lf 794689)))) (node (node (node (lf 13221601413) (lf 3522875) (lf 9076870023447705403414) (lf 13221601413)) (node (lf 131403384971431) (lf 1080980469741125716) (lf 131403384971431) (lf 131403384971431)) (node (lf 130306155323595) (lf 864790089736650804) (lf 130306155323595) (lf 130306155323595)) (node (lf 110016382146554406048989228) (lf 1107982275759226928) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 86871016292486) (lf 3424633) (lf 129755526299716) (lf 86871016292486)) (node (lf 93694038668630720082395158) (lf 98967723868206) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 12544308438262509879316) (lf 1080976068271784012) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 132507191877809) (lf 1071984265065775208) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10478164980977407000588) (lf 98966985670684) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4362575917) (lf 123159530176596) (lf 4362575917) (lf 4362575917)) (node (lf 8389369941) (lf 1130534357749841932) (lf 8389369941) (lf 8389369941)) (node (lf 1117028513516142774) (lf 7305649320498383061004) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 15637880999) (lf 954858789453594670) (lf 15637880999) (lf 15637880999)) (node (lf 7822338331541218279556) (lf 7379562407478526738462) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906676901) (lf 16845553686) (lf 15906676901) (lf 15906676901)) (node (lf 3326211) (lf 6493929535256949604372) (lf 3326211) (lf 3326211)))) (node (node (node (lf 9597689991) (lf 3375437) (lf 108862657576996) (lf 9597689991)) (node (lf 1369155863667154988) (lf 1117024662070427760) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 8707854109071898083468) (lf 8855446060660679245876) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104127393965) (lf 936856485035114564) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 3557007381) (lf 138551552344099) (lf 129756331606096) (lf 3557007381)) (node (lf 9076653869361651925142) (lf 12080234548) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1761367) (lf 9298276022413756923988) (lf 1761367) (lf 1761367)) (node (lf 16309182643) (lf 8559955857719852957704) (lf 16309182643) (lf 16309182643))) (node (node (lf 1835166) (lf 774708756708950046) (lf 1835166) (lf 1835166)) (node (lf 4362592311) (lf 900814488306286620) (lf 4362592311) (lf 4362592311)) (node (lf 6376054815) (lf 1130512367651176462) (lf 6376054815) (lf 6376054815)) (node (lf 13872496543863466164280) (lf 7305793435686459179020) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1044936280432230536) (lf 1135006073083625524) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 1035937878814244998) (lf 7379481350381815316524) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16577798375) (lf 1130512369127571492) (lf 16577798375) (lf 16577798375)) (node (lf 3244303) (lf 7674674278363839266836) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1597573) (lf 3309861) (lf 135249863294996) (lf 1597573)) (node (lf 130304007577765) (lf 1008911880586788928) (lf 130304007577765) (lf 130304007577765)) (node (lf 128106595147913) (lf 1135001672419491884) (lf 128106595147913) (lf 128106595147913)) (node (lf 16175145191) (lf 1044926383417786406) (lf 16175145191) (lf 16175145191))) (node (node (lf 13624254603) (lf 3440987) (lf 8707746005082144538672) (lf 13624254603)) (node (lf 8929043885775664726162) (lf 16643981340) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12396644407632502292552) (lf 8265042170506912530496) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 131957436268718) (lf 1071965573368102982) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 47832447049751) (lf 13690830883) (lf 47832447049751) (lf 47832447049751)) (node (lf 16711622839) (lf 116561118134336) (lf 16711622839) (lf 16711622839)) (node (lf 9076798001593970114710) (lf 1062934733338279944) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905641205941) (lf 8707800026287440527368) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 15369347237) (lf 810742501865848876) (lf 15369347237) (lf 15369347237)) (node (lf 12953575601) (lf 954873077803057180) (lf 12953575601) (lf 12953575601)) (node (lf 1876163) (lf 1130504671472320532) (lf 1876163) (lf 1876163)) (node (lf 9335178535360133824700) (lf 6789068429939049660430) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1409392645) (lf 3375413) (lf 9076626829067826954262) (lf 1409392645)) (node (lf 61026049810471) (lf 1080976073842098252) (lf 61026049810471) (lf 61026049810471)) (node (lf 44535388921925) (lf 963865983540903982) (lf 44535388921925) (lf 44535388921925)) (node (lf 15906726059) (lf 936845489918836784) (lf 15906726059) (lf 15906726059))) (node (node (lf 918828891447050372) (lf 3309933) (lf 129754720993336) (lf 918828891447050372)) (node (lf 9002857885867424759972) (lf 98967589650476) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14430150867) (lf 9298239982621621616704) (lf 14430150867) (lf 14430150867)) (node (lf 7584194641) (lf 15570526312) (lf 7584194641) (lf 7584194641))) (node (node (lf 3825377289) (lf 16107724912) (lf 3825377289) (lf 3825377289)) (node (lf 1564843) (lf 117661435084876) (lf 1564843) (lf 1564843)) (node (lf 1728715) (lf 1130511268005314572) (lf 1728715) (lf 1728715)) (node (lf 7986896983) (lf 6789068428839538032652) (lf 7986896983) (lf 7986896983))) (node (node (lf 15503646887) (lf 1135001672419401772) (lf 15503646887) (lf 15503646887)) (node (lf 97926090784102505085681668) (lf 8855211861385427648542) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7047258149) (lf 747682760361295894) (lf 7047258149) (lf 7047258149)) (node (lf 8389533793) (lf 7674674275065304383502) (lf 8389533793) (lf 8389533793)))) (node (node (node (lf 7231862348606289805445) (lf 3522881) (lf 91270471270436) (lf 7231862348606289805445)) (node (lf 8781442908838841073806) (lf 1135023665269669972) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 130306155323589) (lf 9298023803242437673012) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104127639757) (lf 891813891691561016) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 783713206178758790) (lf 3391869) (lf 8707908145663846449220) (lf 783713206178758790)) (node (lf 93696104730989123407757334) (lf 112161863598126) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 117112149942421) (lf 9150539935839179931724) (lf 117112149942421) (lf 117112149942421)) (node (lf 132506789224625) (lf 1130538761970434152) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1302559) (lf 112155286855708) (lf 1302559) (lf 1302559)) (node (lf 8389107765) (lf 123159664394326) (lf 8389107765) (lf 8389107765)) (node (lf 8389369885) (lf 1130538755796418572) (lf 8389369885) (lf 8389369885)) (node (lf 1112522164304265398) (lf 7305658327697637818380) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 15637815461) (lf 1135002774548742190) (lf 15637815461) (lf 15637815461)) (node (lf 1630279) (lf 7822320294045380313118) (lf 1630279) (lf 1630279)) (node (lf 9003074085041038983332) (lf 1071941933532561430) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3514795) (lf 6493992585651732906004) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10134610055) (lf 3359055) (lf 129753378816036) (lf 10134610055)) (node (lf 12953460911) (lf 1135043456478969976) (lf 12953460911) (lf 12953460911)) (node (lf 43435743043599) (lf 7822320307239519846454) (lf 43435743043599) (lf 43435743043599)) (node (lf 9298240007368015970476) (lf 1062957274601717828) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 117110136283269) (lf 10603749406) (lf 8707908152260916215888) (lf 117110136283269)) (node (lf 1515577) (lf 131953475846196) (lf 1515577) (lf 1515577)) (node (lf 12618104422856248672278) (lf 698139315229851656) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 68727597867093) (lf 7305586267904576503816) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 303139) (lf 819744752982736926) (lf 303139) (lf 303139)) (node (lf 4228309039) (lf 864790088797028380) (lf 4228309039) (lf 4228309039)) (node (lf 15101321431) (lf 1044920335231418382) (lf 15101321431) (lf 15101321431)) (node (lf 136905641238713) (lf 7674737324360576057356) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 11745468587) (lf 918834390481076278) (lf 11745468587) (lf 11745468587)) (node (lf 44535120453701) (lf 7527082324569524437036) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040911047) (lf 1130533259848810532) (lf 16040911047) (lf 16040911047)) (node (lf 3375389) (lf 7305793440084505690132) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1597575) (lf 3227943) (lf 9076897043945958047764) (lf 1597575)) (node (lf 6936768500368374268044) (lf 1116998271643877440) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 128107132035209) (lf 7084369475098456277038) (lf 128107132035209) (lf 128107132035209)) (node (lf 132506789388489) (lf 1071947981182058534) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1155085) (lf 3318163) (lf 127555160834096) (lf 1155085)) (node (lf 64325255864357) (lf 98966650126366) (lf 64325255864357) (lf 64325255864357)) (node (lf 123709085556937) (lf 7822338327135587500096) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129856946281) (lf 1107994370387132486) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 100615985488007) (lf 1335374) (lf 100615985488007) (lf 100615985488007)) (node (lf 16711688377) (lf 136352327729216) (lf 16711688377) (lf 16711688377)) (node (lf 778323) (lf 1130538755527983112) (lf 778323) (lf 778323)) (node (lf 139104664330421) (lf 134149546344456) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 8412526040113556504708) (lf 918828892922937388) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 869299194305118384) (lf 112155421147164) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1892547) (lf 1130512368053829652) (lf 1892547) (lf 1892547)) (node (lf 1024113) (lf 8781316789903305113614) (lf 1024113) (lf 1024113)))) (node (node (node (lf 4630683653) (lf 3359031) (lf 108861718052886) (lf 4630683653)) (node (lf 91277957943850287122169894) (lf 1135019267223158860) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 44535388872717) (lf 8855401021365870575662) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941613) (lf 1044931880975925296) (lf 1941613) (lf 1941613))) (node (node (lf 9961448981879698046982) (lf 3457393) (lf 7674737355146901635140) (lf 9961448981879698046982)) (node (lf 9002857885867424645268) (lf 112161729380396) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14430134419) (lf 8855392028460266979400) (lf 14430134419) (lf 14430134419)) (node (lf 62129454063665) (lf 15973179502) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 153935386148872) (lf 16912769148) (lf 153935386148872) (lf 153935386148872)) (node (lf 1466523) (lf 138552156323916) (lf 1466523) (lf 1466523)) (node (lf 1663131) (lf 1130517865075179532) (lf 1663131) (lf 1663131)) (node (lf 136905775538391) (lf 81373255860236) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 11879637157) (lf 864786796906020910) (lf 11879637157) (lf 11879637157)) (node (lf 117111747322053) (lf 8855220868584682405918) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852564517) (lf 1130504671606538262) (lf 7852564517) (lf 7852564517)) (node (lf 8120967233) (lf 108861181181966) (lf 8120967233) (lf 8120967233)))) (node (node (node (lf 2617319431) (lf 3227973) (lf 96768029491236) (lf 2617319431)) (node (lf 1450033) (lf 1117010363385823299) (lf 1450033) (lf 1450033)) (node (lf 121509793800333) (lf 8855337974269622157364) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507057823949) (lf 16845832248) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 12013723795) (lf 3539325) (lf 8707800060372300988486) (lf 12013723795)) (node (lf 135802102669479) (lf 123156980039726) (lf 135802102669479) (lf 135802102669479)) (node (lf 134705007206549) (lf 9298239989218691383372) (lf 134705007206549) (lf 134705007206549)) (node (lf 1085498367650955440) (lf 1130537662861443182) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 86441664369572064459407374) (lf 117653516083228) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953559221) (lf 131956428636256) (lf 12953559221) (lf 12953559221)) (node (lf 14832804045) (lf 747682759824424974) (lf 14832804045) (lf 14832804045)) (node (lf 66528440393785) (lf 96766418878476) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 12416589961) (lf 864790095440904244) (lf 12416589961) (lf 12416589961)) (node (lf 98531217785703672605851654) (lf 9298059819944828796958) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047274567) (lf 1130538756467507222) (lf 7047274567) (lf 7047274567)) (node (lf 3211529) (lf 8707601874500905631764) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13355901063) (lf 3211601) (lf 8707745999584586399782) (lf 13355901063)) (node (lf 16174686381) (lf 11543085084) (lf 16174686381) (lf 16174686381)) (node (lf 100949364644900102929465358) (lf 9298059833138968330294) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7584211023) (lf 1098986071620747332) (lf 7584211023) (lf 7584211023))) (node (node (lf 954862087049461892) (lf 11678277678) (lf 134155988795496) (lf 954862087049461892)) (node (lf 4362543159) (lf 109963377180726) (lf 4362543159) (lf 4362543159)) (node (lf 135804116164807) (lf 1130494775062216712) (lf 135804116164807) (lf 135804116164807)) (node (lf 112434676557187077582389300) (lf 7305658325498614562824) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1351843) (lf 954852741804097566) (lf 1351843) (lf 1351843)) (node (lf 516143) (lf 1116991671687872540) (lf 516143) (lf 516143)) (node (lf 1585320401457348688) (lf 1130534357884059662) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 136905708339384) (lf 114358605185036) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 15772016811) (lf 1008906383028650038) (lf 15772016811) (lf 15772016811)) (node (lf 44535120453641) (lf 7379562415175108132908) (lf 44535120453641) (lf 44535120453641)) (node (lf 15503777959) (lf 1107975678689460260) (lf 15503777959) (lf 15503777959)) (node (lf 3490077) (lf 7674737328758622568468) (lf 3490077) (lf 3490077)))))) (node (node (node (node (node (lf 90119) (lf 3473695) (lf 8781587009179482718228) (lf 90119)) (node (lf 26941055082509) (lf 1135007172595253302) (lf 26941055082509) (lf 26941055082509)) (node (lf 57729796874249) (lf 7527172396562072010796) (lf 57729796874249) (lf 57729796874249)) (node (lf 13282196226605860044900) (lf 1130511269750145062) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 4899020805) (lf 3539285) (lf 127554489745446) (lf 4899020805)) (node (lf 3691421747) (lf 13422362652) (lf 3691421747) (lf 3691421747)) (node (lf 53331750412361) (lf 9150539923744552026166) (lf 53331750412361) (lf 53331750412361)) (node (lf 7449731119) (lf 1130517868967493702) (lf 7449731119) (lf 7449731119))) (node (node (lf 3691175955) (lf 12214362166) (lf 135255903092846) (lf 3691175955)) (node (lf 8120639541) (lf 123157516910646) (lf 8120639541) (lf 8120639541)) (node (lf 135804653068439) (lf 891797947497889800) (lf 135804653068439) (lf 135804653068439)) (node (lf 139104664576213) (lf 7674728314962298044424) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10773132750418740527108) (lf 1116982328389730334) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12819292335) (lf 900825483422728220) (lf 12819292335) (lf 12819292335)) (node (lf 876645) (lf 1130485979774369812) (lf 876645) (lf 876645)) (node (lf 2072701) (lf 129751768203276) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1597587) (lf 3359023) (lf 6789194535126662774806) (lf 1597587)) (node (lf 8707709976289488437388) (lf 918844280247222307) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1044949476249747592) (lf 7379562416274619760686) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16712081641) (lf 1130538757541249062) (lf 16712081641) (lf 16712081641))) (node (node (lf 9887797112474035109892) (lf 3178857) (lf 8707746009480191049784) (lf 9887797112474035109892)) (node (lf 93091568025198314593337364) (lf 116558836432926) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 131955422757064) (lf 1080969471202017344) (lf 131955422757064) (lf 131955422757064)) (node (lf 62129856913457) (lf 1130533262801600592) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 963870386419851410) (lf 14362632278) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 11584834534455200006170) (lf 117661166649416) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1810635) (lf 1130493675819008012) (lf 1810635) (lf 1810635)) (node (lf 9150688575524852891828) (lf 7305550241306580729868) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 10847144907794593103878) (lf 1008900885470511148) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 680003) (lf 131948912164892) (lf 680003) (lf 680003)) (node (lf 1990851) (lf 1071941933398343700) (lf 1990851) (lf 1990851)) (node (lf 991297) (lf 7231862345302922264590) (lf 991297) (lf 991297)))) (node (node (node (lf 13221568645) (lf 3391803) (lf 134150485868566) (lf 13221568645)) (node (lf 105015240155279) (lf 138551552344142) (lf 105015240155279) (lf 105015240155279)) (node (lf 100344827939109294114947084) (lf 9150404814656219037748) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68726792233005) (lf 1130534360165761072) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 96217938911371) (lf 3162487) (lf 8707800059272789360708) (lf 96217938911371)) (node (lf 30239992635415) (lf 131952938975276) (lf 30239992635415) (lf 30239992635415)) (node (lf 64327135043605) (lf 9298276015816687157320) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507192107185) (lf 16846340214) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1269907) (lf 94568939094044) (lf 1269907) (lf 1269907)) (node (lf 9224227824150015983770) (lf 16643981390) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8389402717) (lf 1062934733606715404) (lf 8389402717) (lf 8389402717)) (node (lf 135805995245751) (lf 6125057699778824273932) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 11879637129) (lf 918829992434565166) (lf 11879637129) (lf 11879637129)) (node (lf 125908377247941) (lf 8855256897381701435422) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638241445) (lf 936833944711200790) (lf 15638241445) (lf 15638241445)) (node (lf 3219847) (lf 130851414065166) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2617434119) (lf 3293511) (lf 107763145932836) (lf 2617434119)) (node (lf 1369129474381430828) (lf 1135030262339436640) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 8707800064226900869260) (lf 9150539922645040398388) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104127590605) (lf 1130538758749208632) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1946329107) (lf 3473791) (lf 135253218738246) (lf 1946329107)) (node (lf 135801968320663) (lf 105565196386356) (lf 135801968320663) (lf 135801968320663)) (node (lf 1098995421161226388) (lf 1117024657037197390) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16443662515) (lf 6493893499862860808200) (lf 16443662515) (lf 16443662515))) (node (node (lf 8191210140077751713934) (lf 136352529055772) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 16980091053) (lf 138555109113976) (lf 16980091053) (lf 16980091053)) (node (lf 794719) (lf 882790748645785614) (lf 794719) (lf 794719)) (node (lf 8121131065) (lf 8707691942095406694412) (lf 8121131065) (lf 8121131065))) (node (node (lf 1044936280432230564) (lf 1080962877555081268) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 127008023044231) (lf 1080950779504345118) (lf 127008023044231) (lf 127008023044231)) (node (lf 7986798631) (lf 1130504672546062372) (lf 7986798631) (lf 7986798631)) (node (lf 3244301) (lf 96766955749396) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1138821) (lf 3195173) (lf 129752305074196) (lf 1138821)) (node (lf 90673421238059478307651596) (lf 918839882200670272) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 110514274869385) (lf 7822338316140471222316) (lf 110514274869385) (lf 110514274869385)) (node (lf 13282196226605860028488) (lf 1130517866820010022) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 109960357789828) (lf 3539287) (lf 101166881374256) (lf 109960357789828)) (node (lf 12282388627) (lf 14362001436) (lf 12282388627) (lf 12282388627)) (node (lf 62127843418185) (lf 900825483825446976) (lf 62127843418185) (lf 62127843418185)) (node (lf 131957436268774) (lf 1130531063107223622) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 5838921751) (lf 13422362659) (lf 5838921751) (lf 5838921751)) (node (lf 136901614297269) (lf 109964048269376) (lf 136901614297269) (lf 136901614297269)) (node (lf 1108007568553951382) (lf 16845438984) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 139104933028053) (lf 108860778528776) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 88255274414894044026257412) (lf 1135014319085289502) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4362543153) (lf 1116998268757737500) (lf 4362543153) (lf 4362543153)) (node (lf 1892581) (lf 1130494775867523092) (lf 1892581) (lf 1892581)) (node (lf 1139548161054703804) (lf 9076842996352382992396) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1409359877) (lf 3211569) (lf 9076590800270807924758) (lf 1409359877)) (node (lf 61026184060967) (lf 1117002671837872200) (lf 61026184060967) (lf 61026184060967)) (node (lf 13758980235) (lf 8855337970971087274030) (lf 13758980235) (lf 13758980235)) (node (lf 7449976939) (lf 1130511270421233712) (lf 7449976939) (lf 7449976939))) (node (node (lf 112159649513604) (lf 3342697) (lf 114361557975096) (lf 112159649513604)) (node (lf 134702591025301) (lf 136350046027806) (lf 134702591025301) (lf 134702591025301)) (node (lf 5839167571) (lf 9298113881832055013440) (lf 5839167571) (lf 5839167571)) (node (lf 7584194665) (lf 1130537660848177232) (lf 7584194665) (lf 7584194665))) (node (node (lf 1543675913) (lf 15033983072) (lf 1543675913) (lf 1543675913)) (node (lf 1548443) (lf 138551887888456) (lf 1548443) (lf 1548443)) (node (lf 1827019) (lf 1130500272888872972) (lf 1827019) (lf 1827019)) (node (lf 8121147479) (lf 6051198665889813790732) (lf 8121147479) (lf 8121147479))) (node (node (lf 11745419399) (lf 1116987273641484332) (lf 11745419399) (lf 11745419399)) (node (lf 1728707) (lf 1135023662652096540) (lf 1728707) (lf 1728707)) (node (lf 7315726437) (lf 1107970730417373204) (lf 7315726437) (lf 7315726437)) (node (lf 8389599345) (lf 91268994875406) (lf 8389599345) (lf 8389599345)))) (node (node (node (lf 11074183301) (lf 3350935) (lf 9076897045045469675542) (lf 11074183301)) (node (lf 131403384938639) (lf 1117009266760155220) (lf 131403384938639) (lf 131403384938639)) (node (lf 130305886871749) (lf 7822284277342989189172) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104396091627) (lf 1130538758212337712) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 95667109314694) (lf 3449251) (lf 130855037943876) (lf 95667109314694)) (node (lf 93696104730989123407855654) (lf 100067235512366) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12544308434414017740820) (lf 1117004865827618892) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 132507057856721) (lf 1130534363923857512) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10478164998020038606868) (lf 100066497314844) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4362575901) (lf 131955623329876) (lf 4362575901) (lf 4362575901)) (node (lf 6241820701) (lf 1098963530625744908) (lf 6241820701) (lf 6241820701)) (node (lf 1117028513516011702) (lf 90169349013516) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 15637733513) (lf 1008901984982138926) (lf 15637733513) (lf 15637733513)) (node (lf 8412634141899923931268) (lf 864777995108745246) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443547845) (lf 1044920335768289302) (lf 16443547845) (lf 16443547845)) (node (lf 3350935) (lf 6789077440436839301140) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10134560903) (lf 3391821) (lf 8560181053094384680996) (lf 10134560903)) (node (lf 11879702701) (lf 1135039058432458864) (lf 11879702701) (lf 11879702701)) (node (lf 61028331806791) (lf 9298276004821570879540) (lf 61028331806791) (lf 61028331806791)) (node (lf 9298240007368016167116) (lf 13154607172) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 5704491029) (lf 1335324) (lf 130855843250256) (lf 5704491029)) (node (lf 9076626847213796245654) (lf 116560312827956) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 65426780905495) (lf 9298276037806919712880) (lf 65426780905495) (lf 65426780905495)) (node (lf 9224480056519836713138) (lf 8707529810309797806088) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 15033958558) (lf 878296495940796446) (lf 15033958558) (lf 15033958558)) (node (lf 4362592303) (lf 918828887084204060) (lf 4362592303) (lf 4362592303)) (node (lf 778319) (lf 936833944174329870) (lf 778319) (lf 778319)) (node (lf 136905775554793) (lf 7674728317161321299980) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1044936280432214152) (lf 1135006070465912884) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 8486466154191170060422) (lf 7527055302971760164908) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638257863) (lf 11007123492) (lf 15638257863) (lf 15638257863)) (node (lf 3375385) (lf 101165002326036) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1138823) (lf 3326245) (lf 9003056024455457079316) (lf 1138823)) (node (lf 130304007577741) (lf 1080969474624847936) (lf 130304007577741) (lf 130304007577741)) (node (lf 128107132035269) (lf 9150539918246993887276) (lf 128107132035269) (lf 128107132035269)) (node (lf 136904835915977) (lf 1130531060959739942) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 13624270987) (lf 3473755) (lf 108863462883376) (lf 13624270987)) (node (lf 1482805) (lf 16912449564) (lf 1482805) (lf 1482805)) (node (lf 12396716465226540220488) (lf 8855337980866691924032) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 131957436235950) (lf 1130534361642156102) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 100615985488019) (lf 13691543628) (lf 100615985488019) (lf 100615985488019)) (node (lf 12953526453) (lf 117660629778496) (lf 12953526453) (lf 12953526453)) (node (lf 778333) (lf 1130533257969762312) (lf 778333) (lf 778333)) (node (lf 136905641074869) (lf 127552476479496) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 12148056197) (lf 864785690951942188) (lf 12148056197) (lf 12148056197)) (node (lf 12953559225) (lf 1008916274136809500) (lf 12953559225) (lf 12953559225)) (node (lf 1876131) (lf 882790749048438804) (lf 1876131) (lf 1876131)) (node (lf 974959) (lf 7674512145478718750734) (lf 974959) (lf 974959)))) (node (node (node (lf 2483134469) (lf 3391797) (lf 7305793441184017317910) (lf 2483134469)) (node (lf 34637770711055) (lf 1117004868713644108) (lf 34637770711055) (lf 34637770711055)) (node (lf 44535388921869) (lf 1116988373153202222) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040943819) (lf 1130517867491098672) (lf 16040943819) (lf 16040943819))) (node (node (lf 112161729912964) (lf 3162479) (lf 130854232637496) (lf 112161729912964)) (node (lf 9002857885867424759956) (lf 100067101294636) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16309199059) (lf 9298276011418640646208) (lf 16309199059) (lf 16309199059)) (node (lf 7584194609) (lf 16846225512) (lf 7584194609) (lf 7584194609))) (node (node (lf 1261038683465875464) (lf 16644333688) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 1564827) (lf 123158993305676) (lf 1564827) (lf 1564827)) (node (lf 2056403) (lf 891797947766325260) (lf 2056403) (lf 2056403)) (node (lf 7986798679) (lf 7231790286609372577804) (lf 7986798679) (lf 7986798679))) (node (node (lf 15503515783) (lf 1135014320024813612) (lf 15503515783) (lf 15503515783)) (node (lf 97926681079912863791333380) (lf 9297933719155262193694) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315693637) (lf 1130494776001740822) (lf 7315693637) (lf 7315693637)) (node (lf 8389533761) (lf 101164599672846) (lf 8389533761) (lf 8389533761)))) (node (node (node (lf 1105927) (lf 3547567) (lf 6789194542823244169252) (lf 1105927)) (node (lf 8781505959783715651726) (lf 1135023662652096579) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 114912724033677) (lf 7527172400960118521908) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104127639725) (lf 1130512370469748792) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1204243) (lf 3416479) (lf 8781713136357328388164) (lf 1204243)) (node (lf 93696104730988573316399126) (lf 11677581358) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 134704470319253) (lf 9150548943038434689100) (lf 134704470319253) (lf 134704470319253)) (node (lf 1085498367919587536) (lf 1071986464089030764) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10551816850382935736334) (lf 112163272884252) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4094009373) (lf 131955757547606) (lf 4094009373) (lf 4094009373)) (node (lf 15101305045) (lf 698139315632504846) (lf 15101305045) (lf 15101305045)) (node (lf 2039929) (lf 91268860657676) (lf 2039929) (lf 2039929))) (node (node (lf 12416491657) (lf 1135002771931029550) (lf 12416491657) (lf 12416491657)) (node (lf 47834058006599) (lf 7896107270340352737310) (lf 47834058006599) (lf 47834058006599)) (node (lf 1892455) (lf 1130534358420930582) (lf 1892455) (lf 1892455)) (node (lf 3547567) (lf 6789140490831622602772) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11208351879) (lf 3408207) (lf 135250937036836) (lf 11208351879)) (node (lf 16174686383) (lf 1135043453861691459) (lf 16174686383) (lf 16174686383)) (node (lf 52232104501263) (lf 7896107283534492270646) (lf 52232104501263) (lf 52232104501263)) (node (lf 9298226494919463764140) (lf 1130533261996294212) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 98966046916740) (lf 11544059948) (lf 8781713142954398154832) (lf 98966046916740)) (node (lf 35737953558581) (lf 136351522422836) (lf 35737953558581) (lf 35737953558581)) (node (lf 12618104419007622332438) (lf 1130485978969063432) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 68727597867061) (lf 82472499068936) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 319523) (lf 864780749256523806) (lf 319523) (lf 319523)) (node (lf 4228309023) (lf 900818886352863260) (lf 4228309023) (lf 4228309023)) (node (lf 15101321375) (lf 1130531059349127182) (lf 15101321375) (lf 15101321375)) (node (lf 136905708437736) (lf 108861046964236) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 11611234443) (lf 954863187500105782) (lf 11611234443) (lf 11611234443)) (node (lf 57729259987013) (lf 7822230229749414133804) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911015) (lf 1071946881670430756) (lf 16040911015) (lf 16040911015)) (node (lf 3391773) (lf 7674728321559367811092) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1204363) (lf 3309863) (lf 90170020102166) (lf 1204363)) (node (lf 8707709976289488486564) (lf 1116998268757762112) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1044949476249747652) (lf 7896026214343152943150) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16175145189) (lf 1130534359494672422) (lf 16175145189) (lf 16175145189))) (node (node (lf 24740957888523) (lf 3375457) (lf 129754184122416) (lf 24740957888523)) (node (lf 64325255864341) (lf 100066161770526) (lf 64325255864341) (lf 64325255864341)) (node (lf 132505178579145) (lf 7896125303430559924288) (lf 132505178579145) (lf 132505178579145)) (node (lf 7584211053) (lf 1130538759688732742) (lf 7584211053) (lf 7584211053))) (node (node (lf 118208171532423) (lf 639043) (lf 118208171532423) (lf 118208171532423)) (node (lf 1116998273120780468) (lf 138551351017536) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 680011) (lf 698136016963354636) (lf 680011) (lf 680011)) (node (lf 134705544077493) (lf 135249057988616) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1368103) (lf 918841537910636588) (lf 1368103) (lf 1368103)) (node (lf 1597507) (lf 954875276826345500) (lf 1597507) (lf 1597507)) (node (lf 1892515) (lf 936833944576983060) (lf 1892515) (lf 1892515)) (node (lf 1024097) (lf 82472901722126) (lf 1024097) (lf 1024097)))) (node (node (node (lf 4630814725) (lf 3408183) (lf 114359276273686) (lf 4630814725)) (node (lf 91277957943850287122169870) (lf 1135019269370642508) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 59928820162573) (lf 9150666020136072118318) (lf 59928820162573) (lf 59928820162573)) (node (lf 59930564993069) (lf 1130531061630828592) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 9961593097067773902854) (lf 3482023) (lf 108864805060676) (lf 9961593097067773902854)) (node (lf 1499191) (lf 11543363628) (lf 1499191) (lf 1499191)) (node (lf 16309182611) (lf 9298113886230101524552) (lf 16309182611) (lf 16309182611)) (node (lf 7583965233) (lf 16846274670) (lf 7583965233) (lf 7583965233))) (node (node (lf 1269787) (lf 16912449603) (lf 1269787) (lf 1269787)) (node (lf 2056371) (lf 14227767374) (lf 2056371) (lf 2056371)) (node (lf 9224371956932425629850) (lf 10403020812) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 136905775538359) (lf 8559955859918876213260) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 12416508069) (lf 900815587817930787) (lf 12416508069) (lf 12416508069)) (node (lf 125907840344261) (lf 7379508364282998194206) (lf 125907840344261) (lf 125907840344261)) (node (lf 6778560549) (lf 882790749182656534) (lf 6778560549) (lf 6778560549)) (node (lf 7584096321) (lf 114358739402766) (lf 7584096321) (lf 7584096321)))) (node (node (node (lf 4764803079) (lf 3293509) (lf 9002803831672416895012) (lf 4764803079)) (node (lf 35737416622125) (lf 1135024764781297750) (lf 35737416622125) (lf 35737416622125)) (node (lf 130305886822541) (lf 9298059832039456702516) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507057823917) (lf 1130531062167699512) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 14161207443) (lf 3359103) (lf 127556637229126) (lf 14161207443)) (node (lf 135802102669463) (lf 131953073193006) (lf 135802102669463) (lf 135802102669463)) (node (lf 134704470204565) (lf 9298276018015710412876) (lf 134704470204565) (lf 134704470204565)) (node (lf 1085497268139327664) (lf 1108016360619688046) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 10671546511) (lf 131952334995484) (lf 10671546511) (lf 10671546511)) (node (lf 12953559213) (lf 136354475212896) (lf 12953559213) (lf 12953559213)) (node (lf 16980353237) (lf 1130494775464869902) (lf 16980353237) (lf 16980353237)) (node (lf 8121147497) (lf 9002803818478277361676) (lf 8121147497) (lf 8121147497))) (node (node (lf 15637881009) (lf 918833290969448500) (lf 15637881009) (lf 15637881009)) (node (lf 98531217821732469624815622) (lf 918821190637289502) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047274535) (lf 747687708499165220) (lf 7047274535) (lf 7047274535)) (node (lf 3227913) (lf 6789149498030877360148) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13356032135) (lf 3244369) (lf 108862791794726) (lf 13356032135)) (node (lf 132504104607917) (lf 11677319196) (lf 132504104607917) (lf 132504104607917)) (node (lf 1712209) (lf 9150503894947532996662) (lf 1712209) (lf 1712209)) (node (lf 7584210991) (lf 1130537660042870852) (lf 7584210991) (lf 7584210991))) (node (node (lf 954862087049461892) (lf 13087653934) (lf 135255500439656) (lf 954862087049461892)) (node (lf 66524816023607) (lf 112162400469046) (lf 66524816023607) (lf 66524816023607)) (node (lf 118211661586583) (lf 1130500272620437512) (lf 118211661586583) (lf 118211661586583)) (node (lf 112434528969722038816768052) (lf 91268592222216) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1368227) (lf 954849988058832926) (lf 1368227) (lf 1368227)) (node (lf 516127) (lf 1135006070465789980) (lf 516127) (lf 516127)) (node (lf 15101321425) (lf 1098963530759962638) (lf 15101321425) (lf 15101321425)) (node (lf 136905574121656) (lf 8560226075896518934540) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 8633859947400709554314) (lf 1080963977066709046) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729259986953) (lf 7527136367765052981292) (lf 57729259986953) (lf 57729259986953)) (node (lf 9076870068535266164902) (lf 792724804284579878) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3522845) (lf 108861583835156) (lf 3522845) (lf 3522845)))))))
set_option maxRecDepth 524288 in
private def p34169 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x49f626f82af0e4d49ee0bb805d23e7179c8f952798c6219ca93bc40d0c5949d61d08033077149ce36185eb0d2549c627682bf025149be3619170a4db1b8c3a6526b8d861a4a8f0c7f71005216e8f0885aa4d305dc2f382cb0351499e0bb85e90351499646b88a10af9498e11681a68ea30e8c0bb85e903520f7c15f84ed0ea1498611480d4a4bf219c92c81a6a4bb012405b525b8d5e181a91fd23f1041496644e881ea4af14bc2315255842e117c05852538b5e182a928c5f30eaa493e2d08698a49b182c1ee924ba39e229a924c22f034d491e2d087208a272d1c33e8b628a2314442968512a48b01fc8b75243896a143a920c6e30b9e16aa42ac3a910a9489e1659226a47f213c4578606a47b0e6c0b5523b8bca13bc1ef5239913a1f82178c5f900e60fba177c2ef06660bc291bc041241547060ba91c0a46b1c841468678a44f05dc913523382ee0b0c0d491d50c1948c60bb822d034e48be05e922d903a1fb646487eca45700440068122a453003409252278bbe019c0d452258dc61dc43a843e987560fa215ec07907d903d60cb80f505730af419582b88257105c2e2862c824f04ac00c81268e57036407b47258df61bdc5d646798e56164c39246758cf2164433a5223893a15642364825917e2092657c6f70df232ba910c5dd0c15487e2e9819c89ab135429f521d8c621a4290dc6e30e4506ee1c4838b037548661c382e8a42f03640925215909e22ba0c5c175006e08340c5521381b203f2908c6df241f18c433b520d8126032a905c09301611d4e37187268e9f1d3c2cd8752a41305fc903c5fb037546ce1c191b2a40b0ea42ab855907a5480e475884d864e215c42648e585a22394420c8cf1081480610f822703ee02ba8ffc74d0e960b9c28651fd812602ba8fdc149015d47e625b86eea3ef024c06651f5830207dc01451d980be47628f9c2c3035147c62f483dd87460f72460d1090ed242ea45dc3a300d60f7a409c813117623028f7c75d216547b61978341043947ae02880f8a3d305fc2fb85aaa103017402f9080a3cf1a543ed48cd87fa23328f2c32f0a7d478e8f18af90dea2bba8f1c6f70df22d4a407c089101e478646987dca3bf22ac418c8c91061477630481a723ab1a54453482d91a220b2466c8cd23aa02228edd1cf10f547661d183dd23af022443191d591a21f6a8d2c0192349474e0fa82509ccb399414d8dac910b233c44251d18b561e0c374853e919b0e8c0bb881910c606a439983de831f05d48a5818e8fa31f4446643b787420eda8e7c8d110c54736295853d08c9472e0ba818aa39301bc04751c784a21a4a8e2c5eb0c591b963c186e4a3870e842d98401076d1b96372853ea3830a6c2da803b031946fe38e8790816f036407c40b38166003c05b51bd8aba0ef423251bb82860ddc0858158a373050c1bd80bb02b546de312849f0dbd46d638c87070b5546ce0fa827104ad46c63c0855f0e1e1e523c9c4f511162012080c5610f2503ee3c087910f261b8c2e485aa801303ec0088100800b0024002843d014d1f1e02883cc8f8b002c3e387c4a35f18dc21843f180fa0fc23f9c8cf0fe50fc61d585090bf20fc28d6c5c5079546ae35385d90c1913662da818a89a7134c26c853ea35317ec3be51a78bb21a8c30651a5803e03328d1c3ab082217bc1f751a185120baa8cec15f233a032a8cfc05101f9467600f8124a3370d941b3819ca3332344453519781b204a28cac3a902fa014c0145193896a14fa8c8c40d22e5230e2e5845b07a522de46888b68f971f2c461518f89fe14fa8c6cd7d1af614fa8c5c40b22f946262e98053079d461e44e885ea30b057c091801f0195460e469880ea303057c068517f882245ce2f7917c902f057c8b947cf8f9e205a04dc14901350fae1d583eaa2fb0eac1f6517b8bea17f4129516f875645ba8bcc193005145de1c1839ca2eb1f4c4035173819a007c09151718c621a3a8b7c5fd07d945b60bf81ba81bb0374091516b81b2048a8b4c1f504de095a8b3c55d09c545962fc916387560fc28b0c3ab0bfa0fc28afc17f0bfa06ea8aec559093a11928adc85d0fcf23243f3487591c221d2459c8c9116545663718720a2af156423251558ab6454e1b291518f021e4a8a7c8d310b52226470888890f31fdc45047d38fa621e2446c8a31119222e3e8888aa29b09d41ce514b90be227440a514986be44aa8a3c839119e1fe28a2c31d0c561df28a1c85b11a622a2886c145029203322c6c58d221a22c28a0c6310ce144fe41c88cf11b144f60fa8252a27717b4316513983ea19ac0ca821ea26f166c2d0868ea26b163c2c8868e91b71f5446d51338be61d3245ec7d3117944c6179912f8676096a896c18103060d1a895c1f5044544a640c88d110b1446688c8b2aa24f0cb4129512590a61fde46b87f6a24706441b1821c906f235c41b5121875a0ebc29f511f895e13d288ec1f506c60d1a88dc1410aaa053a88cc26515751f663ec888909e9229614382d090ab173c1e84697901a1a56468881881a71a542cc869681a3034400b80d28faf1f5c42a47c38f8622942c648e7847e239c414c8bf1051209e4708826a22f12d42725115832e07aa46ac8d711a9444e03680cc9003238440048099146202246fc8e111bd444619582eaa21f0d8c10f510d91a222923eac7d50ff9442e56480a31675) (ReplayFast.packedGroup 6 0x11c0089071024a04a40aa82bf1e4a01bc0f081cf01ea11c47a6cf4d20a6416c0488063045a4c0a792cfa907ea3e9a07ad2cf07ea416482885e90185029e8e48041008e00ac008806f20e204a415f90692626029c7d68fa91e4a3e9c2ee930110b2453c34a88a924ce4c247d186bd038e3e92053d31320e201bc8e480470082004409490690086029c2388b22814f00ac8378f4d20ca3f64048843d260221743f380a701da03bc5748b25061a0a2415980f520c20d7438b8b0f06122cb2989c06f07d54c468a19308a61f4754984506987d641a4837840120c94c362ee83dca593018c964530b8bbe069a984c5b30c1112668ed84988187018c11681a7245a030a8f8d1f1260f49649335305871e4a5a981c0bd245a068a967cfa91e9a0244829905b045a018c96780c101b21fb4094881d057e068a980c43d23854be63bf86e30ef941a61fd83f520d14bde97c8fab20ba41542f4822d24e349c48f852e98b621da430752d58b960f3a967d05b1f52414c7ec8f4d02ee08b40318035012203043f587ed103a068c0d382bf0b1604a406b87c4a58b4bf42f4822d24e1471689a91c4a54b17ac8b85289a0da0fec839527190d220840d3525fa0da0fd48335241857e049a91dc5fd07dd48ce2f783ee8ea301ac3a848cd8bce2332918d121259d47fe2fd91fea3df018c91851dd8bbe48ca8dfc04925d146762ef91dca30b177c96251398bbe4b52470c5e124bd235e03a918491a701d48ce481780ea205a468c3a925ed233e03d927091930164964464d8d42193245fc05d24c5228e1d49240913b01ac944489b874648ea44cc06b2549225e3ad91ee89b305d426c48578f0246fa0a7c141029d055e0a1815682b7050c0ad418982ea06220c3c175030d06360ba818c82a305040a841538282054a0a5c141029505360a0814c876b0e841da43bb87420eea0aec14302b905660a18158835705dc0d541a382ee068a1efc3a307bd069e0bb81a6834b05dc0d2484f84de44e21f0c3a307c1202e42b880a8fff215c3ff484b9146212a3e6c84f0f991f8e42787e28f9322743e44867913a219a438c8bf10e121ae45f886a9073233c41c484991ae21223e0c8d70f8121be46b886e91232384448483d91c220f243fc8c910fd1f9646987e48017234400545219136148244ac8950a41224e44b852091232244290484b91321482424c8930a410c9e4258326908f212419347c1908e0c9a005c7c100151f263e4800a8f9b1f3400552ff8b4219c297ec5e900d611c41ee52fb8bea0fa2954c0652551499e035926685e30eac17842bd87560af20ddc17f0375487e0be921ea3f31e0c8fc418b8b72062a8f8c06b23e146be1d691ae82031e0408051b98ae246e23e3c3a90f8d466e0be919a91870ea446151ad875246b2071c14701c51bbe3c186ee83ff06040ff4431875a10c20cec17d03390f361d483cc87a70ea41e9463b8f0a18ea3c8c7810f211e3e3c0878e8f1b1e043c643ef87560fba14ac183052913061d784c082cf05140b347958f021e521e7c3a9079d0f2e1d483caa57717e495d515f80fe457a8c4c3a923114be6032806b1f454bde22b83cea5eb0cec19a82eaa5e712d428552f18d361a3a969c06f255d089e2c386888353177c0bb92d303510886110832d044d4bbe2fc917ca5db01cc04752eb80e645f2974c0f725cf007c05652e580e646662fa917c85cb0b940b081229033177440c9199244111762e5845c8ffb1ff419388a310954b8e3188698a4e30364971486382be032a410c84f104120660bb83a31032218c0d4927107bd4b8e1738128a5c3010c8e44247885e11a2121c24704854b7e036808ea5bb003c06751dd82ee08bc35391dca5b7475430452d98d76182296bc6e30ea94b563b191f325a7475430552d1a496182293ec42922f9220e46b8882a44b1dc493e5125a24a0e4216ec5fb05ba4892967c6e50a7e037c26044db81b614fa26ac4db09a90ee61d083b8a59b05dc0d4529182ee177c948525f82ee4aa411d925ea40f01ec0bf82e7240d4b2e02480f6a49305dc92452c98bbe498a963c5b30bb21a9c30452c58d761832932d26511054b0e2d88765244149f637185cf24f94b0603f9160a57f1e2467752158fc6485430452bda42a1f8a942c5af0d661822281c50325091f863f08269113a20ca1f6c5ef07560fb295dc3ab00fa14241f743ed87e60fb295cc5bb098e1bfa3f4c8d10fd122e646488b88c9b082c2db84410c994ade4168268a56b03541148268a5670fcc047529782ee4a5a958c15f02494abe023808e908b23844228326a4ef17bc93b526382ee498a956c6e30e954aae2e086310d8619ca954c5e108f20f72953c36505654a961609266a5470eac2f7841507d9217e39d885f104113ae3a282ee89cf139c29284eaa543010c047529f86be087294ec7450a210f461d483d0a53703043f68864a53314d4297850aa52f069c135882d905a206294ac32d04a14a4e020808ea5230b040d4445d8752013422e528f862e05aa121c243068d47ce0bb91f28c9b18bc326528d82be0332945c59d0b3e00a2944c3a3059648ec9339259a4b2219a943c3ab0b820134206845d88be0f3a228c45d08a214fa93bc5c524ed4a1627e853ea41b057c90652838452033a940c6e7068d49fe361921c90bf213c46547cb8f96217a463c8d1118d)) (q (ReplayFast.packedGroup 6 0x32fe63e8c5f198232fc39881150df2413a9e4c333056d4f1e215847ca78b039415b53c38cc645429e0d17508f947c62f991f0a4071ce41439202a77f0df41bf8bb8a77b17cc3a548d98bf20fa241dc3550df603cc153883b10721f5446c81530f16027431e8222a77703b40a7513fa27e0a9a9dcc335043d4ede44284c8a407480c3cc53b58706095a14cc29910894ece1a8854b014603cc0a953b1a75a054a9d7c447275b21c43fd488d911a23a29d5c5f925d54ea6218853ea74f1fdc3f85397843a07e4337502189ca138477ec05125a933360279396982706b41284ba7982633340518ba69deb01f41f54ef3a0423bd403580691de53bd68108efd00ce3bd2810c05b00ba017c81053a58b7e4cca7d2c4151f494e8e06c9194a74317a40d3539f901e4cca9cec7570c194e6e03b9160a733043c933539781b603da423c031101e4dea1bac5df00ba4c2c966828706ea08fc4148846a72b177c2da86bd0c114e4e03c9198a723057c0965289898e4a22919c4ed057e48ca9c7c5a10e4d4e3604881a3017a208e08887c4846f16d401885df00b21f743ed91830d2a13640c688c926164b341438351046608dc4228823041d4e2e14d8186a6d7174c9b553898d9204aa9c3c3470dcf1b9c14a5385a4724db29c1c04d07994e060449239115a4dfe35d9308a6fb14148b1537b8b6a4cca9bcc5d300a60f4a9bbc83104d14dd62ee83ff00624dce2da9368a5db1a6c97653718b421644393536f8b6a1764353932726654db6016805901114dae02983d0a6d348540445367889614fa9b2c40b11a14d8e15580f6a5a31764352846f25a14d8603a928ca6bf171420b88d09f5b01447d648d1809a23429aec3b9076e4d6e2a584af26b3111c4388892a6af171499e52498bc649229aac5e3117d4d3614e934ca6a701f48b9535188664d3e2df83b6a67f17bc99f53418bc600b49a0534d8b7a0632792c5bf1e494d2e2f0802d08de47629a4c42d0c754d1e14482eca68b01d4941486380ea218a9a1c5e300ba4d0611d808923ce069a99fc41105794cf620683cea67715ec0b9533982162c0296ed2dd011d4cde35e83fb0c114cd61fa8060a5a34b441ee5333806e081c8e55331807a0a6c0c6532f80ce0b04966532d8d76181a995c8851129477e13491df0c194ca6291850ea64f460c4548608a64b01ac2f49248a63b01140474b27964e04345505311866a088a951c073254511b6209808e88cf119c293846ca53717a4035822f08de49c2941c5e900d61a5494181a6a2c3093c2fb916c9f574c4498040a78e0216aa002cfab000a073c00281cb014d418e1c0839c81eb00e421e849710fa21ec8a791cf01e9418603292a904624a6a053d161014e4c74032907108e20fcc8319060a6470a241595321852247e28b0d16120d94c7e0fe85aaa63b071c002531b89be0f4a830d05d20c241ca98cc23115ad49362ee85b3249941862ee9060a62f16643375161800a01c48b0531586ba1caa989d1430c094c3e38b84e0a2b716dc0488039041602a48ad83b6a5ef138407e52c58876470a831d0730ed6418a948c5770b0549562ac8582990315ec0b64be597ca042c64051f1a26e1d52894c55b0f1941562fa9162a0a7019c9484865855e138242ec8910fe9001605383f3000a10540f0905520e23eac82e806120d900160029072817f155c271406180c64b12002cfab20e2029c00283f300c202fc05383f320e2417442e92c880c30fcc207806120a902fe829847125ed01862ef905d20ce4b2435e930e800b41cc7d58005014e41c482a81dd10ca418c03083f3058202fc833486583ba0fcc207906300c24a4442ec81f10ce4bf483640059f56407c053885d083e217400280a720e64154045808d07e641c4061906d08e24bf48f891cf057e229c094801f24aa41d42d786b10c11217600281dd014e022c04683f3081e418c838907320aa018c2ef90670b6602fc15f83010252182c00f80d9115221747ed914f007a470a42ec433087602c410b9074817f16cc3b581a8800b029c838800507e641b482a80bf1e9d216631888a2817f018c048847125fa47c443282bf0fda049c0aa80be800b029c0459071081e419c00280d902520afc82a8f4f20e6018c2ef930122524b32002c3a120aa3f6c7a7907302ee018c01a80912602216442e800b0fce039c00253038b621da4305530180724c02976c76b0c194b3e1ce832b05d14a262dd83b8a4bf497c5eb810b18ed497e087810d178548ce966925907bd029e7d58fa9014e41c4591847120d947be2d886b90c11477604891eea26316cc8ce42f386520bca837c0471fb317141e740c38bbe17a483740a7a0e2030c0538faa818701c491d81cf2511029e83880a71f52078c94440a7a0e2029c7ec928903c2417480f806120c641b423890550bd22264061881f20d3219c08683e09fb33f64832c04725d9418635e83dd2496183282dc52d0b0541662f6876f2559414643f885c9fb3497c039923320ce1004839460f879e0f342e784e48c1b183c2c2860c9f5b137c42a4fa980e60faa7d3c76323b93e9603992329bdb37ac6f6853e9f470e1c8984f4d8f92207a792c43d076d03d61db858507b9029e03791c9002204a415f812502aa029c919804120e207840e780f51e4a11c47d54f259e9a3ea207acb2300de029c91991c90082) (ReplayFast.packedGroup 6 0x82c4a5832f0682088c29e81470a5605246f79195009e065c0ec846b1c82110472881351b2d39065b78bf51c3303b46d0485b90b602226f9c149028a379612780d49af311048ad48b5916a461c1db4d47a30620ba68ac441157925b61a0833712da33d6886825697df0b6c91549a3828e051409a812f1bca36cc16d812292db25b44d18dee93934af404449a39a7e25b475e862f1be61a842dc818b102222cc418864b0f4209b24c9c23104d125be06a918c92db0cbc1a082230a7a051c2958149232a11ac4b68e791a9611041058abc92db14ac29e8149028e4654235894b065e0d0411186a1009e01140a48147232a00ac0cb8d3f041625b46818d9712de3814416c22f0bc60174134882d034d25be0a48147232a06fc09a8e5092db082c22085b70c9a2fbc5b78bf5116a08bc8c383b7077603cc6c68cf5038610146d2494b865e0d041118147066e05244b6896f02fa06148ca943700520eac4c9894b041650d46a58d331a6e34a4a1982530d4208bc6a189d103b618a467883f91389252e1d5852b0a7a11ac1a083371a8e3b5c73a8e911346094c70c822f1392028c4a549a38bc200e40e081c31a2a3b241fc805f01121a9c95e930893270cbc1a0822312de05240a3817d11f600a24b7c96d065e0d041118147066e05244c989a312de094c0bf80291be623ea4b7cdf302920514a18896f1dae08c40658d7892df50c40a4814501aa051c0a489a102fe00a41d4896e9be737cca178d469347264c4b6832f0682088c29e8147066e14ac0a4846b075200a40bf8253133a2684a188df31346351a6f9c207041637ca4d0c9a1046208b470e49a18a7a14cc29585391aba08bc8c6499d8292051406a499392da0cbc1a082230a7a051c19b852b029205147208d2d1c8a37844ce820d08d60ea4014817f04a637fca18823b01aa35824b6c32f0682088c29e81470a5605240a289931c8234b4a1b8de1041a267423583a9005205fc2cf896d1bfe50e40c58e31101a17a40358695034e08a406a89a1017635824cecde1041a051c0a4899d087e110471a8e2d075200a40bf859728760f3aa1bcd2d1c8214f40a3852b029205f48ca802908d638b4220891a934734a468f8d25045a0824a18499393260cbc1a08223286e051c0a489a30412082c692817d288a00a2a23c471285951161058149028e082469291950a5614f42358d2906820cdc88682511a3e51141168647139151166948341065e0cdc29582511a3e08b48a889d8a883479c04449a3865e0d04111943713265104295853d08d644344d1499d828e05244ce899f0051510ea21843f087634caa21cd3b088239b24d1c341028e0cdc0a4814504a250c44b78029134225b4a21899c92df05144d1899f12de510e05d8d670882347aa20c32f0682088c0a38149075223dc014543f8d2650f688682509327051c0a48d47132600a40be8df3040e0cbc1a0822311ed50ee20b841903d150e68be840f081a07a24c9c32f0682088ca1b8e191a8e19ec0a4814507520eac73a8e91007217a403589931be6081c2df91cb287220324c9ce1907563a4403585e9075239d401c8149028a264c76481db1a2a0fe404487db28731a549319438932738641d58e9100d617a41d48e7500720d0409f833707ee16cca1d918710ce0ee41db930107ba0f7c2a58439095e15a4424887708fa02e411682511296028c4c9543b80d617a40a48145103e4b24a1cc1a724c235e2a1bc147029205fc01483a9075650dc6a38e751d2200e4a1c8df30382070c68a8ec9080a4e0602f85dd270150e610388faa86f50d410488faa86b0eac1d49435041623eaa1ac1471a6634dc69285b7037e07040e18d3119e2350c01984050d66177430488a9229e0ee4261813501f23482a19cd4b1a8e16bc1978341044634b40a38337029234a4129822f28620824692817d232a00a469983ab1a6e01ac1fb919ca863051c0a48993132200a2a17c2091a4950b68868d1e90af157c1b288568cbb028c0a846518ca219742d5542b875e0eac2865417890615140518151275a505aa14c5cb0b921382a13c5790e8a048428754258f0a18dc29f54238a924eea08fc119023e00a2a10c56702821524424541f896a138aa0ec2b10a3d506e0fd8256a8330ea41d68462a82f15149f354158cb6193c2d5471b8e121c6c2d554138b36163c3935411885210842f79162a81f198423550c58a6a14bc2874f13a18a3c4c1fc90daa4f31b1493c540d8c6610c2a05c4af0999501e1a6825f280d50262d087288a3f17440ce44358c4e1df212cc51f086a132a12ac259066a0952a03c1f3041d50163308462a80706b417754018ab64542473c68711ce1e629ffc6fb054d4ff61b09150a7f7149428753f9a57648ec17553eb86ae4ecc37d87ff11ba4faa9fbc79122a24e3e2e4938f0ce54fd637484c0a7e7080c151482b8e220ad211fc23f101220aa9f8d3eb11b6054a9f7c1ad04a54fb60f98261041d4fae32385510f150a96192820305494fa631381eea7cf10ac22353e58e221e429f1c18503d14f8632f86530b554f461b393d0a7bf0f5428553dd8e8a143a9edc52f08d14f662e583d0a7af0d9c9eac55b0f214f4e4208804a7a3156c9e153cf8b9e0f3a9e6c7ff110d05762b880bb02b94f2e0c882b4a09f12d42864cc18f3e1e6c6614cbf8f3632fa63bc73118ed))) (q (q (ReplayFast.packedGroup 6 0x19cc33a859912da04aa5f8ce39102a252c6788d1906820cdc5f881c304a6076436781c319f608bc680832f066e0e74355838f18552fc668c86cf17e21b3c67c8207039a34041978337073a1aac7484bf199f2081c68c8341066e33ec129822f0d562fc2840c7750f21205671c894b0c621b14a2491b1102a170493c8433288a070c8408cf119f2340c10393a5006e20443f380a91be633ca840c94b0c621b14a2281c322fe46c49c0916f21014e06018802d1a4942060a481451296170493c86310d8a511406681c3086646c471c908100be4e046f48d33040e02246b387dd0fca02a29c0d08100be252c31886c50b8249e4a2281c3086602243ee914f076e16fc6f750819296170493c84330c621b148bf85eb236239a469b908110c20edc2df8deb038650fa840c7e327024db44ce8d6a902b252ca2491b105ba38e46a18d111ce600b48408df1274a16fc40a923928724e7c9b6805d1aea37cc70a543987e60fe48cc8e8ca1033444a1c944f0bae17d42fb90811c2a02243ed910d2895513e31886c50d1d5136027941ca8971a5445f8d74a8930b7475a894b065e0d0410e81c30d8a18c4a22c5eb287f0d0419b943ea87305240a3919507e64664a17cd0d22df39bc1fc8e889f57101c75042dd85ba0fcc7d58d0d07fe3a24300916e9f570b746868149028e4654457c4051cdd0b7616e8d0d1c7250bc69f8149028e4654a1b88af0fc644347d554379d7a4b1c73752d980b235c27d5d36d1ae10b7616e894b1f564b62a19c69511914e06016936d011235ac02e824f1c114b663188e890ea317d434742dd9a1a38e4a178d3f005a05240a391950bba017c04487db24721a548e788ad22b613b49c092d90b6239f435d860d0eae50cc3b5875f1ca23a042f9875105ba381296cc5dd25b14e066868e391a7e00b49c051b18b9646c2a17ce391a1a34fca1b8deea2df45bc0f45161845226727d5ce391a1a1a6ca178d3f005a50e47d591610bba4dd48ec907108e24dbe8868d5aa2c3180429e85330a5614e46f6884726de017402c805b1d2a38246b58dc322c20b6c0f7543b9cd24dd46f44fab805a180429e81470a5605248ca846508463eac7348e6d0bba4764a18c471221a359a7d5c02d1f563a142ee805f28613eae0be8147029210f47d58a29172617740148197009e315c0768d9aa873343471c942f1a7e180429e81470a5614e40a483ab1d4250dc6f7817d232a00a473784650852013c21e84e31b422e4c0778cb8a86f211c9b7805d00b23af47088df31ae150d62d08676a8671d7c3b28e810dc639f2a18c9c9261150be34d8d0d1c72252c362942f28614dd602f9374a863051c0a48d3f1d7a3a2401685d926de017c6f78089232a48e473788ad261150be4a586c50d3638e4686814702920eac69f8ebd0bb24dbc6f7817d232a00a4737804f26123684456923926da04bc6b8928d1b954da6035919ca5170244830c47920c14856028872aa363115493c5187a30e17dc2f98e24a30f3b7c2fd8e1ca2b7017c1ef4ed78c6247a2764c32f066e05141ce816a90cb051c295853901f2219407b4ec18b963062720c5b30b6a38b40298de0983311541e74c0f8e1e1e42600c14702924a2a5fac5990ced2dbe3c8867492db1c3c272494b9c723ae44a5832f0682088c4b685390a56011c02184e30a7a11ac69f820b17ea11046078da101de2dba5fac0471cdd2dae36484a692db25b468640a9812202a24b6cd3f12da252c015832f0682088c5b58bf51802306468a8d79a21a35d268ac05f0d6616bc1ff85dd26d1306602f83a3041600ac0488c191a2a39cc02980511be236940ba818b101a204400587e701ce029268ac3f91af1306635985af07fe177490a936c980300ac600820b1d1a1acc60c881b105e09a41148d1500a2366c4ce8d6b2592382409781350bee45b46e182db1ca9345629e852b08d634547344c198b5e14f40a385330a5614e40a4914f2306062c6f691951cd2110420283b6980314f429585f522fa0fcc205846b180244341058d151acd30066bc8e6e97eb2dac105894b065e0d04111853d0a5611a48ad843f28863a9402986b320e205d49bd880d102220c41348229133a35bc02c8ed696d7082c4b6894b00560cbc1a082230a7a14ac19e8e41030a05d42dc9333101a300460c84691d820e8c02f939f07f20ff47368ead00a20aec6cf82a116d62fd405080e700153b0629e852b08d216e499988110fce20340ba820b00560cbc1a082231d820fcc7648ed780562af453e88f9087e510c05080510016039c6cf4ec9800e0164054843f1dad3b062dc9333102a48e440887e704164e7c9b68007015210fca218d6f1d0a10349c94c199c8225b460c894a9bcb35ac6f28e0898331b24295832f18021e54105834104463b0435b8789183130062dc933310221f9c2f5820b00560cbc1a08223066e170c60080a9000e4e7c1f9915b0d9218b43ba839d1d92396a8adc20b065e0d04111853d0a5611a455e4e759d120ff47504c018b7200ac1978341044610fc73a8c0107e6105c206939f00be3a12600c43f041630047504ed79ade4e4c7424c01886646b42f5832f066e1b24095877523620e7435b8c190f42300273ac4410b8616e42f5820b065e0cdca2186c91cea18b43ba839d1ca23b2635b8e91871e300273ac3f308224e7c02f8e689c83) (ReplayFast.packedGroup 6 0x87467c92ab040e33ea113c94b1c720b7409582df013e14f40a3852b0292099c6788a2919f246542328d03044e4aac361817d028e052435f8a3522f1089e68383f5007205240a28d190d5a11bc2f0928b1af233cc43e887b01aa453c45b8229044e0eda514c267065e0d040c2821d19e238e410382df1a0e28a467dcd1908de2afa514c32f0682061410e8cf11c72081c4a582dd02560b7c04f85c1028e052431886c30bd64aac33891cd1e4a0ea44cd83c1145200a24cdc32f0a5618b484081e484cf04ac16f8e7504cd264e0a481450d5a264c13492611ad5099e71c812b05ba0b7c04f8267133634da619c46f1a95266e02f81470292266c692919517e234cc04487dd229e0edc2c2944723b1266e02f894b0b8238e41a0832f030a00c410e80890fba1f6c3ef914f239e21fc9a78d331af2352c31886c3255619c47928d2925fa50b2133ce3905ba04ac16f809f129614f41a0832f0a5600b41338185186608744cd84651cd24aac4f0d34b1cf1266e67d8267065e0d040c2821d157a0ea41978341030a087471c812b05ba0b7c04f814702922784014899b0c5228a635f89a893c30cbc1a08185043a0f0455d42679c7204ac16e82df013e252c29e8341065e14cc295853904ce08746f6830580be00b42e0934b011237dc3ed86310d864aac8e7914a84cf33ec0168e390256252c16e82df013e14f40a3852b029246542328305038607647048e5500ba02243ee87db0fbe1f9434a8831015249241334305805a017c8eb805f0a7a04ac2958149028e46542328cfb005a38e416e82df013e252c680808926961f743ef87e5106202a4133c1c302fa051c0a4896f0c621b0c2f592ab0d26064c0c88229005227841338a29060a18ac51d496f8a7a0d0429983370a5614e40a4814504a625ba6bcc6ad08de125a680c1c303b2380497e910d1ac533ee68087db239e1a543ee8e39040e0804095894b05ba0b7c04f85c119f635e49a58ec91bee18c436192ab229719c48e68f251bbe4bf49b74f25875217ac0a3832f0a5605240bf91e900520f048b0862c9d934d2c8a78201005a14f40a385330a5614e40a4919508ca4aac73c83b70b0a47642388ea1a21a46326bcc207040214f40a3852b029237ac8ca846525563a549248d118386382267dce3902560b7416f8cfb013d340671c820702560b7416f809f144e33ee02f805d1c12070c6f54b939caa04d46cd4a27805a0222074cdf703b2398204fc53d028e14ac0a48d431a223a94746802d07fa0e8c02f8cfb1a02081c6f8817d232a11942118e731726289c514809f0052013c6d280e9076b1f7404440e9a29e1f1407483b49a03350c6888ea51d1a33ec02f83fd005a02243ee87e5015235e267dc05f07fa00b40a38149028a10f473991951be2081c044939f0fbe161441891d908e2121495a8d7485bf0b7416f8eb49867100c7924bed8e021bba16fc2df039a2fb2616ce6f08063a825f6c12b07db0cbc19b839d0a5614cc2c1814502dd0b7e68083ed025634041d5853d028e14ac0a48bed05be4654232914a85bf252c6808bed0d8618c471c812b0b8214f41a0832f0a56087416f84650ce52fb67648cfb0256342c6788d011c720d040a3832f066e05241298d19045e1ab46169195081a087467c820717d930b66858cf10a7a14ac2328d03087a30b43148c32a3cf02248f392489d9334fc68083ed1d9147fe0288d9ea323367c09a8e58a297252c2e08341028e0cbc0a491909d9338e40958d01129617041d5853d0682051c197852b02923b24232914b232318c43618673043a05f48bc51618e021e428a5c02d1c22017404487db0d2a492475e5119805a44647068e051bbe3c969d2914b1e494466016805d01121f743ed91830d2a49246fb93a51cf13b268c88d0085bf1034361927703ca0c7416f4d0182560b7471c81470292350c6888ea51c2a340402e802d087a100c04487dd0fb6453c34a83b70b0a22fc0d391611ae93a460a3804f26c504ae16e812b1d693406739919503d120566948e1d1c124a2c6ae412b902a443471c8341066e095c0a48147065e04ac10e817d0326070c01489a111fd33d6129899c97e300b40198d32825720541a0833719ea04aa16fd119161d04ae40a894b02562fc416f8d011c7226747488ec913422b4c8b9916e9d930cbc19b8ec89dbf0cbc19b839c9d23252c36782631c7134064a5812b0d9e38e429e8341066e457488682571d22098e68082631572098458d426384be098c5634d019566340456f4e919c720d0419b825712961b3c1978e9113423b260e6839c9d232b7456f862b0f722b8216fc94b0d9e0cbc295867505be1e42680c26515a10b7e0a48145019a0b7a4b6c5bf273d0b7e4b684110a66252c3678149028e170433985a30b4a00a42cc85a1025614ac29c862b1a021d3482c91ff0a1a0b7c0f2804f032e507c3934d0192da104429c85330a1618ac40a8e3906820cdc12b8ec9039a268456d8ae1156629fc56a872f0146354a4b6c94b0d9e19d40a481470b8219cc2d185a5005200ac2cc812b0c5a1dbc388870f0eea25b40e1800900a925b64a5812b17e2205471c8341066e05240a28253019626846808edf1c3a35ec2f3896c9a0338442f1896d00ba358c355930492db016445f881f247245fc8b7808882571b3c2e0852b0a72115420b8efd0796)) (q (ReplayFast.packedGroup 6 0x4aa46fb4c31986238c46b08e3d1c8a17646bfc47923b102a6003808300fe02a40f443e588163b020b8c5e32492069c11d8d6081530cdc0038079068201fc128807d00ae00340418eb903da05c44328d3b015239147168dff1ac238f46968405268102a61f280a91af635d46ae91311acd02a605487db24721a544568d4711924d547664d479c2a38749638e049a77102c8eb48658c6217d4362869287cb3ae41f991d707ca10146df8e91025e365a0b8c083000e01fc0f6833700f20d04128807d1c9205c47d583e59b9e3a440978da482e301e403e807f00ae05c46a18dcf1aea385416f8d4682e3003402b807f00fa01e4005814502e2268454d8ad315ae0f9456d8865021a3562432c0a908e61f6ca198e1c801735bc6e38d3b1c1a02a40168091045a002a0b8c01b1d7218c42e6801d0bea16ac03c807d00fe015c35e81711aba356468f85df005a02243ed92390d2a22b491386091b0216c43718d7e82e31af402b800d01521f7c4188eb90b9a00340a288650a6614ac0a2826d071a160c0b840a981124db40544e49800e01e403f807d00363ae46ff8d611c7a34b46dc8e350bbe00b4203934326da39143ee87db247218c42fa914f0d2a22b498092271c5a393445191ef1c91475e22a9188a32338341168d6ea2f320546ff514b88b247ea840c32f0a5619d433985c90f213c960a381490b4616940144ba78a66040c29c8515066e0d041288e351ac238c46ff8e451c9a2e9c11d84ef18693b262f986929c03010c07c4d7984521a540d34d47805a4db4048800b80161f6a699cab501462baa692c6972395346601f8d0ba69e21843e791ca9a0f013422b91fa9a070d041978149015e02cc025821e9a03051c0a4817f00fe00a267dc041015d203e2df803f101e472a67cc53d0a56052405980ad009a118a67ac2130159044602e8088801705dc3f48695034e068c05e858b0222002a679c4070bbe4dca678c22d15a9056e2b9815a997f16bc3044c3998722c643d38b5e98731eb43d28b1c986738d475492491c1930c671e83ff1c6130664f08ba788e611c474a4b6f8f4230e2514c4731a9528368858a9493c314f4299852b0a7235bc8c6846f1ad5272e3d08ae2933b04346e5494b828a05aa47dd37b1a8e09a243dc22f256e4922432c201251e06723f3c14501a1089e2388ad68153051c017938126c6348204fc22901a1001e1138007013e252c417808d0a7a0d0419783370a5614e40a2816b02da128c8ae839d03ae219418e8317043a138c506409f800e0cbc1a0809f043a064c047409f800e4c7443d894b000e089c4178e39028e14e40a480a9013e23dc53e88fb0052010c8b38d9701de2b02054cd3f007238e443d8def08664e9410388110fce02a48868d7090f7089c4a5832f0682001c43d8045043a272c93c8e39028e0cdc0a2816b073a078c0e5831104a6048c4ce89a113c22b4a506d3f70ce927864a58007044e20bc4c985330a7227842fc850f1f51272e4a58007044e20bc43d8043008a004c00a8e390682051c19783370a560cf429c81450b26163c2e482bb09d2272c3629415141a45f40b5839d03960c4418e910d04a62684091874d18622ee42888cbe941b252c2e0858f13c3089c4a58007105e45f44c949cb929617241978341000e21ec022821d0a562dba4c9ce6f1d6a0fdc744496d871e283243ec479139521ee0478006905f172c023841918311f96734846f1cf11f8669d820720e1027e04f8d328bcb103c9c943058a7a14cc29585391a6e081c6f642df9aea08b470a42dd9bbe08b46ad42678c6249ca113c5330a5605142c1816c830f11c46ad412b96422a1c0518aba81ab0d0419b8cf4813f081c6f440079c720d0419b8149028a04ac16f80071d0a061c754809f04a6383406a822f1ade11e456b409f8256001c68582df1d0a017c2f28e391a760b7404f8147029205fc1139071039a39648c8826700520ea473683f912d9099e02f826700a20fe47364267840e02249cf87dd0b7e460c736938b23fd089e71c812b05ba0b7c0e1809e830f252c3188e3905ba04ac16f809f0d8617ac3498341066e50f44a58e3905ba04ac16f809f06820cbc0c381c30439061e36186310b824aac3388f252399001e13385e5044e0b7c1828007014a10f4a238d36814b50c47344007844e099c2f28305090a120471c812b08660b7416f809f129614f41a08147065e14cc19b852b0a7205240a283a9232a0874955887b0fc237b474a8207132611cc41788331ad61f948c1923901aa061c0448253000e05fc052802901da01446cd47e18a7a14cc29585390292051402f846f08e237dc8c6820701aa022411487e090f730cc69b45e5828e05249c0919517e10c1613382df060a34dc1fe8e390256089c219894b05ba027c2e0832f0a5647642eb85e10bd217946a58d291aa618c4361817f0cde248407d43059c720b7409582df013e089c21e830510f6099c73483fd12962d1436189e090f71afc71c430584ce00b471c812b044e10cc16e82df013e252c1a08147065e05248ca821d25560c145d386ad091e37dc74a805f23b216149cf43058292051c8ca853d0a6614ac29c83051bda081c73a887a860b05240a3919507fa21ec103830490f718a46044267844e10cc71c82dd02560b7c04f894b0682051c197814919e2341c21e8d03232a) (q (ReplayFast.packedGroup 6 0x7b2001c08101063ae40a480030c6202a404f802b006600c41da847f0d7a15a422f88cc8ad3052405a821b1a4237a21dac8bf1d71027e75c8149076a15a4057914b015a1f3c100821b10c2027c83847cf886635d445c4569876a15a43ee808900ae1f3a2b4c6bd013a3ae429e85330a5614e40a4914f230634a461891c3086602d4100821b09b215a46f64d2988fe020c75c8d21884e1172618ceb902922336a1d889d843602b21daceb9001a0134025889d016610cc1da914f1aea39a445c8de90d7a4dd244ec04b009a003404e853d0a6614ac29c8201076a453c8c184d91bda15a46f443b5876a1f3e0a4814500be017402c8de48ad304fc02f85dd011247643ed9239239e22b42b483de81533ae40a48e3100be177405480890fba48e48a79183115a1f3c3f380b51c82182434d90808fcf10cc22c845f1c6a470c71647cf9d72080410d84d91bc102a60a487e6813f1f3c26c40038102051c0a2809f02fe02a4001889d1d2a176435388cd258e16cc45488ad229e48e41dc80890986015c02d8dc302460b6c72a813524ba366a466ceb9028e052473483a9009a00a43f2805726e5227604e8eb9027e052402f85dd23b202243ee87db2472453c8c191cf115a0f7c4668c310ad239e444e845f09b225be10080b48ad315a42ee85b3266e25bc1db4c318ad2177404e813f009a012c73c8df70b664d3c99b896f88564d72466ceb90d4e11bc96388bf009a012ca1d48bfa3f622e622c845f1cd9000e0bf8eb9028e0524000802b000600cc018802f113a1a9c3f29061108e01dc01483a92876365c10d941d016a39f422c85b125a239b23f2c53d0a6614ac29c81491bda1f94734489d829239e43f28df6908f05246b387e51ab502a604f80811d7205240548c310fcf00ac42340a980ee443204fc341066e094c04f805d015238c472288e10fce3582423c033006238b46f087e588be108e10d80b4830f003488640a9813e01741a0833704a6020404e813f0152061c006802b009602246fb823712dd061e75c914b01523a5429e85330a5614e40a28ea900c203448c640a98bbe017475c8149045e1a9c924919d10f6207440f85870b66080445c92390d12022401580b508b2117c3f28e6c813f02040418eb9029237fc7048e1d00be1a9c9ba8ddf0b9a086c02581ed033a02d415684591c4238342d892d08103001c04080771c22001c0408077013e02a4726818700ea108c5f8802d005e34b469b8d23117e352c6909369026616c469892251a9d108e003805701121f6c34a930b1d7a08bc71c4187800e015c71e8d431c2a3b3401691e6813f02a47268081030e3ae4318800700ea01dc05480570846027c69b8e091b8600b404487db0d2a4c2c91382291d923a7204fc00700ae02a4040807700ea3ae43188187084634fc0a2802d01121f6c34a91cf108e36d404f930a908f3ae4318889b1c224c2c1148ec91d89108e7468d431c2a373c01685e9113a022476987db1af23b220c3ceb90c62001c040807500ee02a402b869b0d8a23346a98187108e08a4724800700ae02a4040807700ea1a6c0c385930846350c69488bf0bba4c2c37186951a9e229c2d8860888471a6c003808100ee02a402b80830a7a14ac01680890fb61f7c34a883103d2376c232842316422a1c05182691c7a4c2c6ff4ddb800e020403b800d01063ae46ed918903da19843328b2f033a0c6c714c79b1659376e0548083084d354e003808100ee006c00e80831d7216ac2e681e8919b3ae4362869b0be623347468d371c12370c7428e9d005a101ca209226919b22fc01688cd1c9238546e7889d1da523361ff80890fb648e48e788ad0c1a354c6da8dc7119a376a6a9c89b1d8922fe6a18d231a52354c1ff889c908f166c9718eb8830f3a3469b8e091b863a14016840701121f6c91c8695115a489c3068e9d0eca1b8c74c408181523a240c380a9000e015c45f83ff0bba020469f802d011247643ed9239239e22b46b8800700f63ae42388479108e371c6ea86310bee3a42423c057033e3ae42e6801b003a0cbc295889b230e38a47528ebd1cde3b1431886c508aa211a752c19f230e3ae47368ea91d6218c445192c31d5938a62ee85b3261248843b581bf0d7638a240ac1331a610206040802d1a7d02060418007010217741ff8057028a02243ed8695239e0f7c27688151d4a357240ac3ff0bba001c02b80890fb6473c1ef84ed0d2a0cdc1a08251010602040a288151bfe3a969209266902b17741ff91d908e23ae496488151c1a1b140694d758b660eda45fc00700ae38f46a18d75005a392404487db0d2a3a946e7807b1c2a17a445f4ea59d7238f46ba8d43000e39249458ecd0c6202a40418103010217dc7528ed184521a62752ceb91c924a2c76685f70c62015c01680890fb61fa404880c108e23a94748c6c510b306bc349484781f619ba0c3c0a9000e015c1a083372702393404487dd2306211c0c381af04a1211e7468e31060a13646f54187800e020c0f481b700ae4e040548e4d01121f6c8e788590bba47640c38da526ea30c442386a71a95061e75c86310d261a6c3629375030e41c242cc007010607a40db807b00ae4e0475c80a91c9a02243ed91cf0fba460c00d8e3d1be2350c6ba8dcf274a4e7c945889b1ce616f47668ed310b23b42726ce891c930ffc75a4da59ab6) (ReplayFast.packedGroup 6 0x2960408eb901d2452c05280e900be0f5471c8081000606bc0e1884701121f6c8e78da50f9e278460c92a91d511f3e02f80890fba453c75c814923b21f3c2f08201016a10cc22f934f1cf1211e0a283b580ee47da0d7c341066e051412980d10fc60f548ec89e118320ed470640a581d23ae400185c10c621b0c2f588470cde19c4219845908be080410d88591d72117c22c85eb0d8618c4349822910c206bc05248619d72117c02f8089101e1f6c70286952741216602f90711bd202243ee87db229e1a541db858523b211c43498d5b0452093c9d08dde908f3ae40748081108d029602f80890fba460c1ea91cb101e161473680a523b1211e0a480af0fcf19b405640e99d72000c3a980e88ad317ac31886c306820cdc8e385eb0d8618c442c800681d3017c04487db0d2a001c71c80030fce15a403d88470b0a17846a58dd5273e04cc0744847a3b23af423c8d708fcf017c04487db0d2a001c03b87e7249238423f3c05f01121f6c8e7800700ee1f8c1ef80750d2a38749cc8dd48fc717842f48e1c8ad30f548bc89a12741035675c8149015e02b42198201043637842df8d0a8157105c760409f886625ba040ce39001a001c024802b00063ae404080ab01aa027c2b481cd17261f9c09a800d000e01240158da70fc6355a3f3ce611ac61f8e2f08d7e8f9f1f743ed9183239e0f742c285e1239637da2b4c00d046e001a06ac003015617c49378eb8815702ac0408eb900061d4c0068007009a381470483f90056387406a85e11afe3572055c081001a001c02680031d72067c02e916f015615a406a89a10f9e1f6c34a9249034e17a474a47cf805602222b4c6cf254902ae0068007009a02048b7819f00963ae400185c1010615a421086310d8617ac4cd80aa8ea71b0c95245d98bd249c22b4c19f0056003406a83b51ad635bc94d8d7a876b01740cf80890fb61a548e7924918664bf474a409f801a001c02683f3013e0dd61ba83f908063a121bace6907fa39b204fc6cf08b2129a040c00d000e000c0418eb9013e067c04085ef009a39bc0268c2d00ba012c0158eb901121f743ed914f0d2a49241ba83b71bde3af4219880f04024aaa1bac04b1d7216142df81a71bee08a493f40ab8cde02ac338409f8006384404f81cd026a396a09fc5bf266102a607880ef1501027e006800700923682040c5ef001a001c02585c1028e14cc29c81450d9e10448d1862d03ca1dcc18a81230a1d000e75c808100060fcc22e88af1d69000e0018eb480b7117c8fd40038102020c75c814900060eac02d80a9005600cc018802f1a0222e404f80b50ea6086c83840a980b6000c0408eb9015204fc1ba85d9075634040268e6e86eb020400180a907560dd4680804d0092012c7168e790d4e15a21bac0810006016c054813f1d72051c0a483b5232a1d4c8388ea91c6a38342da8374876b3814886805d076a02223a9c5cb26c90ed671689a1076904fe75c88b9001a47ea054c05b0006020475c813f0152003402b8079229638d43f18e0c815304fc02d80031d7202a42ecc5d91c1a01743a987cf221a1f8e6b7944111911f3e75c85d986820cdc2ec47539d720d0419b8e350bb350f443240a9827e16cc1d8805b0102020c0548e3509b2012c0f444d9a2963ae2054d10d134202a402c8089076b1f6c91c8695115a4c2c6a340a99aba02a41bac05d233904fe040800307563404025804900fe16cc02d8eb90bb204fc6c88d891b3e4b1c22c8da70c6237cc3628d5700b2203c1009080827f000c04085b3027e1f748a79183077201fc1d58d01009616cc1ba413f87563404024804b0b66176403f8149011204bc02c92d91be602a4963928d1b7102a629e85330a5614e4750405b8006020405483b5001a0134024804b027e136435e805b1be615a42d994370bb30034454914f23060ee46d0837586ea268a2b4c1451bd2365c2da8e790bb218244549183238204bc7288bef1b7d016e35e804d009601241d58eb900b637a46cb8d670b6a016404487dd2472460c456818d0c120a842ed85d91cfa3a042b48e7880b71af402580490ea60514430914f0fc622a4044930900b2016c2ed8d591b020b9c91547538d7a1d4c3ee92d901111d4e2d983b923061d4c4569239011201646ad83751aad1d4e8c185b30772130c75c93090c1a176c3ab87cf1b1236bc0c682970df236ac2e487528f9f4c242ed92c7230616cc1dc83ab1d724a241ba8df71bfa37e42b4c6310dc617248f444d9810202a41da800d009a012c0248de11c5a39046c882371ac2016404487dd229e460c1dc837581e2063211bc14523ed04fe054813f01120174708413f81020ed40258049009a004c0548003013a48e44568569046e017409f4237a47222b43ee914f07563ae46ff8e051a8e363435e86310bea4a249848e210bb6172471286e30b5504fe2da87dd2306063426c8351247222b43ed8695027e4e54679930b0d4a07cc11b83748ad337a46f08ddf0b661af42ef8608876b02a400183ab01023ae40a381491a020ed4219845f0ad21f3c04487dd0fb6453c34a87e7238637a4702817d119200a403c88468f9f051c0a4805700ba00a40be8dde8ad3000c1d58d0101064f8a1dad1fb010102a600183ab0102020c75c8149005600cc018802f1a02027c22f80b5043637ba04fcde91b2e173410d819d0556))))) (q (q (q (ReplayFast.packedGroup 6 0xc16336810085bf19ec36d42dd8096086c0ce42d5889e116c29f42d385aa0c8c16941af80ba4c2a0b8c051263503a6086810f179103563188750814b176c3ad860a813f00348be408183a20ada030d2db034d016e16081a8800b115433740038006343419e8eb9028e05240408007229647ec22f800502fe00a41d581cf014900160408007028a47dc0408007067a3ae40d7800507e647ec22f80d502920d040a3833704a2016c16e88fd11fe00a202dc00507e63ae419e8081000e452c0d791fb0866117c0a480ad0402035402d814700c2108c1d584151ce639b401486bd1261020604580059c720014003833700e20d040368251013e020403985330a7201bc2868eb9028a0b7c0748b271b6a08b46ac40e9932620bc0b883fb1d11027e03985330a7201bc286814515b6267454d4081800a001c03985330a7201bc2868eb90ea602040ed809e81030cdc038834100da09440398e311bfe1f8c040409f800e01cc036833700e20d0412889a101d22b4c56d8ad707ae0c12002c33d1d7214cc29c914b035e11741f68c0100e601c4036806f0a1a001403089930bd617b404f8ba71b9501860a480ad040247ec2198eb9035e0354211806087db3ae419e845d07da103404740a5a3f63ae40a480ad0cb2080421981af00b6264c06a80a51be239cc211c5bf1a31103619e91fb1d7205240568659035e016c8a5807300e201b44c9840d013e03521f6ceb9067a452c0f183ec882317cc34c433d801a010400340619cd239b470280611acd02960a480af086602b410081471802029401484110b66346419e9070882339b419ec6bd1269029688680a4846f01ac2ec40d59bc238b401f80d4814b05fc206891d183227840528e851d52061603588e082e3464471a40e986820cbc55981db0439027e04f853d0a6614ac29c8e1d1cf23aa474a93352319027e4d08341066e094c04f40ab807e16fc8e540819c6201ac722814500da01bc6b081711b7211e411d881f20d22eea02dc149015a002e33280ae80073ae400180810016016c8b780ab1ce9027e0a280d115ae30644f084791d09016e71c808100063ae41a083370756340402d800700fa01e412884231342027c56b80a51d7a0cdc1a08251067a03a41748acf030a11cc6e382c11cb106166ac82c11ac503a60ec91ed15661f842398d70814b38346ae84731c39027e001800b00b6001c03e8eb90b8217bc1f986cf0c5a14cc29c809f0ee6143c1f4409f9b9604cc72d405b80160fcc75c845d185a3ae4040914a801738e40408eb900060d040a383370292002c36780e900b60eac6808411267e094443289a1138230bc014805700fa452c19b834104a226844df89c301121f743ed86950fd21aac29e85330a5614e46a58e1d231a4e346ea405b9d72000c040800b01d21b3c0528e3909b2001c02b80890fb61a5402d80771c1249249528e9480b714cc052852b0a7a14e475c80030102002c0558e6909b234dc71c80e9000e015c04487dd23064e946f687db0d2a15a474a81711a21002e0528e390102000c0a2800b046e3a1402d81c31bd600c40c28e950d5a125c734809f00ae01648fb8d6a892f05fc75c814702920ea422f8029016a015c03b8201011235ac3ef823126ed061675c87530005016e71c80a5046e3a1400580811d72000c2e0832f066e0524704805d00b605f40c2821b0fca076405a80331caa10cc04487dd0fb6453c34a83b7249247cc2dd8e951d3a3a6431886c30bd61b8c35f838f0b560e7450d405b846e0294704805d0016020475c8deb013e016c734440d86820cdc8e3409f806202243ee914f0292203c04f934e846f002c24b823707560204680840d00ba01646ae440d866e0eac0408d010682094471c8149028e125c014817d1e4a002c0018eb9250e17bc935840c892f002c0018eb9250e0eac0408d011c720d0419b814900ae01f403c825108462684206821b03b202d42198497006602243ee87db229e1a5445b83b7186616140d38d5d1c3a161c35f84730d11125e6df81331ca1108e2f7927e881b108c2068e6d186600cca204423829237dc73c8031101e022410087dd016a453c9a8440d82921ab42068201016a10cc2119249103a207c43f9239092e022423980331acd108e6ef8e050062216c9a7440d90f6377c4078e048017029471c80811d72000c2e08341066e001c00e800b081a1f3c6808079267a108c12891ed2556268488c8ad71452347a3e7c0811c720294003800b00ae3ae40018d37005a02243ed86950f9e01dc70492490ea63a523e7c341066e35ac2b48e951832095c98c4423810238e405280070016103402b801d1d72000c2e08341066e340403e8079267a09445f880890fba076421188151a45108e19e833705d205142118e051b6a35741d0843d01222454551882315fd108e3e781331b7e108c6ac47cf9ca2358c211c43d19e1002e02b801d1d0a340403e80791b8e002c0998e58881b10cc003801d1c72020475c800306820cdc20684230bde340403c825115a649fc4d04423800e015c0528e3900063ae469b8753005a02243ed87df0d2a21fc211440da39a0294001840d1d11108e02b8e950d5a492424b8e0900ee3062052c0a5005a34fc75c8081014a00c4019842300b637a2211ceb9010206be0a4889c81d300c4019814901562fc46f484590845) (ReplayFast.packedGroup 6 0xbe447252418c321df291dc6e50e5148960df821ca2c30d9c8b0521f86ce0d1a90cc31505d547fe0ca8220a3df08cc4224ea186a63a8476040cf803e006406751eda3c22162168c2f905a1479e3fb8858a28f451c42c47fd850e1ff28f2c35301da3ab442c4ed386a63b048a38ed2a3b31bb425e8294a39b0a4417544bf897e1bba472c3791c421ce408788e4a38f1df496b877e9bfb37f40f251c3803e004405751a3803e02ba8c9c35f223538862b58e209827304c3cc51918de21e2a182c3670609461e0be817f03cd45e63a2877c9c7b38f45334c0f86260e72192c55f181d08f6192828504793a860798ea0a2df135c004514d84f60d7c85c514b8cc21e327a6c3a31e99216e1d483ad1cea216a898c021002602b2886c56122193d960f38f6503d9449e2af8790a23b0d8488dc38304ea446618e839ca2270d843c8510d8cce1c343c640a78ac204043c886550cce029a85cc38106220e72848c6f9054d42062f785aaa0df0cac17650698e1e1e326dac00d019d2fbe1c48db48bb34fb45f785d8a0c30a1c3fe85d89e9b01ac7a687e29f570dfc2b98275070606b41888fab101223a41ce832b065a0bac67982529f570c4413a837f0ae6056c0ac80b902063e3e7c7840c82af0ddc41e8801059a055c0cf80b904a13e3e19d84d89bef37dc3fc4f6b8fea1fe4422883927e5080e10188449ecb011428f423d85d6067c11e4f5b835a4bd4a01815f081910561018326859f0b3c3cc819f0cf61052786c6f10ef10b8617082509da703cc9ff4ecd8b861ca2764c55510b13b16389877e9d830d4c2a780f3029d3af602180f691830ddc4604eb18b1e1c8a756c7f910720a8a754c1150ada0b449e981589d4b09e48bb4ea1a28e0a9a74ec7130b5535862aa835b1ac20cf274cc4130a193a560108013015d3a461d783a909c1020604082ba9d1b18c4742c5f70d1d3a0600680f89cfb005c00680b09cf30e0c8a64e75804600540564e738ae60dfc0ac415b86fe056a736c7ff111d39a638b93c49cb348ac0474e55a4564722728c3e3084d39361b683909c93094c12a81fb222539161de91669b3f18446cf4e418c361dfa71ec7a1142938e60c0817f04a538d68489057041a3d6a1dac257076a094a718c06d23ed38b62e686709c4b06c412a4e218e721e62125c24b243138762ae83bd09c138562cc8670823b047408b80289c1b38347b587691f1d38363ae875b1ec938261b293e49c0b15748c94dff897a14fa164c2c90f8137f6315808e9bf320146fbc7f3027537ce15985d1056d37c6313877891930a244644daf83e636ba227c56d089d37be2a886410f1537b645486069bd7189c3bf48e78ade239a09bc8050fe604da6f4c8e90f3137960f381ef00e245b26f0cbef041d376e2e691409bab0bf41c84dcf80ea048a6e3c57902cd370e312877e9b7f153c07784d09b7315742314db58af204840b34daf8d0208fa6d5c6270dbd35863ff8d609b4f05043fe4da587c614426cfc5fb0ef1366e9d3813c9b23153c6c84d978a9e0d3c6c8c0ef029d36261b1827b1b030c5c6a34d7fa7720e726bdc0ef281535e61c18271073935c62ce85a30d1d35be00a802701f1353e6a787789ad7198c36c4a6186b6446a382c4bb0e7a1c14530444f895e113a6b3c3f71e19358e14482e89ac323743c5400b801608726aec06f0245356e19d821c9ab3003c0654d57a79a502a6a9c06f0251353e39687989a9709ec6a3c39d070a05b26a1d0a1213a1a7484f4d3783de079c03892089a63010c15c4d2d836a0baa694c83d0fdd348e1c5911c9a43042c1684d1f8ae646ea409c8130dfd0a2e14582b49a330cec15d4d1186ca30ca685c66307d93406892814a99f317cc3aa4cf38e5a19ec3cc4cf1a24203ea65fc4b5284930ce3308100986318ac3bf4c2f8a4a14d42354c2d8c4e1b6260cc3330565304e1928235059d298e0648a6297e3501c5f7c8250ff52f2639082b6974f15744704b93809203e2593c3bf11fd26fe19d832d068226fa531c0c70051298614686ee9453298453185aa94370d8c88e912d051a16aa11fd1b906f608fa4f0c8ff001a011c8b18426938714ac29e8cf908d127060268428937f44b498f834693474f4c16949a18c521b624cec6290dbd266e31286dc93270ea41d5841e92df04540ab48b39166204248ac6e90b5523fe214841f00e6458a470c3bd08c5233634b92cc91930e241a348c1822a15b40ac48bf8b5622e40dc82ea91731cfc3a185aa916f039414282b6915f18943be489d832207ba44dc1f5043d21fe345868d0b5503d61fa80f48cbb158432e44158706105228dc5df197d096628d825890f70d5ca0b42a586a20a92432c5dd266d21861fb924c814b16c4052485b8ac2503a42cc3532775211e1b193ca904701d4958481580c6498a3f4c3570bb10fb61b283ec867b0d6c19e47e5807e4d3a3f1c06b274100f601e92888fc317d49be47df80d2226a3eec8c10eb61d8c85c42dd8b9a0b720b8c5cf02e11f3e1d58d008f270d84a0046bf883641ba356c07f24751a26029921e8cbb1e0422a844b23ca45422ecc5530cb9161e2a991250cb916168c4845d043915a62a680ef06b6053a26cc1ad2431125e2ac84a10b05116e6a08d3f0a7d113e3c98158884715b40868158882b09e4893839c881b0e1c60943ed8e221e3a19ec55502a1)) (q (ReplayFast.packedGroup 6 0x3d647aa82090bba4c9c01d44458942128c34d84451eb23cb47a8824f231216cc7b944458d3616bc2228f551e4e093e031824e888b3cac2d7869b00ca3d5c127c22d00c1062625192e5094202cc43986c90d8a1a6c12781c11a7e3ddc7a785dd016611fc2da86091152229c8a79183239e00ec1048d451e5a019498683df08ea11dc0c4803f07724d6c3f2418980e24abc7b9403b980e2db46048189239602ac215855306a600ec9d884449a7f07047bb83f71f0e3dc402383cf079a173c0e585570f1a1dfc7c587890eca306c68ac2091e9d21ce3668f5c849f01c412792dc8d17128405986cd1eba3d2c25080b30d921b1436684a308fe1a2c69f8f61010602cc55d8b2316422a1c215835703d2462443980331a2a3e1a439c553088a3dcc4398d150ffe00bc0a94f6189421b246a0c0b31f0934fe1ff8f848d17128405986c909461a2c7bb85f523320fa400b800d235e3e1420285751ee2350469f83cd079e1354569c5cf28a51a2e7a58083094202cc36486c50d9a128c23f891112262aec5918b21150e10ac7b08647165e156c8a887930f1a0ca41968365161e2ba412f8ad303d21a2c3468251289a46d49c98f3901e62c927b0c553088e21cc3ff87e89e97128405984a3248a3ddc25086cd01663d7425184a10d9a1b1436480b31f0a0ffc34d937515762c847b081bf1ea234543238033005e2cbc7a58f2f0ab63eb43c64f6187fe2c8404181ef231251f45878f671a2a00cc1c78f609ecf0e3c7b3547d87fe1e4c59786471f0d51ee250947981663b92a3bc3191d4951d6a3a8b650c8e2ce2a3ac6450c862cf2a39c5b307ee4882a38c5df0c1501a603484ef07c1486e3b7921a80c3177c030546f8ae60df48dc8687101237a2170c33b05c151b60778df71b2136be05d8daea7cb0d942ad93e4a8d7042c8dd82f91bf1063e2df818e8183024411d80c0a8d31d1409148bb8bd222ea45ac441007222d43265467a1c21e248724fed85423fb2a32c32906564aec35682e8a8c70fe483354618aea413aa2fc55720b61382a16c35d285a0e720c7c18f07753a0600c8e809aff0d7c6bf545d866a0e72a2dcf190f123c72a2cc14d28af21e42be52578ab2495c2c1545586c21e3a932c5430aca4994a0554538aae445aa28ca6123c20562a27c85923c2108aa25c66120d151261b08c32a83f06b490c470b8a92150c546941f0e162a4ca248a9525ae1efc54254498a921c2c3dc8a92a88f17bc1f4470b8a92507c2a18a8d0e1619848348a950a824ff43de8a84a8470d4c0a74d6b84fe35aa602c34f18094c7e1b3931e92df0ddc4b744bf86a6508a149c293097d1f8603e87e0a88b0d04001863d065e088a40cc06b103120ee2a6883aa4070de4901458786ae161a9fcc07d27f130761bc8c1ca6fb1d14285508b9e12100478b4fb1856a3eb41594fafa0f23ebc7e3822f1f6141e6845937d20f1510e00f80f8a8830d5c0a8543f86520bb2602c357180950f62e783d286e30dc4211543b80f6485aa1cc017001a02b2a1bc5fd0b5550d602683cea867503ca0bcf09282e3c5aa18c5350a4e1392a16c33306520ad2a14c01f002202c206dc0db01f150760be941ca83f151c2a48a96980b0d6c602470b8a921514544428d851a1c2a9e2c7a52789232620290c291670514464448d9236123448945e3845e178a325c8b30c95503ea0790cb07f2437aa0ec181043d505e1fb8f0ea81f0ffc20290bea80f18f40015401a3120f2c3e385cf05714dbe7458d411a1e3aec9b78eb6a48f17249238676a7ff170c2e382b4a78b4f1459645e38bc64a5a9fbc5c507a132c6398873919614fce1c0838322bd4fb62a485450a862e7a9f1c59328694f4e32d866107a54f2e9e58a98a74305f49d053cb94f61fa455153c5891a2cea9ddc3cf002616aa9dcc5970b4a19da5fac58f17e92e962a385490a8a2e92385c70b23f14e9ea1486768197003c00680caa74305fc0f2539fa1b243ac1ff8f10a733510c75c53958b960f2a9c6c33306520aea9c5c5cf0e414e0640091baa11708c4116908aa6fb08ec85053778b36163c390505d9eba083482e536f805a34529b4d08f1e0204d47f35365856e1b8c5e4cdf317914d8e8148f01025e3f9a9aec30115f54d5676091e111813a763818e9ca6a3169c2ca8726a0d3157c83445d9814619142ec4f6b828203cc7b58ec09d5b03cc7568ec09a4334841439273107d4d3e0868df908454d2e37c8ea085b30d1c16c8250a4ff0ddc93f53438ba21c8a9a0c311062e0a5299ec5ab002a06726acc06d1ab2023a99bc5cd0339373e9988dce9b6b003c6da5335801e00340665331803e00640654915a242245429f531f8cd21c343c7531b8dd60a52754c3771d514c662af9150a617172439441578216055a982c67b1c430de471052fd8de23a8297ac579248504de1bc8573021604dc0ac52e38e8a049296dc361181f0e0460752d9850e3a8296bc36106494b461a582a6a56f0a3c931513fa27e49c295ac82f03d14a3e39e928ea5631cf425d850aa5571cf43a093e0a55339f4949528f8e821942071c4bd01c60cfc29f51d18bf24742946c7430ef94a2e02291c8a51303c4a0552879a3e1cc493fc80510823482939c1f306a21f02690c28705f23482938c3550f1549be2cd924ea4d751340f55263862a1362930c837054d493617c82a691cb) (ReplayFast.packedGroup 6 0x343a034c33f06720ba406683430a621e0429b817d03da171c0d0826b0bae186430a85eb0bde094c28a80691cce389c7278ddd1dc20b041178c230f363092034cef306720cfc174868b00d20d0c19c82531c66382c74b82c3045e1a42034c3430672094c0348db71c3e0b1427786910cfe3222034d1f30586207c43380691bae1a441178dba8d23308c3978c1e80d30b0c2778069191219f475f468b86860ce4129833f05d238ac7018dbd1cae398c16584ef0d1511de16187810ec231cc3d08c8a84d705f419f833905d203340f685c703421e143c188730b560eac19f833905d20694135862b1cba384c1d585310a6e14546e682c113f628143978ec684d714c429b83ab0a2a0cfc19c82e913e628ac39c8e671c4e0b046ee41a59a1e3a2c1fc8e7083431e143c185310bda1d54a1585aa819b07040e981d7019a0fcc34881a1034a4eac19f833905d21e0c2988537180e1434135874f0eaa1d5c2f98e5d1d160fec7098e3b1d7e11dc45586a70b5e48fa455c06b113236ec9248dd68bcb1d5c99641a58d2203340eb81d303820694603826b0bca3a2a345c22f183d17961fd8e131c763974763847700d61d8c8f985af0d6648fa135ce8b07ee39c20d2c0cd00e60fcc98e41a38f0a39fa0d0c0cd07e64a2a066c1db019a06840d18e8e834303340ed8d3f0d2a075c72f81c11c2e074c71f81a11ba2473c03585e90fc6499c45d9249102a08a415f826b09da494476741a3819a076c69f869503ae397c0e08e1703a638fc0d08dd10f0606946bb822d00c620540d191f30bae0afc4698ed4834b076c0e081d303ae033471f8d3f0d2a397c70b81a11ba20fc42f241a18f0a019c99782c12492175c0d18ed11d9d033669f869503ae074c3c28e3b019a06942ef8dcd00ce4cbc91381a72492398c7338229082103360e081d303ae38ec34588a9229e03342eb85df0342301a066c1d31a7e38ec34a8783019a069496481a7259a08a415f826b115617e4469c5090ea922ae8e7869524924b3415f81a704524b2429d87830a6214a429b88ab0eaa17cc46b918c915713b41ef88d71ad909ae15f81d704d6235c6b2426b9a7e1a548f988d71b0506960e08e12834307041d580450f0a1e0c294853702fa21cc2d58e070ba20664711803d1812363a066c1c103a634fc71d86950f06068406685f90a121d5415f8e132592069411488d31ae50336066806b1d1503360e081d7034200040e98e3b0d1622a48a78343067209ac12985f310e6381c6ba85f310e6381c70580651abe01bc3c2878302fa057c8fb80cd0d1e34ac011887f0882173470d426b9c1601948c08d5e834307040e981d71a7e38ec34a81a104d622ac70580651abd22ae964806b1ad909ae19f833904d506860d085e5867e0ce40e081d704d70bac40b41a18bca07040e981d71a7e38ec34588ab10621a540228343067209440d0826b2592360c1618d6484d7380c1358e0f08264722135c6bd05fa09aa0d0c1a11a89179619f83390382075c175800103a634fc71d86950f0a0d0c2f28251159e3514964822f1cfe35f26a2c7851abe08c473f8e1e8bcb0eac19f83390382075c17581d31a7e38ec34588a9229e1a543c283430f0605f46a281a511ae094c2fa93930bca16ac2098e070b9a383c9628e1a9cff17d434c4d4584520cfc19c81c103ae0bac46b4d3f83a634fc71d4d418d4a38cc2fa8e469a7f07040eb88a70d161a42604c0d925ed21ce3c2878302fa0ea42e985aa8d23076c75b468b808a1e1429d8783068a14c4294817d0d160eac34885d323a216ac2eb85f51cba4a144398b6d8ec63b1a439c60d23561af476c83e51d551a463c286911c06394c2ef92c72612398c34d87508d230eac3c2853b0f060d14298852902fa1a448e885ab0bae17d44398e7b1d061d8c8d548738b664b1c30587631dc11f9676c92c71ced1a462e685d10d22177c70d8e230d664ba2348d28526063b6a345c7850d161f94603869104522db46048e0710e64c242f992f0981330249bf8e6a98131e0c03587e3103e219c45d84ed26fe1aec3068fa70eae4ef47414b6d980e4dfc7294691980e1a447298b6d2611301e2ee85df1c151a463c28c070be64bb43484c07980e4dfc7414c078ec618345b6c69b01a521ce7058e071c4e1d8ca3947e58f0a1e0c0be83a90ba616ac2eb85f30fca380c71392850ec6386c306882f0d7a383a3f2ce8b00d6397494284771d8e1af47d3468b9d163afc2ee91ab0d4e4b1c30485af0d161dac729468b9c264a6c23bcebb105e3a8a11bc22f046d11d62d985b11cfd11169b5849d26f1093e34b80aa80771b2401d84a11a810626035806080771a2ca3d84a101661b14251869b25ca062401d806d255e093c23a8f7b1eb23dcc2ee85b30c12111445344758b5e02cc1278f570bbe18244538f77088b01b4941800f011d093e03692af08e9030e10491ca8077062425192e5094202cc43986c90d8a1a6c01d8f2b08ea011c1e785cf018616b47c88f7b1eb21d942ee923f2591030e9728475008e0f3c2e791890b5e11147a380c32592093c7a944759eee0fdc7b844458b5e4b9410484751eaa177c964881b230602ac2228f6c88eb17741fb8f71088b011c1e785cf1eae3e2c964824f8eca48fa01dc4a10166128c23f869b088a16d423a85df049e182479688a90412460c01d44758b6a))) (q (q (ReplayFast.packedGroup 6 0x4b246be88730f061e0439692270bfe375c03c82c51a9a289c91c88ad014a183476e875726850b1602e82dd01263b648ca851b01b222b46d49239005e0222109c477046e4b2443981af0452177c02e92cd009e1e0c3c085f30d161a445138213058a16b4052845f0ec60b7469e87511aa11d8e3c187811d4e3b6c3a8c6bd273a4d0a22fc5d30f0a1e0415681911db6354422f8676858b08dc02785df00ba4b34964847710e617cc34581af04521a4410988a7239e0b12109c05d144e0afc6c18eb31aaa1af4044802f1b620aac16e91050a36229c8e788bb09da043c1098ddc8d23177c3c187810fb648e48e788ad1176034c34d860d0c121d5c39985b10d223b8a345c8730be617d496487830f0235b474f8e87244e1af46e2868b247222b4052860d1d361d5c348c2ad26851a2e03a805d144e022469c802f01264e8c6ce447780ba492411b92c910e606bc1148477115a48e45138ebf0bea17cc3458d6d1d3e34e4913809310c63712345c873046e01749248477114e3afc2f985f5035e08a402781d9019a034c36292c91d8e4dbc6b9922701264d146e6447780ba49244398237009e076423b85f31d7d11de2d6805d249221cc2e987850f021a2c2fa8477220a1b14002468b90e617fc69d8ed88b5b1acc28d447790e606bc11485ff01a61a6c3af860c87c30aac34442c58e7222ea11bc04f03b23ada109c07501b24e4202dc7830e961d3427682bf07c1013e027805b1d6d03068d2882280d3017423c80c080b739740ea805b0c3217b419f833905d60cc41ce8ec708ee384a02dc17d0b8e014c0ea82c51cba03343c2878310e616ac745878100b60fe42d680690d160cfc19c82eb042618a4517873113e5084e10987810e6229e43ce8a6c84270cfc19c82eb042501a61a183391c9e389c34880690c5235c41298ee1045e08dc33e89d080d31e0403446919c4e393c1a183390c4e18ac6b882531dc208bc4e245ad80b60fe43c085ad0d17189c3158a2d0baf1e7451845ad80b60fe43c1874b0e9a13b415f8e1307c34c1c45d405b8f06381c2f4805b1d060f843a5874d09da0afc0d2926724b2456a1f0ce2f06620ce4315839d034a25b202dc05b1c0d0b160278e5d019a05f468981d50b8e014c68483e110e60b121f0ccfd0bd201ac67f834306720cfc30c86150bda17ac1758d1d04a6346c8f982c3045e207c610869110ce13b433e83e0858b014c6848cfd0f0a1e0c2d582c51a3a06942f4806b0f0616b43a592330e9916b667f8331067218ac1ce896c858b33f402dc339067e1cb416182eb00b6084e3b08a0480b71e0450486270f3a2802029c7850f060eac840404f8352014c73882131cba016c2d98405058a013c8a788a90c1651c460383f11c4d013e72e82150b66101493a84c300b6013c05b42c5880a16cc2ed860b114e1a5493d8e1284271dac72e41a187564742029ce5d0352084c02987691d85014e72e81a10352084c02d821501b2384c02982c507bf16c476142c587fe51c4456923910324db403a8d728427085426f82c480a73974066860103da06840d482151c26016c06c83ff00a614ec29885290a6e084c40c845b002e33d2109c8730f0216bc2d88d511db6084c22f8bf4858b174c3c187810e5208e61588215826a368a0d0c0cd0342342443985f51a3614c42e9817d075214a43c2853b068a47443cb8d1c834321cc066860103da39743c08239058a0f7c7058e9300ba08540d08bf50da6117c7438d39080e1dac01689c90c190f7e16280cd0c0207b42e983a90f0a14ec1a285310a5205f48e88ebb034234ec140877d0b0630e2162ce5d019a18040f682391d1621cc29885d302fa0ea429487850a760d148e885af0bae3b1c7098763247e49ea11cc69b03420ec411a869d1d7501a6518879b145d016e72e806903aa06a4135805b0f2e016c03481a904720f7c162805d1f4e101c0998dd70d9a37221efc2c503420f7c2d781331ba50f7e3b185db0c0e229c34a83df24f616b470f43df8472017489c42c58ec6176c34d81a107be386c6db8e1f0b5e16b430588a7239e1f7c16245ad87fe0b161628e0a87bf1a6c0d087630bb601748f98695114e04cc6eb8dd324a60ffc1628dc483431e143c081a0858b1e143a842359d1639c475f85f510e506a60668d0e83430854716405b80d2075419f833905d203340d08d0f0472016c2fc823480b701741d587850f0605f443985ab0b5a17440d4826b00b60b143aa405b9bba3b8c3b4805a858b01743c185310a6e143c3a6875700b63732135c1331ba106a675b84051ce1068603481d5067e0ce417480cd034221cc0d28ef30f0609ac1628d1319fa347468282c10e9a16cc3ab81a8858b04cc135c7831ba237746e28dc1180e1d543a684ed0eae0f7c9259472834303340d08cfd047304cc6db41a1819a06842f98d1d046b04cc6ee41a1819a3bcc03481d5067e0ce417485ff03420b046e641a18a6214dc28685d7259a1a54453858f03aa03343c287810e9e1d5c11a8239034209bc13b86710266344c68d8d170b5e1a743034235819a37140998d0883431d3c3ab85d7259a1a5445381d504ba033411c82350d360684066860d0d1508e63ab8cf71ba2375c1ff91a6846b09ac11a81331a3508d611d823504720b12345c1331a250b1633f88e7190509ae3c08c210f3a30920d0ceb707fe) (ReplayFast.packedGroup 6 0x84e3fc8885099506de51d8483148506be2ca85a70e460eac85590e528ce1d9c53c4041808227020d4d0a309de40a20d1d30108024c4a0cdc6310c6a095a0ccc58f0b3219ca0c9c69526490446023885481eb138c9e784e4819b16e406140a58ab6444a049c7410a1502263b286af257d01fe2fb869880b7019423880f4809f0194238930c807b12bc995940a806718944c9402f82ee3d32002c02f000a0fcc92280a4800b001401781bf038606a4088805b1cae3a3c0db80330ba2066c0cc8e9b0346085430688a9229e06bc01e84c324263672019c111005e070c002805b1d1e16cc0de8e33037e395c0d48033012601fc0668193032e084c10d8e97258e22a4456914f247235d404481330866015c02c8dc5009e48346b6421b8f0a1e0c8f48e331cae0cc419c839d071e2432109ce930f0a14ec3c185291a7211ac45a820b08823a5c4cf91e8832701fc066805b000a3a4c088802f03863a3c2d981bd1c661e143c1817d033a4cf402585f71a7222d474b40cd836e00bc0de800500b6070c74781bf1cae04440d480cd06860cc444e822303461834454914f035e04cc26181351b8a49746ce407f805e070c002805b1d1e06fc72b81a9022200cc0de80cd0f0a1e0403f88a9229e06bc6ba8133098610cc09a8dc50cee367444e8193242501fe0db807f000a016c743802f037a38cc0e18e8f037e395c08887810c1a4b1c0d18e9703221b146ed41b7800a016c01781bd1c66070c74787850d361a9c7428e9683471e0c3c087570ed24d0c74d405b82fa00bc02d8199033617442e685fd0222024c0d481bf037a070c2948537036e38fc7158e4b1c86084c0d1821484271e1434d869d0d1e391a0dbc17d005e016c0cc819b0ba217342fe8111012606a40df8785042608d40db821a846b00bc0e181bf035205f402d85d10126066c0cc821304d6397a10dce5d042a04cc6ec42158ed21834454914f035e00f409984c30012361a109c5290a6e068e27081a2836f1a6c35986a70d1e3b620d1ce5d24260852088ce7101270014017817d012501fe01781c3019a02942fe887308fe17f403f927c814b001474540938ba63a2c02dc7850f060eaca1b404f86860ce49058256800b03346878005005e070c75b4005805e06f43c287830bba0ffc02783a90ba621cc8f485fb00b6024c5b687850f02494c306869b014a04448d58eab000a3b62088c7850f02390c0028e36814b1af43528e468127016c017804f10e617ec0db81b507fe177445391cf22b613b4049812901b20852049cdcd0fbe3b1a02dc02f037e3972027c3ff0bba017c01781bf037a013c7158e5326fe00cc4e4404f809e39c476182390ba21e0c3c093430e521d5c2619473228606ba027c3ff0bba017c01781bf037a013c7299303114e473c8ad83dd09da394c3c28135026636646e088cf00f6036490b812910463d6c0da8d690d3211e473d404f87fe017c01989c9258500be70981a9046e013c017881b229e068c1098237005e1a54453809307fe013c0e881a3022216b440f923900ba289c2ef87850f0211d4304869b00b602946a8821b1db5016e11b802f0d2a229c04983ff0bbe182434d92210eae017402781d1034604448ce85ad103e48e45138867117613b402d82350e9e17cc18687e505ba353211ac7850f0244146aa821b843638b202dc7850d1e016c770411187fe38bc08882aa834708dc04983ff005e1a54453804f03a2068c11a82aba586392a11ac04f03a208dc017881f24721a54453809307fe068c43388bb09da017451385ad0a7614c42948537046a0aac75d82dd08b50aae3ab887307aa08dc02781d9061a064422f874f0b621d6c2ff8865220a46c47594235846e0f7c91041a38f061e0415693431c761d5c8c24093805e1a5445382370bbe013c0e887830f02068c15583b101260ab49a18e3b0eae3a8c11a84072355024e43985d3075205f41ef80928347068c155ce3b0bbe39c42029309258e16b434d8ebf1d16035475d42138f061e0415685d10e52130c73881af8b66101493a41a388fe1e0c3c081af0b5e068c15693431c761d5c35d860d07e6475c75d41af8bbe1e0c3c081af055a4d0c2f28e3a835f0aac0d78213081638ca155cd3b1d15084e0d783f3081616b474941af8ba60d0c19885290a6e4dac46884e504460f82049c093080e182435e8d4081271e1429d83450a6214a471b8e871d5e47442fa8eb31d561d6c3538606805f017411b804f03a200bc20283ff0125068e2d785b11db63abc69d8e9a812738ec9248234805f08dc02781d10f061e0471d802f055a4d0c3ab811101264612088c033042500be11b802f05560444049c05d009e074411b802f1c7622b491c8a27114e492496481af045239ec6b48d3501260ee49138dc100ea068c9418e6a877339ec3c284111d05044611b802f055622b491c803302210b163ff814c855711d42ef86090f46182a109c5b30f061e0415685d10e524d0c26187570772450ca38402f809e074471d805d046e177c02781d9249211dc1098eab0d7a0b1415682ab1dba36a42d8802f0c124af408842c580ba49249648d7d0ba60ea42ef92cd057e1e1429d83450a6214a40be868b1dc2474474b8691144e353416e8ed90a36229c8e788bb021e375c03a82c48d231f6c91c91cf115a22ec30684ed0eae1d3a345c05d2492)) (q (ReplayFast.packedGroup 6 0xd841c29118842b0d842bd852327fa18f42ce8a3b12ce26c443d8a42804f00cc0118015015e35c413f866322924ff4291802683ff1a742bd821512d61d8c11c89f104fe0d7c18c8d46804f15ec6b885a3004e169c011878106c244842af82a90d8e198c6a381ff0d210aa61b08781018600cc2bd8d71002a5154154827f2402351c36f82ad0eea1f7a154c0c30af635c42d1802303fe0d1c2a38d470dbe0aa43ba935084db0ccc5e441b7806635c42bd87a50f3e09b44a08361036e1676140831d1a8d151e1408d7087730d742e940c3818609b63d6890c8187168c2ce8699018635c436293fd0abe0d84a2a8ea5063a0c5c9a840c38f3e16742d18d710d321b34019869b148e28fc3d282150b2a009c00a83a90046446c1af835d016a26dc4b580f713e20674051887b01da18fc7998f2f01863cda11cc547147e25ac4db856702f7515c3f440339ae2168c2ce80330d92127c36686990c9209b43d282150b2a005418e911b06be0d740bd819d03dd00ce6b883b90f4a085444d8627006622ac0bd823891571e7c51840338f4a00cc10a489d8ace1d8a44dcd7108fe0ee443cc79f128109b63d6826c90b7168c2ca885b0ce521ce13d889c90cf03bc79d4865800a087a431c92f0f5224d20a8c357041605422ecc3570bb1093e138824e90b7158433848318f5228b240cc1351fa120462a487628fcf0c54a01475186ba1d4211cc3ab075208e478983f707fe3c1a11cc3ab075242f411c90da8fcb36440778d9a8fbf0d9c326866326324d423edc57d10f236423b4c629011d151e2a38545147d1d8e2be8879097d1d6e8378c0e8ea30c641ce46f3821e51b235ec91b09062482352c0ed02751a762a4854512ad1a5e1bb92868d234d041a3468b98320e72274c0f709d119361b386630f1d192e1b393c28c930c1442d43b98ac20ee2317cec1279a133211fc1f3017608fa306c48527cd182e2af85e58cc64ff22f0c6631135175e0858fce8ba70c2c831458d86ba16322d6c5611c111636144830b056d146e144830b08ef0e0417443df8c4a1b7a10dc0ef28b100762d6821b00390ee61d683a92809007602f83df08ee24d42c6855b0b4616541dc832f003a4544339827b0f5624321dcc3df0b1a1e041dc43df8b1a156c00a83ad0752008c28d83df0fce119200ec01d002a47ec003451b80be244c00a8023015e0eac1d484210b1a156c2c185770a36168c2ca85d30ce60d9c0b581e103c6076ca2e821c8ba716342ad85830aee1e4c0b545cd84e245222c6c05f0b1a175c2c6851b0f3a1e8c3158a788b1b017c28d8a2d14e61e6c3158a6c8a370ea41d585ad083e1604212858d093a168c2ca801d004633ec28d878107720514197800722a219cc13d816a8a370ea41d585ad083e1274212802319f616342d1859d0b2a19bc4a085cd07720cc41a180050d1e089428d8ecb1db21a8c49a45cd87520eac2d6841f093a1634212802319f625042d185950cde00741978341000e3ae428d81d3044916e62ba850a8b5b017c489458d87560ea4251841e8a771ca43bf451b8a3628d432389aa8a371904321899e88ef127448941a98352425a22fc5750a1909b63cf8a24849f0e0c8e941c38ab606be2ba8582834b13bc7a141938d2e470202fc05f07e605ea0c7c2071f0d017e1d483ab031e503c22f84770d361b54364851b032614ec0ec81c3034a0e3c0d783f900be41ec86785e9045e4a5a0d7c69b075641fc871805d0bc5064e22f83a90756063ca0784770daa146c367869b0062064c0e681a5071e06bc13683f90b7e093c870426d87520eac0c7940f032607340d281af08be11dc36a851b071e00c4367869b219a16e4127c209031a2044418826c8327063c018845f07520eaca0784770daa146c36486cf049e0fe402f907b219a064c867424f87560ea485f907f21c2438c02e8209049e49220d7c29708be0ea41d5818f281e11dc36a851b0c4e1b24367869b05ea0e3c14e829b0b1a0fe40d790e121c61e1c31780c28b1b16542d383a921a23fe4866872709ba1c8c10493fd22a20d9c4cc453b831e0eac1d4946320d9146e0c783ab0752424c1fc9096875f0fe47ff41a5831e0eac1d490ab07f242920c9c5b904123494924418f831e1e1c1d583a908ee1a6c22f8595002a008c7848f0f0a361b3c36a86c91e323c0478d862f01863bec0e1919b1dfe30cc0c988b10c9a02bc77240c38b6e00fc104864b0185063e22f81a507e6063c252439f8f4a08563cf8a78831f10cc23b869b0b2a0eac00a83ad0b4e0ea41d780230a763c24787851b0d9e1b2478c8f1b0bc218bc2d68297042a1c84261855d22ce11ac15880ad1df6080401f818e842b0ea47848f190b6e10cc1cf821528b63c7453c88ed14b21924379858c8b5b16542d38723042a516c78e8a7914b21be44f8453b88ee189c28dc3ab0752505a255c7a90f3e29ca23bc1a507e612ac22f44758ac21e42205c459042e02c20d2c3a907560694205845f07730eb41d783b888bf0eac1d4845f1e123c3c1fa8f1088bf0eac1d4845f07fa100c85f445f87560ea486183f921b1102e1d583a9285d0f86140911887bf1564a0c43b98b020d162bf853e8557499c135c697269908e62028d66846f0d8c0c88d19224505ee00e8015011d05e60bc817b0f8108d61ae947684370eac1d484a30c52107a10ac55d1d21) (q (ReplayFast.packedGroup 6 0x36541a3814b06d60d4c0a08287064a05bc37887910a82156c42c87f51002237c41e88451a3e08ac119c3850716058c4de82331f2908ae1b5817f1fbe006c012812312ee26147e783830ace0b2c609897082df0d4c0768287054e3a8441a8a1110020e1468f897c82cb006c0128a21070a048c2eb898a82970dac1a980ed050e06040be87a10f5a1eac0b287f5106a214442c814b25a20e442a0809d0de209741038791043a26ca0b2c7a1071a0dac1a980ed02820a1c40088451a3e05943fc87f71072214c96883910de208ac4cc87910ab605bc1c589ce9333262c1c589d482cb0d4c07688591d82052c2a08553040a05941929151146626943328a4c82cb262c5338a3d14de059424b422f804a264c4b3801b045e048c4cc8385225a1e044cc82f9133f27b40b4879f13c9266617c82fd13b908be0128013132603dc4b3817f0302060c4cc899f068e0dac17c82fd13ba0e0c1c289b912e6042c2b98d1f1f962024161839511d23f341178798933f363c1608d86933304c40bf902305f20b0c0128013132603dc4b3894d05fa03bc4ee89e325ae27b42cf81810b52060c6e69049068e0e548c387550f3a189c3b794530f3e31b24b3c013003600940a2899301ee259c0918999133e25cc0858dca933f009400d814512ce048c72d817f02fa267c14d8db30582377a4cfcd8d058236124ccc02512ce004c4c980f7129e38644ed4967866e05140bf801b004a060c4b34993802600940c1817d056a0acc38b80f88bc309cc2f0498f935a25b64ca86f7136525ae4ca80ed128d259e17492e305d5258e19482e885a30a1c168495785ee4b624a0c485278d124e2498b2b09162c8a249c493090e2d1249dc1ad234124d65af8731160d24bea3a8abd158e1904565486584ae2194128492184ae38e443e48a5802e00340574733822a0bec39983771149246e2e19158922712f408c850e921b354c00891c88433502c10c842291f70c24a3648ed89ca485427043e58ab615d42c190690e1e514c2a3904f00a20f92473cdf902b1234e6ac8f9e91a30d943c8462f8a9e03cc317444f821a113a10cc885100900c6018805d1a4a4b32108c21104320d1a463d34d0dc22034463873a8c0b17742d983f70c09195e1b39161263e454432b85aa919f17cc8a8863101f522fe0fa913d0652087a45dc07907d522e631885f50b5522d637284d30e5122c63128776915b189c36e48ab8aea4bca00ac0152775227600a8e9c823b005408e489b802a4a3a43fc0152555029e00a80a690fb00545314879802a286a433c015137d219600a8ed690c700549f0485b802a22fa418c01510fd1f9e00a88b8823f005408f47df802a5052328c0150ca11c6e00a871a8ec700548fa46c7802a47a235ec015236903ee00a80fa8b5700542d54029802a00a2345c35d0d151a768be8599086112668bf800d26ad013e1fd8499009d1a463488fc708e2438a348c46f08e63ef2324c30f234118fe02383cc853f001431f8de71bf60a7c6c5463f9cca0a741508d948ba700142e98de31a5e083472140618476018c030460f8a5214dc30745d3800a18fc2e98df48c7f08241038d488ba7082c69345a78b4e1a1c33e8c3c8b4f30d433f8ce48b4717b43a545958b1e1d2a2a3c4b509c112ae077814c891b0d6c05193f088770cec19682b2875b081c47d43ab802248a21cfc7a50f5a328200ec01d073e3df421d8f70873f10fc22090c2803b43b47c3843d2199005600e801502e509663a287e6834716cc0d14015802a0074431405f87020962013c30b2341008e1c182712279005600e892f004609fc1af8027002a0e7c18e8627223235ac1c2805f0e5a1e7c4ec898f28de291a1cfd1930045005600e892f073e008c13f801d002a198ca2494550fbe0d7c90082ad1a8d0ea614090b881630d842ce4023803a0ea401183610b3a007449787a51275008e00e892f0162007449783ad0a92008c23f83ab0f5222744f443ad8f52258a1d5c3a907da216c70443a9803a21e449742a986ae364212cc30b268d08e61bf8422842b0a0418e93e880bf017c25588af115507fe1b0911881631e943d48a6c8047007449783a9004639d40ff83ad08ca1584058839f004e18940dbc2810db902c60db80b083ff0eb41d4846510b6119a0dbc01d125e008ca248878804700744978023091a0ea40ff8215218e0eac86e81b7004609640e7823884b307fc10a83a9218e096483885bf004e43dc1d590dd036e421403582a903c2426c11792491036460c9998f81246e3f0412a887c85530ea40ff8215218e0eac86e8023047109660ff8215075643741d490c7036e008c0ed82399e2a0fe44894215803a24bc2d185950ce606dc011805f0f4a189c51741b78b46165410a81b70ce508560ff802307560ea486e90c721ea0fdc48941ff8c7a009c0ff86db004602c600e80b1125d07fe011801d125e0a04058c05f1061008e1d483ab083e07fc10a83a9075610842d185950ce60fcc00a802303c202c401383a9218643b484c90ef04723df20dbc281036d08e62db88b4842b0a0431481b683ff007435e892e836f009c36e40c386862192013c027003a24ba019c4af01de09644484027a67615ec0b6879f0f4a06dc2b380c3006635c400a8023028a0e1405781ff0f02009c10a91210abe35bc11c89672216219c52942398a8e) (ReplayFast.packedGroup 6 0xa1c0a192731006347a05ac6f1002a004c010800706521e442b080b525ae0e0c1c0838506d623dc012801301fe24041a8812d12f625f44ba897112864ecc14381f31b4d04b61a88143025a25644e689f7146607cc830412d82860d440be812d137627d44a781f32766028c07987f505323cba096c14306a205f4143812d1292271c76080f301461fd479782031e6504b6143814306a207cc42287f51d8223ba00ac015000e24dc37880a506521e9437889e50df2449c52540158de2001c1c18381070a0dac4c784e9002a4ee40968a7513da262c50389d5050e050c939883f0f4a1ccc4b482df14bd04b600a838107060e143cd846302861bdc27485a90b3e1d34378836b02fe006c01289eb13a60a1c93988030f3e25a416f812d14b6045439c896f204a08b481742df8aba0ce419b84b50a8e15d416a4015802a26043ce87a314e900561c2838107060dac00a82df109a1e7c4b446f794061bdc4ed484d8b4a167c25086990db5118e4c386f712e50b7e53a82df09421e944b4401592be118c27486f10b4a167c2cb85a9002a151c42689ed1316281c4ea8a5f06a2050c2b981f324061a1c522484d8b52167c3a6884d0c8e44144b58a030e72296a4afc4e90aae257a231c4e90de225b424f846292db25b4251895f92d21e7c4af496d8b52167c3a682df109a191c882896b14061ce452d879f035e25a24b5c6f70e62276a426c9b713bd0b7e53a89ed1316281c4ea8351028615cc143873103e6213447582df0f31238624f88e092bf1e9453a4007800e257c4b5879b126d25ae3c0893c92bf0c74003829f86620e72104c317230d001e00981810036060c010820906c20d1c00180070c7a040405a42098412060400d8183072e257a104c9b1041225ac4d489b306ba0a7c4d6814b0f6a269a14fc35d0b2e16a43ab896d0e460a7a4b5d18706ba165c2d486270e4626b44c7829f86ba265414f896b060e3fca104c209136126de37b8a3692bf0d1c898800684130d744db817f030605f48988209230e189c4df89bd0ede48644e0893d06ba004c012864313ce257c07b80ed05f23fba4e0ca070c8627fa4dfc789127908262cb85a902fa1c8c4de89c1138a08244df8f48938b18f40be89bf1c6927060be820d0416415c4dfc7890ece29d24dec9bd041a082c82f49bd9ea608247af49b18302060c4d8834689d326f453a89ed0df22952231c013004a15741de84630a6a13a24dec9bd13c61bd44f549b7800626dc89649bd8dee1bec52749b7936e0d742cb85a9072e26f44df8722937b23bc8c389010b4a165c009801b02fa0a7c047862901da19c44de49bf927a461c313814b12561ed449849bd9fe2406c14e8fdc936f0e5c9d049b18026006c01080ad000d26660c0818306be5074a0383469303279c53486f714dd25a653289e50dee299a336c66d06ce50724b3c38506c244b24a6d0150f2e4042488c3cf09c519be2d28597030205f474a866f0449002e1af8013030205f4010827f0016507241ac7a11069175e4b4879d12bd11de2eb8a20853f004c01280f682df05540b5414b8296165c0098181004a16a40c1891102d203dc23b872913020e6c1cc839512ce0d1c14f89e313da25344b9837f0ae605bca288103021626644ed4981922225de18e892782fe004c00d817d1bfa461a23bc0250026244407b8169029605fc00d818312ee04944808927128626044d88975062611da4d8c0ed05f2043c18e8fce924f05a44bb893d124e23bc2aa89ab86fe513a4d2c555289d267e251899a933305fc0c1847692ef155c2ba84b51332160c4bb84e2933315d400d8025209e51a445549778b3e006c8c542d18e720b42488c14b101e24f241ac7ab14dd203e3d089088baf1e7450b43af862a13aa117c5570b0505be07780f11299052e4808013004a03dc117816f075e248c0aa87810302060c0798da102d60d841a383810726052c482416f8ab61c3c272816f20b50ebe1178155004a004c07b89010bae256407883ae8baf4b5c0b543af8f0206040c18da102d60d841a383810726052c4a7422f91de009400980f71202156c2cb83530bae23cc2bb8583045603b40b78923045e245c1e9817f02fa3f6c7f1946d0fca3cf47fc806701460ecc407422f9246167c2cb80130036127448883d122fa1f941d78ff882df08bc0b745d791e605a41818908858f12742c1416f8ab6165c009870f09ca05bc273852d079e08ce2518582845f41a4387845509cd08ae0098021015a0c1474a416f8b4a165c192906906ce19ca0b2c55b092e128433093da82c7040c739414b92ce264c0a5816513ba058c89687810455058e0b7814b132605944ee894d045e009400980f7071626e41b6834f028205fc0b081630466278c0778d971fbe3f3c7ca87f5058e47ba119c32504571e844f6416f82d605964c9814b129a08bc012801301ee259c0c0801b030605941a38385024625cc0858fcf01de0e544f18325230e27b4313879d13cd05960b28781133d059600d8025024625cc0858dbc829723bc07680250026264c07b822f0302259c0c18d95068e0dac0bf8fdf02fa3f5c1a98141050e167c2d4814b02de05947698a610f3e1fd43fc8801108a20e468f82a70de208ac4be898528a61d543bd422b82fe08cc7ef416f845e0094009899301ee03b40be8fd702fe3f7c0c089670306)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x202c2b981430e361e6c528471b874e0e9444887f50ad21c6c4b2480b8aea24fc0a183a7074a15cc44885210fea202c8dd88130e8a058c287481392a215a44fc415982860e9c1d28521101605621b8c56d06e21bfe402888b0dfd203e4aa8e1d12b50b1e2ac82c68fcf1f9c2aa855112a91f9e0a183a7074a224c3e9891f0fbf0e8c1d2847b0cfa24ca3dfc0ef09951ef62b686ff0f77223c40582388e4f15c42b68a408e370e841d383a50dea4edc44a46ff874e0e8c08684f28def24fc96b892489a315e482744cf899e14642684031859600c235ec2e902cd19be59e84831691136e22584db233d19b613e81911a6d195e1af83e08ca3195401445d78c4a127c21445b185f20bf462945ab8092468c07c45a988aa4e522d2c333225d167e2cf80ed01e22e522cfcb7701de31622cbc2a110260632298c5c90c6600a2274c5b10dfd001e0038990818f001c06344df800e25f226ec0071171135e00388ce88ef001c32b4053800e014a231c00712291186003889c8343001c0d0411d800e04721b5c00711350bfe003887e814f001c05342e9800e21f2115c007128d060e00388628303001c42d417f800e20c20bec0070fcd047e003811e82cb001c3ef414b800e1942096c0070e3503fe00388a281f7001c35e4067800e03ea014c0070b550096003802880371d74463401580ce49a2009d2810f21002e343823e800f004c00a8181004a060c003800b02960dac42384d722461c5c5c9400b8016004c00a801b0cda03fc484401b825a002e003801312ed001e00980150036001c1af941d02ca08ac005866f08c211640be87bf0a62160a0bec013002a006c1af941d000e0594115800b0cde1164230863d0bae05a404e90b902fa0e4c49e8d61067a160c37887f50ac650b4400817e82cb24ac3d289368037004c00a81650cda0ba400d4007802606040be929f000d0a661b2872682cb059414c8a2085d30e3426e82e909d211da174c5a50b3e165c2d4893b142a1eac514423381462fc43f442098aea125a0bfc46323761bda096c12d1c79059614c879b143900862ab82328027004c49e880f002624f41cd83990f3e1e6c49589371326052a009c021126e004c1ca87a7121100860098395121213a4104401380260e6c484802101ff1eec4984013804224c400983990f762422009c013004a060c0be816501fe21320b2c90102ca1e048968013004a05fc07b8d9282ff03b44774165804224c40b2890904ea137c13d88fd11e623dc4b3891c82cb0bd40bf8013030605f41c687bd109a20ac1b282b50e3a02dc49b82e905fe2412010c25d04ee0a0413e8021121223dc4a1816505ea097413b8281004209f447b8909128605940098025030605f43de884d06ca03fe07f82b48f7b2424181890082cb242447e836f11de1e042c38391122e2144429866110021fdc48e91b911e60514896836512020594760892b124641a43de8936825b1eb4096499186c2029a4c7c6dd0c621b7a063c0c9018e00a408e92b69317189c13b898783da01140f349858bd64e224c0c73f05220bb24bec55f0e1e41a432d864f0f221ddc195861123f216aa4bdc6231d8925d62bb816a92e712d4a13497184e644aa4b7c49d1b7125b62e185c10f1925ae008800d025101a611d8069245a1f8a470cfef025e3c0a2aec55d11c1084600282108957153c255448d8aa612324b4c1451a450b8619982e092cf09846d7482b86ca20aa0d7c557035d244e2bc891292bf0d7c6bc40278702009a2a3c5570a8d2566024872a929f170c90d4867866a219a061c3310185104e20992e492930d5c7b549478f0233c216cc38705b108f6191823c90b70e1c42d48678686219a336c3670cd920d63c0921e88ef20d423b4943869a0d3c4a3482b830605f441547bf9332001a3ddc7bf0f7624ac27489368cdb198ca0e45e186ce1782010c013004202b474a827d0cd924ee3d687a9142d249e1408172909b060c0be92a68f830abc18f401b803628723b4c55b0b051cce26093a88ce31b14369825489d34f940a544df828a1e044b344dd8f4e1eac53444d7830605f41b182b286d70c6c0a54337a7f6160a112c2250da60872027c471009d0b7e257862e854b0c3449d42058282214442988450fee0814a2042998f4e1e8453a420384be0e4200ac015000e242414c831b04050a660038909040624240a582098f5a24aa101c7a7126d04de2b0914a825b1e7c51040b58faa105200ac927230e001c05a8015143a282c314801b8f46285a00ac927002a0c2449b4015a742461c00380130036023c3148015211d02d69d0801300364aca00ac90911ee0994498400792ee005418b80150026006c10493a10ed2001c1948015030605f415a82b30b2e16a4096872109ba137c26b93a10106082407280b5070a0dac19c83370b4a167c00980210ce218b420e80ad08ce10c429f856311e6175c085813728a20c0453a412d802a05f4003832903060acc15a8013004a03fe38e80f8816b001c1c08904802b001c1c288f3002a001c1c180ff016a264207fc977000e0e041b58905028624dc48088f70e62348205ac381070626ec4dc8143070a006c0128123021602d44018e72816b0e041c189bb05f20a1c1a8836b106e1f041528393204d005605a893d0f3e00540a5800707060e041c2836b134e26144fe89cf13ca) (ReplayFast.packedGroup 6 0x28e41d087e9135e1794326855f0de2132452842c18f4a1382106c03106e213820c5c03109c2062c3d28a7683171e7c27040f989c21eb401880f909c1056638b858c8063083427082c102b2062c3cf87a914e213ec3ff88f102820e941d384e10a92159c42584bf13de0d7418c8717046a275c1be8031136a0d5c0f9814f116e0c9a018c4fb0ffe138447884bf13de0d74018827f1a8d0b0647884e10a9205041d383a50ace224444082c0841b08343ff84fb91e213842a48141074e0e942b38520841b062c96b820d12490b0607782c0841b13843d489330316512447884e10a920e941d385670282224444083a109921bc4326891911e21fa447c418b89f623c4270854902820e9c1d285670f3e08344488a230fea150c0c58a128a8723c42af944b0c96283c3f48996831723c4270814101de062a148c29117d913ee3d684e0889311243fd44f18e821cf4014411d83f60472270c0311259110e115853f084718cc8a842fb850e0bec9a543c98cd21e521d1c579023e059a1b5c6250efa0dac8db420d8f5a08321b8c7a50f5229aa160c3a1074e150c265420d8f5228620d0c2810771062e1d083a7074a150c42641598f3e295a07cc7a5143d00c601880f902b21bfc3de895c82b305642a7814103160e841d383a5112222043df418b80621c9c07c8169006215ac4c1415982b20dc44a981590dfe0dfc0d0815903161bda0d0c159006225720c5c0310ad625720acc0f902b200c40d0818b14921ef40b4897e834300c452e87bd02d226220c5d2d702d2062c2aa893e8317050447a8031074e0e942b9837f1092200c211892882b303e40ac816911ea15ac1d383a30e5e1eec2784159925200c601880f986e2242a018c575074e0e94018847f0b0606bc2a0855b02d223c40a088f5124a24fc2b9885d0ad100c601883a1074e0e940b488f111ea05042a9857306fe22440ac87f510da042c3f488590886241c47c89030c7a0ee43c9827f127e1e744994031923215d42ac8583092e13ec01884b510ee03e492280830342143c03e935322fa4664106844b0792300429f8005031508361d0820c834312d443b9245074217e48be8019001a068473884e31cde138407b853f0e3e1b8c2168028834312d443b844b08aa0f1c16085890a7e1e140d045899d723ad4357893285830fc493b80530ee61d1429f8e5b120e372c1608e10831707ac1cd81e8806315d42ac858309f60e842c58589074600c407c887d09fa42fc787845708aa4dac0238f7721c241b41e885cf0b8a062c87290df23061d943578dec90fb00c427d83a1074621f485f8f0f25a6144243ec4fb0aea15642c1803101f212f492284ff10fa41948f58f1f1dee3bfc77582cb0262241c1888f0290fb0e8483d90d320760b2c483831105dd03e61d0887701f2419420993ab041b434c3cb90ce81f3343c7848d0d26cd00c62ba85590b0613ec0188877041a0fc407c420d89f615d42ac887d10ee49140b483a10a1e009c03e916b041921f61d08009041921de1d083a31d163a249b390be81f30e84287850d0bf245f400c800d01f2083643b8da31ff236849b3403189f60e841d18031217e491427f84fd20f640ec86982cb120e017c00488771ff100c625e85750ab2160c27d858b0b120e8c22b845526d647ac43b8f3d1fb6403c7ff820d248a13fc27e8fe31fa200c480a487791e203bc492480f8aea490a2ebc661221a44a436d870102fd0dc62eb880f06e121be2ab84b527ca0f9438788ec901f203c2bb849712310dc62eb880f123223d424b857506e224a242dc3e907d6163c00683ce90570f3c2a3481380fa45f2407c81310de216c415843309f61e9c438880f131121c62ab85830a5a1c3c834945f1dfa1392437c82b0aae4a42409c85b105611fc2eb93d10f4e23c41d383a50282154c49c88f9123e41a4051881290c717e415e485b8f4224fa409c56f102521461e593950b9e1e32415c82b11e1213699584ca902718f49ac480b890a11ea3f3c34f0606449442c44fb89f61f9c3d5880a89f7204c405838d09f621344c6855b1061213640985770ed224fa423c1df03ba10a2418c9750b0520ae1d083a7124a084e2a780ef0426365a409c7a11017242c0b484fb11e9112643884488fbf4f346c8471b9112220237fc169128913ee38d84fb093a246237bc6ff084513ee27d855b0b0615d4297871b0ae6050c1d383a51252246437b890b0f5624cc619866106ca2e9c4788903124a3b042a7885c8def1c6c48c857306fe13ec3c39449126623c408687a302b224e42a786f68e3713ec2ad880b10261e8c34d84fb0ae61e1c1d083a508fe247c38d89390f261f7c37b863d10ee152c4378442902713ec3f3880f8ab6202e2c185750ae60dfc494810d02b2154c47847e7894624ca38dc90b0baf1eac49944fb927e13ec23f849d094615cc3f344fb8e3613ec086892889f715cc1bf871b127e0e9c1d18e7302b220142a085550aa2153444585830a5a14bc409880b12ba1e6c27d872d0f3a2554407896512c20ef45d387130e0618942eb84dd0dba07743be4813927e15cc1bf81590a9a15442aa83a10746204c81b895b077a2552409c93f0ae60dfc0ac85410b0614bc29685510aaa202c4aa879b077a39148de8965261e2562405c93f0ae60dfc0ac854d0aaa256a38dc5750b06150429281af127e)) (q (ReplayFast.packedGroup 6 0x1ec63ee90fc8c672b848dc8b4689531e943d48b6283ef011c1e9401fa6760d7c2bd827b003e36d406780d1028a15e41c2839d1b12254407b80d3095212d40fb87b0895315ec3d884910c660c14254848b200e1aac7f246338f4a2d8a00fc57b02da15ec99d827b06be351c6c481450af20e1400f8633096a22040fbc30503ed18ce069857b0012124444083050952122c7f290071f2e1aac1188ade83ef0d7c13d90b90f02157c29f93fd0f2218cc0fb885c931300244c4498d8e8e47322c2d1890b0a087a4c4c4912005260e18b945d224525fe6738687187d1e3e3d2878e92fb187c01449779fee04bc81c49658bea24a24b0d1330be6493a3c7c79f19bd0ed68a8878f0abe504a14ec29d1fd9008e01183b52449012e13881f506be012a4aec63d1a0507e690e81f88877064421d912292b712d4349895b011d1a4e023804309c507e60fc869292b701bc039904e92b3481c28649558a4a148c45c93ab0a19254e2f781ec928748ac45289428b9b115c110404b8b9a012c10f495186be0c746a543a3a3c2508a00fc01f0022033c1d141f783ee10c24a3c93d0a1d25164a0877e923b0d1c48e931b0a1d250e8d181229283107c49f842688c313c4230877a927f011ca1e493da6a6142a49dc58f262d24e6617850a926f4e5c11049118e262442499c8a5252524c6922850a925b01b496e492b863a4902494c6dd131e1a6229dd2f90a7524967f3908f026240a2491d0031e2204bc81f491f8dca3b3248ec53723b20d1a17dcb1d150a2bec58a82fb15cd246613e89a0922f0a1c076924c922b1e7c65147db8a921f6a0a8c31b02a1242e08c82949213107c023842683071b7436d86110305241e38a8e40920b09f46d549038bf217b42134423896a142c03e92428457108c1154901a6d6088247ec7290eed012e02591fc916f478c45b8b5091f32a1c5928ec115d123de3d48b4e91eb051c6ff43c986ce1c341e4449181522a340768aee891712442458483167112465a284911661088e21384210b8a0f4a0fcc1f9044523be184935c8b6323c42d888ef18e523ce0f59379084923c62d883090606311a477c3071881233e4678c53196e1bec65648cf995e315437a8c4e918f120c5a348b98a4a4ca245bcb670df62bda451c63b005116c618085b08cd719ac32c8028913b07d4137821c91370dcc1be8c1c8c43185c31080288d7b0e2c35e48958976143a449c59b0b1e1ca2377c4bb0ddd1ee600f84bd275111b6039846c8f6b07d4139821c8f631ec45b387b916c91ec63da87b116c5223e3cf87a516cd22063cf87a916c921fe3d6887d8f3e2c7a43bc079004921ce2d085990e9521b60d881e890bb0e4c18b93869097006400680fc904b09ec0ff44c79f063dbc2638f3a8bff1dc42ff47cd860603b468047c986ce0c923c5c78b114d1f16078813a8dd31ba406f84c08d031a044a047c38bf61d523dfc1830db11ef62c992fe8f7722948fb4795808247f21d3c3a707a100c601887cc8f1700c43e1472780621f2238fc0310f891bfe9738124847f09fc11f46f784ea136618890b906561362336c35f04fe42e2160c35f058119a62a686fb24e1195e25183de8baf0ddc08584fb81de51421d2c41f0bf223fa1d0c31710e50dc61c2865684bf09ec6bf423f8cca46da119c05f2876009a107c5710ded0546313866d0ef902d6323823280172a3c0a88b5b09f6002c9e88b570f562c5c3d18b5925ae2d2c9f28af11d821fd4400827b02a22d6c27d800b27a22d5c3d58b1702d22aa42b987a316b24b6c1d0400b82a22d6c27d8ac3041e2c5c3d387ab16b22d5c547800b15b602d4554857304ee08fc12f8b35160a1fa49c087f484bf097c27d423f8942175a05ac14102a22d6c27d87a716b24f9457887ab16ae0dcc561834d047e09741c7825f160a0a1c4a48b4b28962cd42a987e9016a479212fc62727ca06b418a81e71eca262c894865b0339002e547815116b613ec58b87a716b24f9457887ab16ae0dcc12f823f00162aa211fc4fb0aee0c0c2c384971669002e0058b40841f05445ad84fb06c21e4c0b4863d15520dfc2b9823f16b21e8c5ab9449166a2a3c1ab80a30fd21fd43fd880111be20940ad820f15b646ec7d58b04841f07cc107825d046242e41d28798847f05445ad92d7169613ec9f28af1151e3b043fa880102d22aa41b083710cd1054627d879b0f421e745ac8b1716ae0544561835f04fe303c5828a8f047e29843fa88011a3e05a4554423f81ca03b40778af116960c6438b93c9073905463ce8b570f422c5c3cd8b59151e155411f8aa906fe15cc0a88adb04f208d41c18af101da2164a2887f50206042c40088df160a056c1898c0f01720cac19682ed19e6095a11fc16909f505465a08a8f0aaa0d643ce8b570f422c5c3cd8b590d0e46e4a37823f10061cb43fb88d502a20c743138f0d0f151bde34080bb237245d44a04669a2362b6a27dc4fb16b62d543d687a90f4a2c5c5ab80b116b1162e1c283e08b13159c2418543885646e405d8687278113ee3cf8b5489c30d741f044c9a4fe46ea1d3c01109810e963988b04874346ec5824371a3722d02193c8af0c4a1b7c97c86dd0be6060a160c27f181d083626b84dd0a15062e2e783ca81f31d1402f403191e213842a483a5074e00c416085670282224444084fb0ffe03e40c5820d2892) (ReplayFast.packedGroup 6 0x6862a287f4803f00f400f85e10eb5007e00f803d0f1e215c4d987a519aa03bc0d0874f18fe043c39c9049202a198e4b580b6886f02c4640857b02e600f41c284370fb61d6a21bc78f06c21e944ea8c630fea20f416883a918fd02c601e801f0af6327c3d2879f19ae02c466c436f81da0c1c6fb4203869a0dbc101403d8f5a00f2019c033095610f421b884c807b00f499d45459112447a10dc7a9152500f600f803d0cc619bc25487a925ae002c54985650a8a27245a789990066086a337c03d0cc632041c28825095100ce3fa80330ff1198e01e88808b3b03b46fb457d86ba1672241c10f0e72447a019c885006500f601e8483190215f499d4033828200ca2bec57d0bc30e143ed457d803e002c2b283850bc213843cf85450502189c2be89bd0b1515f62b285450fea1fdc46f88a10afa11fc36e9305161917860d0879f152e1e7c2a289bd0fee228433745218e220fb4187865b0c9e05f46f8448b9a521f12241c03d111e159c241888f0af60d8429087a50ace2a542a289b90fee2284463857c858b0cb41ce403d807a1514162864d0f92342c37886630ace264c2f0857d1142151443e8b750916313a43ec8830fee12fc4c546638c9a1bc468587c906ce15142bd827f0582198c4c98d4708fe15943ba857d1ad6227c450867b11be1fdc4418e2110fa2dcc2458c4490fb12fc9448b828c971bec94442c5807a21f42bd835f0b3900f64c9888f0c96157c32686f1120a15942a287a5171e32b40a080ef007a4994a058437058a221a482c88f0f4a15ec325855f0c9a1bc46c48a9516a20b7c57b46638cc624124efc80911d23882337c66f0af9277638b877e93b70c346b149d986164c8a4ebca8d0fd22b024d7c10f021a2a7a4c5d289171904760c8889c818f0c5413b81ad1316031c206811d1f1d1f6e1b083e08a430a046c0448b91061fdc2a284af01de12aca1084398872132a0bdccb10e5e31ca074c72f01d1007e99d852102f626bc00f85670f521e7c6088cdd25ae334c5d0848b0fb526be290817b0f4a1ea466d4521935e275c29049af82f626ba4ebc279070605ec3cf81ff167927565d1885918c505ee4ea817b0f5a17824eac17b09161484640817b071609e433781ff02f61e94463466f8f3e19ba0bdd33b0a42275488e817a8437159c3d48b4f04362a4a0bdc17b110127560bd84a893a714243bb487b84ee30b20bdc17b26751ee6313831d0efd05ee4e98c810a4209e41c585670f4a05ec3dc81ff06c20e7454a83610fd2086c3fc8ce1107221ec31e945521720c5c3788c87122e319a0bdc58b0ace15140bd49d3803e320429082790716159c3cf87a513a607fc56449d3803e2dc460d823510222fea3e2c2f90f890966090825886a30c041a8828701e242424e8c19703dd262642c8ab48f731e042bc81450abe26249fe864f0f71273e1ae83171cf11a3613b868d1c4927368d2934093931ea456349c78f3e2be24e2c79f161927065da864717d526fe53d80a31531184e34686128ffb1a240f444838ffa215c3d687a518062e3c654848319591ff63d687a5171e314c3fe8ca8937b21643f48bfa8907120c10d49b990b21fa45fc49a782160ddc4c8458b8f3e2a5a290c5210b161ea456f458b934e162c4dc49bb86c20ea22c5c58b267526e629089b78f3e2b8a4d3c5210f4a2b82290c5212676269c29089b58a8a15244d9c7a51745239e085830111cd26c63f480a31bc11ff624188108a431ea42908b3926761ff42c58521135f1e9459d47fd8a421d6e3cf8b3c8b131fdc15445218a42122c00f85670f5215f445087f713311486290933b0b12162e1b0858b19011c16388870507da0c640b286270e821de22c4c5890a424cec3cf801f152e0a041c287510ffa1d1409083130eb51ff61be814115962c3457c81f30ffa1fa22c4c52126761e7c00f8ab106fa050c2c48c15175207cc3f483570fea20044228d1f1ce60a14642810307021d1418982ec93130d843c08579070a051425a88570abe45443c8853f0c9e10c404b809917de4e1a290c7a50af6007c5648a950fd205043fa87ff11be21d44d68aaf0af22d1c2b3842b090614842568988935b05540b649a9935233424d3c9a717491e2e3a2878a93534b5c66449a7a5ae4fb23c5c313115d18263c586088c7318e421849a18c8219145db495992b2142a309c6130db91a9618386a493332a4c3f48ac690bb217453f499795161fa455f46398c720d1a4cac67d1775038e0a380e2922f0d4c48b496f877a25ba168c37905a1264e00f800a85231cfc148440f881e419248dc76f12350a961c382a4840b0d5c10248b58b9e22d2168c10f05a124861c58920932303b4a2847fd86ae1ff2096c365025a1e4210dc545043526261be86870f3211ec39693de8fb70d5c3ed421b8146086a4aec0ef189d25465a2867f15ad246633f8ca690bb1fa4559460b8d0e2b522f0cb1109062c4a252c1e7263a07b21dac71f1151007e1da83052676007c8c9888e876b4cec00f827106be0e0c1ce83b5094a17840258663111d178612781bf0bc2223a252c01f23264cea1dad33b003e464c254437180062574a22401f99024cec00f83b506e2182c44743b5876a4cec2bd8d88876b15ec0b6857b2676007c1af885d111e0c1433183b50c9a4dc448c93c5094a262248cc6991231217699d8371003d))) (q (q (ReplayFast.packedGroup 6 0x28a2465c2f9050e1bec89f4821858205ca39dc5c50b961b7a20dc32b1ab50b0e1f486ad12a5006e20d804707a1000616186e100361cec00088cb104247ca49ac28907020c2c3a48d2c89f715b408684fa803f007c49a404f803e013a515c01f160d125600f84949453007c5ae4a27803e2c62512c01f166d126e00f849a9447007c63c4a21803e2d3250fc01f17b1287600f8aaa9437007c64a4a19803e2bca50bc01f1589285600f8b969427007c5484a11803e2d0a507c01f16bd282e00f8b609413007c6614a07803e2ca21d7d29d248a0eba500c3150ef927564ea8a00940b1e9c3d08cc694071e6c64c465f8cbe47fa2f8c5f10b171e6c2c54a0197221e6c5c749d58f4e1e845d849c5860e04ea2b8c50d25de143a0aec57102b926e6a12868e806703bc2a784af0ada050c01949b7889e08643ae934e930320242b98de891ef2f4c3ce8bd08f071e0c3c2802891930d3c8928d96912f265c598488f8ab611da440c329262121fe03983ee82c720040b14811997a4d5463d47dd87d223642f7877c8fb3260439447b18f621bc444b87dd21fd1efe4dc87bf21d6100c86547bf880e23222b2c2bd0ac9158600f856116311e2e3978c6e8e171d9487f45f18be21e843ce8cb28be333bc3d58cb68b171e8c3d38cb48af709f43df4567803e2b722b0c7ab16b915168bd82bc81f703ec99044bf8cfa2cfa254c27506223e3a249c0bb1515121e05d8aec86f74784764436b951602ec53f401f803e0dea13cc19f05020c7431389cd13fd007e2bd801f02e5086e2f882ee803f121c25492d706c209e414b836b04361c2c248801f097e001c2b087f90f22221437882df099a002c28e87411022451424944a984f22202243c27909510dae47b8279a676275443f878b0af609e4447831d02da031c2c585450ace007c408800b06d6121a2a2c58b0a8a27121a5c2f706951e7ea1c92928f17007c3c5857b289205ca3c5c87f0ace26dc447858b097e03b43fc87f31072204423f84870c4a1e7c005878b138a0be448b813d0de2020c3bb877f12060e6c494479f911e159c40884870c4a11fc25f87f511be007c43f84ed0a8a27141898a010f3e1f6416f8b490de20df43438d4e940318941de83a5115d1e7e3cf8b52890f1e7c24349ff850230b24e3c9c715c5185e30b877c93fb01bc092454984e644f21a5c34b1c9915162a4854493bf0caca1f468185da0bbc19581b5014d0576340917502b925764ae891181da03c45c64545821e15123ecc4af0fb1082e4ef820b177921c629a8527122250c2432c3531d5905ee276817a845714bc115484da89621c2325c54f1af515362c9884c89b74f4443242958a9a192a070c0e105290836106915088a7114c26d422b8a4e08aa4cac32d2769082e4ef8994831f063c82e820b1a29063e83a818f213d27ee83d90cb20a640ea4fcc0e528a127de0518ab693af2a143d38a9492a32544343867d15bd18762c7861c93931ce44e4486793ae2cca346c17f04ae1a3443349f5836218640f649f387fa437a4f8c9e90eed27be12a82510bd6219a0cbc1971a6107f60fe82568d4f40fc27790d8855b0ab40f446a19a8627bc35086a721f127be88086b321f527b686984ef2075121e2438b488203113408049eba45e06aa4f4c5930b1e1d5240cc8191ded279e33d8830890f121c59749e5a69200a24efc68713bd278e36d86dd0c22052a4efc67f17cd25668af8958861f0c3c8bc49c781762d223d6cae325ae2b62376c59b1d610a5637682948f5331941eb8c5e8deb1bd45bd437b8f5a0dec3d48af48f5b1eb41bd8ae7138e2756a24801e939b079c4c39336938f0dec4e3461d8c3a2c9a0d0c1a11b212466343891893931cbc5c2457d8e5e1ce4585437b803e0dec2bd887f111e15f4440437b86ca15846198e09095105761bd815c937b1fdc76442f386560bca4dcd08b1e2126d602883ce93672784a1e49b180fa04924cec5c9281219da4c9d0b7202204d478d488d89062234710498b8be600a24b1c96b0e55245600680f6920b47b468f48c7855203bc2a78d56890715ac24148a186fe1cbc22747ef8c6e1b1a2cbc59722f91f5619589628a870d5c4d8448b85a2043c24544158ae6150a09dc0ed0276105428c4437896a23b220ac4370fdd0d36085830128d90a8e0a0834d01da154c05194410ff220e43ea82f7050e0a8c20a8586913f144445c84dd22a11a0605d868090fb0d6c37d8ec111b637ba432c793014a1c040b2861127ca0c741408f650bf624aa23dc3790ade11ec710879907aa002c396850a909b0e1c0d6831502fa473241ac55709c920c64ef88c08fb7186c32f86de8fb31bec31747c58c7a4eba3d2c4a313391e3e25188308eb74cd496f47118e120592337d395235a1b7a306c16522a104b62ad812c8bc3154c32280a30fd24eb430645bd8b561a2a009c0a50f2617241b0855b0f020e0c13881f512be0dc441a801302d22734432459d8c32072c8d445978bea1596922825486c71d147398103101d04761b1811c8a8b0be428cc59d10b10dbe1b78858886f14643ec439f8b7a165a058c0b116f203c45cf40b181da03bc630403d86a60be4a36401f803e00f43d48b38803f1eb401e801f0a922e949f68b8925ae26d200fc0b10aca320401e8437003e24541cf8b891a16215c2908bff193a31c4154810f0e72) (ReplayFast.packedGroup 6 0x2eba2cac5930b29126e3c58c6a85271bbc1498124887b10f4980905109351c1e383882a8faf05bc333c7ab0ccd1f360b786550f562c72391c79b19451c6e4ae891116e91c1e2a3805128a5060657a80ed030118be7ff862f2019199e3ce8b1e85670c5c159465d940a280c64d46558f4605ba328cef10d463bb2000c5e7000118be1fb8ff88b1b18544be45878cf2002424888b71fe5153681e90ab02663c3a2a1c197222914664778b1d05fa2c2a28ac121121513ae33386508917049c92f821e88ef0fec78b43e5880e27ca1c8d07f211a13bc81143038f422faa151c67d186d083e1078c8e81f703ec014425980123fba096c3130e8a04b496d420d860e4d3a102c71b223d080e1a787cc83032bd40788baa82df2a4c09dca2900062ab40b48b1b041a28a40018aad040a2d9407c816916360d3c09d8b4f0a9e0dcc257855b27ca2bd424587e706062c24a36862f02061bc49eb879104c60cac93140f982de28a40018aad02d22c6c005820516ca156c2bb87a716c61da407c8477060a1d046d284a681f304ec5a78a2900062ab4549854f02d22c6c1b9820516ca1e9c5b193e515ea1f9c0058ac704c603e412c8b0882df28a40018aad02d22c6c09d8b4f1526365c3fb8853069e002c1028b650206048440c8b0916c60bf41b693e507222bd44ab82870de225240b7413b827628a40018aad040a2d940b48b1b0f4e1f245b1413b9452000c556820516ca05a458d837302760a8c005856b0f4e2d8c3879069064a0cac0c082030f321cb439142038cf625445148003155a08145b2813b07122a4c0b48b1b0f4e2d8c9f28af506060c94196832b20d22b1c1b982030b0e2ce4886865502fa507a101c003155a0e2412e93ee830328a41028b6527ca2bd41818ac711c623ac3fb87d71332080c59c8adf221a19542a6831503010a8e5148003155a08145b28169163604841f2820c827728a40018aad040a2d940b48b1b0aee0a8c09d800b041a0d2e25a870f0ed219742a3413b961228a40018aad040a2d940b48b1b05fa043c39c834b16c64f9457a813b15250d2e1a58a2885472c245638a2900062ab40b48b1b16722a4c1bc820516ca215c1518af4827704ec28b85188697000c556816909d50816102858c85ef0c6c4ee420580062684556416fa7ae2b1a07cc2f7050e21942a78949040a0d2a001c16f0016000c5b280f906fe2694549416f952605bc584810b06ee000c5b280f901da15cca28416f82de2c6c514857500062d9407c8297070215cc1bf879b16c61d14189877d0ef62a4c2e180ed28a2040c92187d881fb12d425e80fc82df000c3d08b648007000c0b744eb8f4e2c6a106c7a716c5000e07c85730006002c086820d25ae2d8c183872f02762a4a106ca29014a1bc45a782df1525000e549857306c203e40018b6325ae2d3c76087f5100239cc8dd81031612303c1898745025b13ac0e4877c800703e45148575014a156c9fe85c90c7a0d841838697161204b45a784b50e0e083428a8003073639847d589508a2b06bc0528707096a15d42ad93fd0f0214fc22685310e9222ac1f184a6825b0e04183875706a628a4052855b06c20a5c261934b28da4dc4a0982850206019c18882ec81f328a457a80f916c615cc1bf88d1163604b4584851516ca029438e8b4f152603bc473451581f21e6c5b1412d91a22c6c07c8b6315ea28a43cd83b916ca2a4c12e855b014a4ff438e863d169e2284005827b158e24d409686551672150c0f9851491a3270457a47ad8ab6234207cc0f915e916363d08b1a81f303e44e08b1a81f303e4081815513f227bc00581271ce608cc2c6815910061bc45a788830c962a4a07cc37f0ae60c6407c8a9314524f945b2945101ca03bc5a787170f5903e6085810d161203e400549f98e5a040c0aa837f0ae628a49f28b6513de002c093844f169e05644fc8a9293df39cc40187f706fe15cc51493e516ca2a4ca28856901ca2d3c4e1c71728a5270651487a10f4e2d949f28b62934305a4514492f86361df2480c1cf13dd23ee83d90cf04763eea427d395120120661a788fa8f5b0ae43bf81db043d1c8e18a877a8c8b18f4465458984ea159c28ac2750a2a05a454d45158c8a09d457187230a2a09d42c48ad715aa178453f458984ea1c8c322851514fe206400587a304722b8440185890f5920663fe87a315c11ff63c98655014a17241b080a709e224aa391c27b04ea2aca322c79d0a2914ce2c78e148a2b09d41408ade89cb09d4069437586ea3f4c81981351df10dd61ba8ff1025e3c121bac13302623bba10fc8192061061e4d08bb30c862f8a0a4c9c117c101de4978793144a285c3228a2880eb05240a38275030e009403b807900da01d4686944507060d0412980030c7a0cbc2958145139e446c9fe816d043e24bc3d284e50c3e1b241e7939906ea2c82272c0030c7a1e940f486df231200eca19812a843f5114001863d0a7a14ac4e1846b130a1ff203ac383068209d40a48147030e009403b825300da01e403a80030c7a0cbc2998539028a50e4452821f109e064407b816d0f2628bc188831d03b228b42728515226e44ca272c00b000618f451691370e461392408c10d021e2f1a272c0030c7a28b4299852b0a7205142c1936309ca341c24e86b7286631745ed8811173128be1979176945b128436f49538f3a)) (q (ReplayFast.packedGroup 6 0x47e00480b3132650cc2cf812b1e623c8c0c28f3882331c0414885250f1901de96d807702e50356308861b00b604dc6198701065a279203bc05b0db244a43ba876f0869016e3c3869b01aa09fc02d86cb00ed016e3c3869b01aa09fc02d865b0c9e05f4500405b81aa016c49386de81bb26cc47f40d580b602be2ad85830aee136c0b5409b95fa043c005405b8d8a1e1c34d809b04fe12849e884a3007604ac2ad9151065241a402d870d07961e4c1f686c9015e4bec9c991990aea01f40b3816a815f0024248862e8137016c38686c520d20fb436486cd0f024b6c04d855b09424f44251915100760f2c197812b015e0c543be8f650e8a05f40d986372866023c00893f5068902be97d939317de05aa04dc6cd00ef4b6c0b9405b8d8a0166a2a912902e5013e64b8bfd191e178464640418206042c0968afc806b4dac7d8402b839600d40e682db00f604a48b681c5037e013c214802b067e1e0419883430f0a1e0c2e583bf07860f142e780c3008245ac09182bb2852174c2488ac115962ad437d8dac8083046449086df0d1d00ae00f81cd0396013c21380350a0a49540e681cb009e109c01a802b05b601ec8b580dd2456007c0b68505085204a40df81c522da250c0b593f3062e0c741cb83470b0606bc44e824d0ab6230ca1e84910dba22dc03b901a8057007c16d81cd0396013c213816d006a13fc28284290252071403d916d0376067c0158041016647f40579169012a14fc2ab88c3240a1e9489a402b806a013c0e581cd0852109c28284ff05b605b400f819f00f604a48b681bb0a120fcc0df81c500b6172c0af8169033600ac06a91690ce500ae2e5819b005208a434d81c30cee080420d88790dde0c7c0b887030eae50f4248802b1dd6016413491df10663cfc9c28f9a80b33e4c7f48fd51fd601642ed937280b700d402781cb039a10a4213850509fe0b6c0b6801f033e01ec094916d0376071404d800f02be05a402d853f0ab61e943eb409b85b601ec09481c5006a07348b681190376047c17486df0135067e1e0855908a20b54123811e82db051491587ce80b710c431b81fc809f072c0e6804f00b5035e1e78ad30799016e92282db00b6035c18e816d1411016e01a805b0af2067c28585250b05067e02d80350af2068c0cf810305ea1cb413082d3107e1fdc2c185410ab6155c42c82cf062e0c6c32e42cf8b3e298462f426185b6016c0d1810305ea09842ad855718fa31d41ad946c84c300d42bc858280b7068c16d807b006a067c08182f500b61cb428382cf04c22f0c73988030fee160c0d7855b18ea15a463e426185ea0b4c41f88430fee202473985830ab6155c5ee856917a9068e16d807b006a067c08182f50346016c3968b6904c22e02167ca1f144609862b989a32375068e01a82db0346035c2bc8b870b06156c3d08b9a8253072c01a81cd05b601ec72885fd0bf60f9402d85790252142a0d1c169142904a62928583140d035e50d87a10f5609fa02dc12301be142c2ba8a06809f49141f24035a582073416781cb084e281c1a88035059e07340e584270aee05a43d5879d0ed2326a01ac1cd0396109c16782db006a09fc1c2831d0abd00d613081cd03960b3c03d82db232e04a4093896b0aee035c213822f0b06057c2ac91c3079a013c875900321b23efc7be8f11218600d402c80910c0a243c1da404f809e437c85f843d1eed013e0278fc32196016c7c2404f8346013c79541a38bba068c0278fba84c307340e58427059e0b6c3ab82610e9e0df21c2ccc104fd0df60e58f1f21ce073487f81bf26ea41da1a8c2db024d0b3e0e681cb07c909863978c7681ff21542e780ff09a610b41e7423da47e414a0f8c38b0d1905b63cd87a304fd007e0b9801f141e284c0b687a314160d8409d83a904fd05b600f879b141d031e1ae89d8803f05cc00f80c702da0e140b7879d104a282a063c0c706a2282c0f882cf0b124b6a0f8c16d018e0d44505801f02de284c50b81f10cfe0df413081f307120d5c0a0831325ae28842ec8d91144a1fd40038827108a1d0c11e4351803e254a063c01f1426285c51580c714320b3c143816f14221784512879d14164b5c1b08a2108ea0be497e42cf803e15820f8c7ab144d031e00f816f142e05b4509879d141605cc1c285ad144a1d442ec8588803f05cc063872d003e0c4c21a401f82da0e1427080c71456284c34d801f0aaa1cb450c831d0c4e07c43bc40c782da0d4434d8a130c9a159c11a8a19018e007c5158379050e0be418e89bd059d19360b6838506a2284c1be828103fe1d445058a191d921fd446f87990d0e2842304cec111b619a221cc553110603bc2578439109101e603c90548abf1e8450d42cf91c620fc1674183910209420bfc7db02fe060a1a8c56f1421026604c834684ff007c0b941f18de20a9a00fca0b02de07c442b8a211456284c1bc827f142e0aa43fa88df1112120c0058705003e28442b787990d0e273c2b3427f86c209fc6c042a7a28e245a0f8c16f135a51241b08a2b144a287450c838514260a1c17c80ed06a6154ca1187f910720a9c378864d0f22285c2af8a2106a20f84507415786ee050c42281f102ad0dee1bd91b888ef16cc304424b8676092a04dc1fb2836026c1289135226e1fba1f2d39f07ca11dc78747d98d56412a3c5c10d021e2f1237ccbb10df2) (q (ReplayFast.packedGroup 6 0x2cbc2b48b2481f30d7407c828906160ee408a871702cb1dfc0ea82b4822b2cb407c885706ba0ea40b640f9950e010407c80e514c2215c59740f995422bf45038165024e002c08a80f915fa1ce4596874f06020c5c81a4165940e514c38e8717165a155c25a84e328a615d40c4926d0bf2059482741898aae12d42718575101e059691580d7092e05b207cc5570e2e0c640ac91170efe0ae40ed848a8083281c0fb804102d22efc5038189008205a44bc80a50de2156c1b087f90fa222143fa88df150e382442b8b2d17aa03bc2a784cd1b7e147425889cf17724efc07c8afd0752083a07cc7310f460c043cc876d0d0a1a0c23b4041940e06242ad80411c122cb43fa88011ce61e8c081824d140e156c70480a50e121e4c28d805f0bf64ab40b284ed01f101060c4836103ee1fd44008e730472347c62d8afd00822cb43d183a915e906260cd8188848f4ddc0d9419b940e1fd440082470335098613d81912859066e0cd8a0702d22a820cdc7f51002002c0cd824d9a3e2bf20cdc3130e8a1df40cd83b903fb0724013419b8e8a281c3fa88011ce6040c407819a83ef1fd4400824d03ee08e400541f7940e05a40fe81f704c107f60fe824d0ff222143fa8801140e2a1c052816925ae1bc41348bd70c962f52134ca0725ae05a41b081851ce6040c92f804f07020c4c05387430d010936503824d15fa07dc3fc88390fea20045438169122e1bc40528d1f04c32f6c3ce8bdc849b281c2ba81f7052e07f418987450ef61df42e1824d0ab2098429a8539096a1ff491d424d86260e0414b8a8701da093418987450efa072485c835f025602cc13480091e7909a692288aa849b1d143be877b0b86263412684a7035d09360c2804f0e5107f60fe8b2c841f1e8c5ed41fd83ee04ee54387a3027507de50381f7041e07f41268575096a38a4130c3130e8a251c3be424d8016281c3fa8801048f05a411c8aa083fb091c005820f0ff222143fa8801140e0a5411c81fc848f07dc12383130e8a10d2123ce29041d066e2ba83130e8a143c86288b90a72066a107c1f713762cba0fbc1f715f907f60b48bd483ef281c3fa880102d2347c55041c5a3864b2a0b6c7a302d906ee29987bd0ea906163d08185165d06e63328a2c830b06143d38b2c836706cc3ac870a836743f43af91088347068c3ac87652031068e80b875f2039067e02d88fc83371dec48f877c82532fcc9e88af4800706245038129165a2aec9e887a300050626596879b165d05b63cd8cc48253281c596879b165e080421980b3150e028c094880302aa39cc08182391a3e2bf400585570aea12d440787490e8e05ac3c980a50a62116a094c7f70fd22a1a05cc7ab02dd013e0b68a8727ca167c0278c9118b22f5465c83530aa6053c1bf87f5289e2004094404f950e016c02780b90312325c6468bcd041e309a0c4cec10ff222143fa88010a9e0294378928902532a8400580411ce502e63ab8128809f4f94027911d1891013e543854f0ab63b043fa87f91002221402793d707920d9c447916100261bc45e682a72512056c7398afd192602e408187430372227c7d1404f950e447402d804e82db05a40b641858f56016c0b7417398ae3b0465c416d961e2a1c02d87ab027504a657493e51659047e08782fd28d90356292905a815f15d419b409b87d2166c2cc80ae80ef156c89491510e020cb44514061937e2a8a02dc7870d3601dc13f84db0f0e1a6c03b827f27a24f942ad8627023e04dc894806100b621bc42684df20421b4c25b84b90f86026c2738ccd01ee010c0f4409b8d124ad2030c7870d3601dc13f855b0f1d016e3c3869b00ee09fc9f284910f0e1a6c03b827f023e44a4327865b026e189c3bb84f100b60f2c9e981f70946240c4f0405b81aa1e1c34d807704fe047c894865b0c9e4f9403086270eee13c4004805b0ab61e441a4813705ea026c2518847133d026e3c3869b04fe4f4405988d90c5e2a1c095809b28da3cdc7a08f3f1e623ce465d85b30d0e062206ac7870d3601dc13f811f22524f94030862700124f4409b80b300b607140e588ad133e16a406a8128823f1e1c34d807704fe016c030877127ca1c3c0048491129904667c687971f1103568068eeb080a3fe2057c3eb002e006439940618c4e02bc06a811900c2016c43d80af0f0e1a6c03b827f0efe1df497c93e527a21b4c0b285fb1ec904663c3869b00ee136c13f40d58e1e41a4367877e80c3189c06a80af0f0e1a6c03b827f02d64f942bb84a309424f442ad805b0efa4be43bf87410e1a059401483cb22a20cb431d853512b201840f5819d001a36d48be811e80c3002405993ab125a1244317812b1e6e3d0479f8f311e463e1c2db806081ab02bc3c3869b00ee09fc0b593e50ab615dc25193d101aa24b4313877d25f21dfc3e18f650da64544194890d02cd035605787870d3601dc13f93e5001212849e884a300b6189c3be92f913d223643e183cb2866026c10f88d7023d02be3c3869b00ee02bc13f40778c4e0c5403b865b0c9e05f43be407780ee4f44410407780b601dca2480d50dae12840b9407780ee04648a8855b124d04660b6811900b21c341958329062a00a40be8d2c82db016c0b6855b13fe05ca0b6d3fd02e6016c8a885910c4e1b5c834852109460f2c18a84350e8a51940048491016618bc094c12b1e79) (ReplayFast.packedGroup 6 0x220c3f9888b0956132c09c84f3087216ec01c83f9076e1f2c37e45d386fe13ea16dc6ad0ba5026604c82da8dd319040b7460b8c162cc2028c44b00a213549fb46cd914a470c09246cb8aae023c4ad896a8d771aec36590e907ea43d2365c40107ee437235dd0d521820fec863461fa19a43e41fb90e08b83007c30f816f0f3a17042e191290c3e05bc31186a78f462d9a352c03f04d51a3e1d591c88bcf15a473c42cb8bce0b2a346c6b702dd178e35585e28d0b25dc7834683a1863c441fc90d88b13162484b40018eba0002340c7af168d19c620383228cbf26d426a858f0c0a005c8be4323a01a04bc820412b821a15b409580ed060e1a944e283230fe21d64930464d8c9a3c6232ec3f125820baa326c3fd21c10c0e3d583028c931be45bf4639a1f243841ff8f188c6f3c64317d0cd080a43e204cc0990a7d187678c90cd07f2438230dc4032199120e38d8009119e3fca0a9c0ef090639b40a9461185fa2322302c591078e10c22b3cbaf01da083e63480ef16fd07f61078a7c82373e1487c843f21d5017e02f85230a4a05ac0908bef0a1a143c3a482bc80bf007c2ab85590616500402f811b077216040fe82cf03a6380406341fd8702007c29281fd0ace49142fe41fd86160d7414493ff050244ec0fe405f86160d7400f855705220a2402f860326ca3a04950851b077207242c082ce8c07148c29293dc8bfb1d1432445d38a364aec0134247a2e6091c8be45ad84d204a22d3c0c31335111e2a987e9275a111a138c63108e9008e138838303ea0d7c011459f889613522c4cf0107f2424a2bcd09d21260fdc84b456986524a52251c46f08e23ee216cc27d0165092e18881ad0495030e251801e80970d7c061895f03ea012c16c45678aea4df22b0c6a721e513be7e48f9f09de3ef214dc29b2011157e99f86c904a915563bf9117076a151a0c1c67103ea060a29ecfbb1f7a0fdc7e145399f7610141fc8fc322e63ef229acf850a633dc41fb8f768a4307340ec88be8a3b1c441f24517809a115c8fe450ba1fe0fdc86940978aae12d482780970a7d141e407801e8a0b06bc00f4501a8a6007a27cc5751c0913de06a845e85970054165885e89c712140b743f3a3b60fca270c79d1795137e81890ab09de42ea26dc73b2269134625181c2899b1e6c55744b195322b244508ac0893f15cc2eb4495875650e437f448f96ce2cec54a8b5127d62b2211ac77f0efa11d436e4151846a0b040a8448b933e370c32b863108ea22ba1acc35b06b229f2244c79d02dd12064ba801e88ef12748de44478146191c22344758dc6262a234c04701ea0f32231d0e521e20fd486840f58aae03d21bec57506fa413a204c9ed217d0fce1f98494876f0fcc1db43dd87e60f72001c4090005021e0438002880b1014001445b8912000a228c4810005100e2018002880310040014085810a000a1ffc3ff00050ff61fe800287f70fec00143f987f2000a1fbc3f700050fd61fa800287b70f6c00143d987b2000a203c407000511263018002868b0d1486f443d84ee1a3211ec5df047905fe139817e83e309dc0f84437893e1872130c31704c10ace1ae82b288534e0c427422b8a7a08aa20dc27d0cbd0fb628086e88037171400d43e58f5a007a1ebd3e5003d0f263c18462878b1e6c65443c38f4e1e8466f43c18f4e1e8467543bf9f52511c16743b58b8a26d21d9c01912290e161d5872a86fb155c2ba880f096a514c2fc84e322fa003407f436f938e2ac21b3d243096a24f21a8c0ed02160dbc28b946a8533454414c878c867f1cf444a41a9867e06a41a2d04109de43fa19fd0df03531aec0d4433783ea0d7c1c18346865f1564110844508d10ba60a385590a7e15dc8d242db8c7214fa0c3c0d90c56061c18e8ebd13ba38020c3c18705b610940c4849d02e10b6e06c83f100fa1df418981690245061e3bf8313063200244b18557086d05260c3814885ab34cc54042d387d63bd400c800d043f03dc099c2d30266087a151c67f05450b4e470821e8417082c08685a6859f1efc214800285873ea416142bb8aa60a9a15ac48f000504ce09881331dd50a562a9844902990a462ad801e800b00148c4936b0896381213fc27f0d761f6213fd02d0d4640aa134c3d70005092e1c3825304aa07ec9b0824a849b0cb473c420f81da03bc5fb420d8afa002a0fbc169003d066e0cd8b670f4e2c7a0cdc79b0f422c720c4c42707ca000a0c2c73b07a105ce03e905482db50cc001413b8766000a094c4f90a3a13da04bc09710ed045618f81e681f304845f784d110c64bd2027d1530011000e0018185161d010633284a124ad000e5038169008203e408a800325ae23e2001cb2d022a000ca24813a8007281c08a8aa1009e000c5038115009e05b4052879301f20104543938f02e61a6c2a987e910b204a2027c185009d05b65038115030a0c140b6804fa5ae013a0b6c115060a03e40208a8702da05cc2a9885915d105b608a83051542000e0018b20825703b41064115822a03e4574411580822a1c7648b2e81f303e4550811506fe15cc503855b1c122cb405287090f260104543816d01de0aa425588a111ce2bf4095830509d624d4606412b877209ec095416d940e156c7048b2d00822a1c0c48cb90fd2302c9e8816c8313281c2ad8e09165a51240b6c7a31979045607c8041150e))))) (q (q (q (ReplayFast.packedGroup 6 0xb342a981f7000600bc01a8aa508560284073c3190e2e37aa050c01f154a15bc2ab8141153a216415387f50de220f444882d1095a002c41a88ed0aea0ecc921904f00421d048be4035803e000c0178281004606bc00588310cf622b2017c02f03ee000c02d8aa716a60ddc0858d1f0ae6514440184910fee05444334003803e00d496b855702de07dc3ab82cd01420d7418c87170efe1dec01880030a8e06bc20b855480071cb4166800b000620c433e8b48814300c42a9879d120a2be201ac16f03ee00bc1668553154e1e745a98d1f07ae200c8f38aee805f007c0b4802e80631e74558402f81de00bc1eb831906ba130c15f801f059a273c018815107c202cc19980e5006a04ec0508f3700c2127c37c40a19d020282072c2810632241c24540a18c4e0a0495084a5042a45b4a268d9e806300bc1eb89cf01420c641ae84c3059a05bc018826104f6064438a85bd126d028654d849f15c500c62ec8a99093e2b2a017c2cd0aa600c401780a10df6241455840a185760b32018c03109860024054801f059a154c05286f10142004c0598f3d054e34ca050c05b12a203447ce82a7153a121c566403d82763fe2018c031070600f402d80d2807b00c419a832909860024054802f050e0be4050803d156220ec3ce828102dd00f6085803c814302cc79e806101ce1be2018c4c3001202a415f801f059a00c44a180a1005e0be418e8f35014603940308acb01cf15cc4d340e586be257c1ce828101a50286093855b00b64ff405281c30b92028493c4031803e00c42ad805b27fa029431885c90ce6028600980d28063130c00480a9005e0a1c18e82f91f9e042c7698ab0805f2a7424f8af880070d6c087829702820ddc2b688c109f651444018807100a039407580e70fee23540bc886b1082222c19e8def01421bc415b82851d520b5c09a84f5025212cc035802f0bd200c40ae8869118a0f7427492b9056a000a166c34115d60b345888a8906762a8c00f835116761e6c3d18b3d02de215c9e8828116662af41dc8357069a2bfa1a8c33b154615cc1bf834115d60b345888a8906ba0c641eb8b3d0f3a05bc1408751181e0ccc57f810b0bae51447348b3286830d041a887a716210d461a0865506762a8c1a08a8906f62cf41b0835107522bfa1bdc79b06830e8457f828706822cf400f837b014a1bc459d92d716660be47508a8887430d0459e8b3b06f64b5c599833b15462a241db8ec100161fd40b1812c86f72cec1a08b3d00b605bc3d58b1086832cec19d8aa306fe15cc1bd834100150dee19d8aa30f3a05bc3d08b11004615cc1bf801f0aea160c54489a713222bfc0818602868304344c88a888677007c0b48b11059b1e8459e87ab0f4e05bc02d8b3a85931cbc5a342799d024a8211ac98f04690936564824d0f4e2ae2126c01f04f22b2c0b48a9906fe15cc126800b014a1bc45648a7d0f4605bc140944909a2008c55e81af0aa62b04077813b11ce36fc55b888707721ffc4c442798f362b22126c24d157209e400f8169096109e6564824d157209e455a88570f362b2a13cca7d06a6007c0958169153109363d38ac88483073c36c40f7962602ee3d087a71692016c5a34099a7a2016c50640238176007c250815508fe008c059809901a209e40aa809901a2007c01184a1016602ec795801f0942026416483a906c2090401180b3017600ec140847f138e3d747c4823115ae29fc2908ab28133007c01180bb00760a0412582c9003e16042bf8023094202cc05d803b05020554061824d010603dc9da82550682026207bd335234a205c07b8f3d025e3d0a04cd24507060a049da833b065a0d0c04c8ea5039a1b640b693950b9612dc21e424d870602ec011801f00760a040aa80c3059a1d6c72493b503960932166c01f094202ec01194788593007c01184a101760a0423f83b9139e02cc0aa80d104f33cac377815b1a3e200c3fb8997082a2172011c01f00460b2425081550f762294166827903220e8418b86cf04bd0b361af8281018607d49da85970b0a1b240b642c98942030c499402386be0a0401140bb8502027405d835f0047008c4c1827880470d7c0aa8ea512e21b140114279803e4f44250847f0cda07cc120c37b151107ce2b9815b03e610545458aed134e2d220f9ca7f15c6269c566415b96021054567415795c210545a3414393ee2a0a05dc01f09420a0405d815715122af41ab815b10061fdc41b814305aa3b2437c80a506c21bc41d4891715fd050e0ad88071052200c598837f02860ee44e78aff15aa182c0f9946f059209020abc0bb0ae611fc0ab85530146056c55f8803100e10ac3fb87d310b211f455a8687139e2aca0abc01f151610ac250837f0ae611fc0ad8807100a1f4c420847d0cf61a1c53f89cf1f560b54541810b05f21a5c14382cd04f22a5205dc01f094215cc14086fd0176124c53f89cf1f560b54541869709922a54396831d086902ee2a980a3157e02ec5598383139e3eac16a8ab706a6216417c828702ae1fd237ec57315121bbc4e78fab05aa2bfc34b89a71676016c37ccb3d152e028c56546cb80de1b2a306c55b0c190dee5988aeb15aa0dec59e46ef966202ec56a45bb8d921b3c86b45218856111a265d245231205b221cc26f0a410ede2a780ef095e15ac0a0810d06fe08e4a27844f0432200c40287350fee) (ReplayFast.packedGroup 6 0xf368d683cb0c7e0f342c7809f0311119609d90c288a3114416642e58786002c1ab84650ab600d40f181db03c2132483884b3063214941488955058224cc03792e11236023c15c829b00220b941ce835f05aa3df2259c357096511961ab8465031218fc259c35312b5119628291ac878709a486c42ab9f5e2b5a113c55b08ca073c31382df06320f0c1a883570da21b0c3308e310016089c15590d920fe425c87186911f7a018c1e085e288cb0b7c232852f06310aae219855b07b60784259857307ea156c0f181cf03b613248419071007e16fc15590f323e6206c8a7918307764ccc09f84c31efa497480142ab8e9e416415f82ab08c515ce1ec83f50ab6158481f905908c6078c0e781db0992420c83886a5265d089e2ad90bf05be0c641e1852f06a21b44361848d1c62073c12a90c311f6089c7dd455b8d06156c78483f51e1d15961fc8f1a8ab71a0c1fe8403217d0a7685983f721490a6e14e829a847b1dac2db823c8ab3119c2abc01d0599149e29383188aab1abc0b745479ffe3fe41fb900c8a430d5c18c44fb8f421be227bc4f707ee42ac27cd03d02623ffa27bd0b309eb4104098900c847b1abc11e44e99f0a1dac7b1436b86d629ea242c2cd02de121458944d186ae1342270c5c922b1137e25a80be89ab07ac0f7827722bd134616f8318899b428434f909e899342ac85783f5214912ce84b909907ea424a01ac035218642fc1fd90ca806b00d486c83f721d500d61fa840121bd007e01a801e81cb039400f40998132007a258c60d003d12ae8aa801e89431b2c00f449fa8c2007a24ec4f7003d0106020801e892f134400f448b8916007a22fc45f003d11de23b801e81eb03d400f446988d2007a05fc0bf003d124e27c801e812f025c00f4187830e007a1bec37d003d0ba6174801e865f0cbc00f448f9386007a104c209003d12368ab801e890f20d400f447da7aa007a163c2c7003d06e60dc801e81ab035400f40d781ae007a223c707003d02be057801e80ef01dc00f422f845e007a222c86f003d070e0e1801e86970d2c00f443d945a007a21ac769003d1096447801e882b1e9400f40138026007a1f9c96f003d0086010801e87bf22ac00f43dd8a8e007a01dc03b003d0f0e92b801e814b029400f43a3888a007a1d0c497003d0dee3c9801e86ef4f5c00f4371a7a2007a1b1d15d003d0d5e2ba801e86a7155c00f43518aee007a1a6c4a1003d0d0624e801e8633160c00f430f8b02007a181c57f003d0b7e2ac801e85af424c2028f0085a317bc2b242c18b72007a15dc0a31509095e1288257226a1b1a15bc78103350ad68bf9298854f007c2ba9223248a24e2151c3f720790a360399054850b16c426f4261860623da0a8c1510599086e212816c842b1c5c70e42138b8218b20f9c73f239906be134903c82ff172c167417981860f7a0b4c1ef03d21dc44984165821e13844084163a3663a34127415d87e60f720adc4af0425054615a816e829f0f0c3918ca0825b0a8c4bf40f38096086c31640a18f8e0f3c30284d48097170489d4035a2a2183427584a6805f00d43ce816f00060b34025879b003e000c017404b8502007c01185730f362c2c2eb89a71a3e2d4457b8803101206bc3fb88e900161d3c3f48e21051a093433d86db0dba194c2c640358f3a05bc0fb803506fe1e6c00f802305020ee400182cd0aa62bdc764944f0fea002c40081af16a2123c30483710c7a012c319403580061332017c169155d000e00192d7005e05bc1668553003e00d4050837f0f3a03ac57c80ed2846513c3fa800b10020d8a075c31306ba1c5c14481650771028600f92d702d200c201ac00325ae00d2001c02f02de000c00f82cd0aa602840758b0315ca0d4c0798169029e21f454f87f5161a20041b082390016446c00f81c308fe056a075c313014200bc0b7801f059a12440b4812d25b603aa096c0a109220c4c00f802f02de1d5c166855302d203ac3c380a50de204b40058151076e26ac5774151954e0b7c54e412d803e0b34017816f01420c4c248816901d6156c9fe863d04ba154c3a281c3025a1df423f81030c02054454e94230ff622f4360867d154905460508491059a154c0a88aef074639ca0a8c601003e070c23f855b27fa18f4050802f02de007c7398803100e1fdc45e84ab1d821b0416a867f00262b32075c01f0eae154c018812901d6002c3ce85750e8a2be43bd877d2846170c39487f502c60cfa094c79d16a503ae3ce83b6814300bc0b7801f0eae05a41eb80a101ce002c018879d076e2d4a073c35d181e0e042fe81c9061d02861eb8035805e05bc001879d161900be001801f059a0a0401780350632054407283b90166050ca008b0302763dc201ac02f00b6000c1668491006a02845818ae5161a04ec37d84cf110e1ffc76440a1803e0a0416081690142189c36f86d90046018401d40a1805e0b0402d899d0f7100d6017828100b6000c00f86250cae18f401a8313058226743bf403596062b943048b0c805f007c140805b00060b342a9855702d2039c01780210186189432b852d0aea263c00593a705822b944d58a9e805f007c073816900b6000c16687b90e261c0c017803515622a9454f842b08a20b042238a98806b0a040118627046900be378805b06262b945808a9f161a03b42288023091a07cc0bf8ab68007)) (q (ReplayFast.packedGroup 6 0xe4c1cb83e085771e8415d41a59f1a06947bb450b8c4a030c4b285a689c73dc47c28f571e863e342df801489ab1e9c224448595f61e845864457808e4f3a224c2cd05770aec55c436b86d6168a223c3570ae110f626f849f25c2086a217cb1f0c8e2ae2208c13b080f2c543d08b5287fb189c3be83f1043646240f581ef04ee481a1fdd44d09a90dd63d08a968177114405d837507cf2a941e5c1f7162502ee05d8032878b1474255437580660dd41daca8b073e0a442f28361112e1fd44008e7307524ce21cfc02f16910dd607b803382de0e7c1e28aa5076a0dd423f837f1516154c0e1800b0066513c59f885715d90f161ba847f07890ed61cf837508fe0ed45ef83c586a210d21dac39f06ea11fc5ce815505221e1c2908ccb0f460edc66789a902d50e7e27182cc86eb0b34271816f16922a2c3db848500061a021b5c4b70dc6121a00ac5db0c0e475400a428b86a2059a12ac1e1039e1d6c12a4261821a0982107c00923d60d7414541fd8302083c32181fc859705bc00182cd0c822a5a107c20f052e03c42b342bd9e2e1dac78140ff86ae1df43bf87410e8a3eb42e78783026648ac07f42af8506098c16b428f885a10bc01483e700490996001836a849f049c4d7820d12a2413211dc8b7202500c6018816e82cb04340b24213850210f2103c3c50a9107964d88127051e4fe20ecca95005e2d9a097c72f1529035e15087a8805b1c6c0c0826503f9007600e802d01ae0ff4876401d803a00b432690dc81eb1e6c5a440d7803a00b43268f14805b007431c801d005a187205ecab1005e29ea016c02d130a440405e834d00961e5c88240bd803a00b49af9189076a3f648d680850daa012c0ef83df06ea1f340fb83aa810b063c110824c805b3c6401685c50bda1e0c3b98eb90606014485a8135201d00b678c8085201e4d7c7c3802d220a02f48c491ad20ea130c06b87570eea440c370839e817b0d34042900f017a035e09a90b4817b1dd402c8087863a1f5a042cebb1d720c0c028c0510769014e09d8b3e803b014c1d8863722e6014c1d8808505be0c3c16688a500390216043808522e600349228053017a1b2436a82cd0abe04ec06b80f512da45441b8805b114a466c0c7824c81af17bc15e8fc5288e491425a80d681eb014c2f782bd1f8a45cc006944706ae4d4c922850f059a04ec1d880d701ea0f744a782b1055e079206bd07915b102f62909446810f02141049446810b45cc0068017288e0d5c2f782bd26a6491402983b104260c647e284a7010e11ac042816f0fae07dc056824f0f3a0dba042c00d002e0c14056405d82de000c3ce8a9680a7021487c90cd00ba02140298eb9288e45cc00693f70926112c282408786ae0cfc2168623005101760428053010e3ae4922809f21aa41f48b9805d0c36431a02ec05d094e1a6c36a85bb212a20b42f18201071e39f48538f7303b2081c835409f90b60d5c16580d7001e00348be869d0b1e0f2c269844680a73b2c73b85c500a5021e0428f0b1e4217142f78087013e0f3a043c2df0b8a345c75c944722e60d5c00683d10926112c18c40859e320fec0428087080e43b405e83571d763ae4922908904760b2c06b900f001e0034097869d061e463c82142cb8cbe1f1a11dc35709da101c8768ebb1d720b7c225834d0a7e140c0b784ff220a112482182cb025e1b848078fad220502f635690890bbe3bd442d88bb25f6410c22b8fc522023e1c11d809101790fee300862e878b0f141fd84011fe90f1680083f51ff50f061e083c519550eb60e6822d8a16439a0e6c57721fe011c873808f25be0fec03780711f9243cc2889049211a20bc88281cd03ba075c85190770d6608b41d68f8d08ae24ca0e6d0bb026240547d6877922121d94882800b00b21e241348cea834f0c743be406b9f5a1dda034cf1f002201a487984030a4a434a034c2cd00224cfca238357094e2dac24c924506ce1b548698faf04aa04ec56c4011a1ce004478f81e10d7e073c0ed90a321a6423483b806b0bd201a44068695102a069c7e48229125901a69d280ab1f1a08049544011a1ce0fe420883fd21a642ec8798fd9235a4d7c1da801107be2dac7c69015220e04bc82481cd104642340348fc888230fe409a90d3076a40520d5c70100b101fe7c784111f1e01fc177412b896a036a083cb8b179e31340958ca8820b3eec7de83f51f7d02f605e8105020e27aa05ec1770e4e1c7c40f87eb0356042c05e460b9ff23c24097903a8c133a04491460582663a048be46038b124d4c9b145fd8b2e4d4c3558f1b208a176609790108baf264c3559368899b133435b86ab2201170e2c78623042516f6187853e8b7307a40f78315273508c677482311e3516de35b86ab0c3a45c42b245978d5615968718565219d161614891508b071e6c5e545818e760f3a2a4c549200915fe84e8f0107fe425a2bbcf1f21fe0ffc873457584c60a0c2bc429d853a42aa16bc2d7213915ce81e903b07ee41022a4cffd07ee3fda172c7b5065215220cbc4510ab60b941e1800b032e0a6e047806f0939065e06a855b096600d40f184c908be0b042b9804306ae076c83881e306320a440b5891b0242065c14d8c4305fa312a2b9c2c108be156c02184b306ae00d40ed907103c613242328319052205ac48d8121032e0a6c62282fd189d14961e6850510b5) (q (ReplayFast.packedGroup 6 0x24cc02d877d0efe4eac22b8099869a030c15e403b801e0a041a6803b009a09f4007403b801e0d3416c8ee4801f008c1a680c3017a089401d8f0f001e2dac3678f1b003a02641b880d7013a3b940e2804903ae11e4774815f1b6a10e409941d78c4e0f020e2c8a523863c6c7878f0123fa1d8c4908ee9046211e45b78c28813b0274220822123123c2206bc627029d026601d834d017a02cc772804d88921e9c3d080990df1003e01d82251e1e3c0405e802306a205141a680c30d36086c78b91890bba3bec2da800f01663b94224937b230622a43d38606801f086c8c48efb1e1e3c5c2ee869b06e210a400791c3114a013422e94350ec6443c2e781c50a023c74a2d8eeb01ae002a007c4291e2e462477d85b51e02343c772822126f64b548c1800f1152503430384d30eca3c720c1c12124d900ee11280bd0076030c1a68933061e008c1a881d70482070402292df2392060c0b38ad111021b147d7424181860d3449981d708360dc401182210d8a1b3c329824100e2023c007940d0336072c1a881450efa16741e4424185ca24b47d78ad083af0dc4061834d03ae088436286cf105e15e41c7829d03960b944968faf1395075e8c481d703b615e41c7829c8077030c1a68933044a02f401d81db2312075c29a8579053a0e3c224403b844a02f41a68241067a0a8c01d433d817a089412080c3069a24cc19e86cf0c4e021219ec0c3069a24cc36c882f057b14d4151c4fb08910906061834d12660c3c15182412392011c19885350d9e0af2198c34d06790af602d893301090a8e02d86c501090906061834d12660af400582410d9e20bc151424180b61b648a88059095609040f187d520b20a1215ec02300b6030c1a884b30a1a12ec15e86d90b820a6215ec0c3069a0bf449986cf05470cf429a4225861e02f40118351028a0d340619245054624cc95192eb1f520bf49d5846d0826166400780450db210c415e853f09fe0cfc1948335044a0cc219fc0c31f52008c1a8834d08da003c97585990862051449980452546104c36c82bd0a7e13fc9d582fd248a059c49682e506630cc45fa433d89aa0262198c05b069a1a6c19384d51f0a1d7c7c64327941a138c7a742bd869a1e041988343044a2fd2151c0c3248a0d341519189093207a2151c30f00460d440a2834d01860a8c5b586cf22fe4d4c99f94470bde005c0b38bef066a0ce415e850308621684313874c857b4314287863b09761632151c0c305ae491405e802302aa0d3434d8eff1e2e3c242ef85b305460af40af88631dee3c7c3af8014857b3c5c77f85df00461a6c7748bef25921a5445386070eae0af43b2831f055a3c72151d2451dfe22ec1f58ee9114a477477240bd83ee008e0b58023069a0c9c05e40e98e9e08b41a2840901d20a8a0d7c05700de40ec0d7903d10c2410219dd14d04990c9e1a682cd14f6154c552842b08fe0dc41bd80610f8a4f2a17fd16b088d0bf6259863e85770b3c2928188852b236410d4273a48a3bd478d8efb1dfe3c5c77b8f1f0b6a1a8c00a423f8b36204c19f417ba6a60cfc1f4415b82f6056c4e4417997ea4f8c3a5415388e63eca0a6c46f08f23ed205acbad195a33b460b8cd5016a30ea09ec5b10905047e4f088c311fd02be7398bc0805700ac0578281062605e46e185c9091502be05780c301cb120411740dd86fe260411c40af8056189406183151b861df48bc874302d60d441d080dc8057016c061802b015e082429085050a82039409e863d02f2047c02d848504ba141402d814d163e2d4c1b68610829b097410482cd06b60cf432387f710a6053413e8ab8829b0db46ea413d815e082406185050a421504072805b023e121409e80ef080d04f606180af0a421504015805b04120b3428280e5023e05343fc87f30c4a054c58f8b4905fa10ac14a83b1027a020c1674153818602bc29085410056016c10482cd0a0a039408f814d0fea05046b087a1162a2c4c2b7842b1122131414a411f86ea2a12072c05b05020394001817909222a0454b8a83151a18f41aa88ca815f00ac312805b0186002c11f811f074208bc18c8541015e2bec58f8a85162a0d6c0a940af83ee06dc001867b015d047e08f89e9072508fe1c6805b0016047c31280c302d60d441d0822f047e0bd48e385f91289047e312805b01861df417a811f06a207dc117800b047e2bec5428b1f162a0d6c379423f8f422a5c5868b53069e1bca08fc8b10de200ac005816b0c4a016c0618281036e05e433d863d015e35845868831156102be53d8831150500ae06180d500b60aec11f835103ee08bc1398a97163e2c345a9834f06e60bf408f88c9001609740bc832705fe0b04057850b102e058401591d284e70aec11f87a106a20e8416680c3045e07dc0aa8afb150a2c541ad8d910fea1ffc46f887511ba0f9c19d867b0d0e169c1398ad0867715bc215837901860c642a080d50f3211ec396843f232222c211fc62500b6030c0b58281047e06dc00180e5017a05e433d8a9715062a0468f88310c7a200c00588d50a0a19a454642bb80b60e5c1f082bb00b6030c00582cd0df205ac28281430aa20d64140800301ca05e45408a8d0922191215dc33b03ee0aec37c43e1872e189402d80c3059a1be41f081f705750f860b582cd00c206dc4f38142872f08241d0843707270d440b582810916) (ReplayFast.packedGroup 6 0x6e63cf827d037107c67ba8f7908023db20f7cf7f07ee3dba0f6c00b03af09a402041cd8cc215720e2cd0f1e1e09a4673906919d20c0c269945a833f0d042684129825205ba0cbd36b1f5a083a0c2c00f036d060e29088d882ab172c26e40af815e1e9c62a40af98d604340aa87570306126c05780dd100a19ec44581b70c5216b402041838eae31bc3d18af482e310842ad416985020c5c21d828106ba0e74199868b1be6076c90881b682cf065c02040f98c4e059c1a980f901ad059e31f803505e221fc49788930eed05163ce86f8821f172423a410781ee14e477440f789120dba07ac6490e4a1bd45be407f86ae07bc0f5827512b1014e3c58be48083003c0878053038601043cd8ba88083043c007805303861d5c1e0800f0082014c0e1839e80a7003c029843506a2010407a40538082014c087807f00420d4407a407f801603dc0fb814480830104029800f021e0b7c1d083bd0a420d4403f9449001603de07b879b19c503de3cd88a117d101fe1d08351001e0b7c290810f0eae0f046888c3306921e9c0838ca4808301fc029816b01ee003c16f83a100821484297836328725044314841f051a06da07bc07f01eb05ac1da8aa480ff003c087875706a207dc21a83c080a7043c03f83570742003c28283cd03861d5c07a80f7057645cc9a98e810c16014c16640f78eae01cc9d5824681eb141406a849d058200d42ad92e11236078c0ed82b9116e118a03fc00f00fe511c07a82270ab6078c0f081cf099203dc3ad81670bce24cc2ac82670555059e0878309162503de087800f00fe511c07a855b03c6132418483ca81eb03d407b41458eae0f0207ac07f288e003c0fb80f5289202947ec80bb20b20eac09ec561001503d607a810e80ff003c0878757027a0d440a28281036e263c97d80350312011c3ad91c90016059c3a7831100fd059e0078035021e1d5c16481cc828b120409ec00f06320e841a982bb079a3ea401a410f801e2d1c01580c301ae043ca2392fb0a4a06dc24083a0821f2d1c06180d70c4e003c0c4810f06a608bc07c8351078e05ac140831d0469030e015800f06ae141410483cd0176030c11f813d05764bac9d5858f125e067a09ec00f22e64a8c9a98608818700ac00780c2826b511c7d488d925f63bd4491867104e503e600780d5005611a434986bf02e203e42c0410f801e00ac0c48047030a215407cc1dd0efd035e015800f077e030e3138034817b3a0417f40a187ae002204fc6bd02d50276023808f00e2079c9b584b30015026e0fb8126813307dc91593f726a647240938357074202164a8856481030e048888c0e80b70cd4162403b860607dc007904f1e36002c77b820b04960592011c4a7001f016c040800f00460d34061803b16d607dc15b8099010a140204cc00b288e0dac00882c904d21e5c871408586a205141b3837d0bda060a040c34d0076016c36a86cf01020dc402c80b3289a0212040c05b004607dc0cd405b8c4e00ea007c023069a030c01d86cf03ee0c3c8d6800f00b6013c313819a801f030c1a6800f007646b4367802303ee0b3409a849109561044852831b0335016e061800f010600ec367801d069a0b347fc83f908823ffc79e88a522fd00ee01180c3069a003c04181450076016c04c8081063624bca0082948133020c040831b0efa50043a0821b25761812040c009092240341ff84051b463ffc04f8ff880b700ec011830f01860d34007808306a2051404084b512e6026418d805b222e23b41d9844680b7008c01d808112e607dc061834d028a0d440078083061e026402d831b096a1c0c389877108464bd4160919902be058428a917d03e2226c04d81690db208445fa409b804607dc1a680c3001e0b34041825d0da609f400e842f0f422be437c8203152d026625a92f90efa1dfc3a0897b0f061184a1283fd0af6117c1fd837c810300ec061834d001e020c040877d11b225ec10d89b507fa04ca040c03b062a00ec02d802303ee003c1a88145069a030c005831b0102043c24240818102216c04c896b12c621c41e7860f09a627c204cd03d07fe4102040c08304363bd481d8405208100ee01181f70186003c04183510102086c01d809911763bd40cd816710ae0e2418f82d2813300ec061800f0106020410d9245004607dc1ee84df033603e41b887c124d500ee061800f0106020410d9245004607dc1a682b7061e0d440a2809b03360dc404c807d024245f42cd858f00760a641b286d3063e273204cc02303ee030c1a6800f056e020c040821b061e0d440a2809b03360264922850f097600ec1b282f300120c7c099403b81860d34007802303ee020c040830f0436066c92291510f2212c43699413055a00ea04cc30f00460d440a280c30a064aec43185f904560ca40b340818186003c01181f7069a0adc0a2809f23120b3434d819b06e202cc12689d701463d3c7c293751eed00ee0f784cb03d9003e011834d0186003c36a86d3050200ec49981dd038e09dc13e892d013a020404c805909560284198853481434bac7d484b32825026604e80c3069a24cc011809925d63ea49d5846d00e6166c2c784b317de091c3908a0d0a8604f44788f628133030c1a68933013102061a88145081e0bf4023800b2392023c1e78167002e173c2ca833306520ce41c480a101020a1204ec0c3069a)))) (q (q (ReplayFast.packedGroup 6 0x34c9a44051801e3b7c1818051094e115400e800f0d1a4da2012c08d01160092066c42b101502be2b6810d01de153c4db8321015e51b43ae81a0818b04ac22f40ad8bd607e2032c04100ca42a40a690b080cb128c0a990ac80bf019402f40498092510c056405f88e20572008c0110caa1d843cd805f018a0c0418380cd092e2b941bd865b0c9e02941e287090b1a003c0db85f309ba0eb2066c79b1619031617a828107020ee41ce8361060e2be202fc05f0023004432a40af8fbe192a008c76b0ece004406680c500221d5c3a7876b0ece0334007828103ee0c1c1dc879b015e2f02066c757019a03a4314800f21d643f402086e3255a4ef42fc90fb08de437a074c291001e07b40c180bb21b10336330813700d31b8c00793bd20b21b5a008c76b0ec2033407487670eae00442d88069078903a61b882f503ee0a04a24836106020e7405983810136002c57f8143135e3d12066c0c50ec21dac17a8281019a0e041ce832b13be03cc0f693f921cd0336180800b03ee1d8404d8583021a4122062c3090f362c7a034c61521fd0046183830905ea00446888137186631445ba832b0652277c2b582eb020606d40628c4f0e3203ec21681cd03ae3bd48734011a1fe18a40348fa50c52004202fc7570a321e8c18383090ec21dac02f8af50b161e0414884ab06ca03343a480670c6a22cc0b540cd854a30ac25590ff254a2464883405f8f360c1c184800f00be070c62a405f801e14141ab87670ed61d5c0748749078a033402f82c702d643f40a78bef09c21e5408d40f38c5243fa074c79b06121d843b590ff0c2a0f1458f405f801e0d5c02f40cd801e0d5c314805f80be0c62062c2050c9502ae7db92a11f3204c47cf409180de02267cf8fb702623e62038c4b3053a261c25291c91d0213dc101404b839e07042ce81a70e8a379201fc017007e471403882550016005c8e2804b049d00fe01f8017039e078c0f0868f0c320224048800700161d6c27785e701ed0246044868f02a2129c09e4089802e078401f81e30ede02243cf80a500e2073c0ed875b0bce06ec928818f099a2b1a044c03f002e078c0ed81e1014a016c6bf835f12be08746ac893308b203dc0824071802e073c0f181e10d1e1f5485c803f8d1e005c2e081cf03b6078c005807101e60bbc3ea803f0ede11f4130403f857e03cc177903d207640c480f90230ede00fc933826b208d01c60058017039e076c0f0812700e240f481d9029203e408c1fa83d9007e16fc81f80891036460c06693330156410c7a1820108b24aa2044c7e3102a08a44694071935e002a036d03d1dee0fe481d40578b3e114a021c3df00720d4c0c4800f006e086c18180570086112c253405783120c0c01b821b0eee06cc01c806d0b3e062410d83df0eee06cc00785f103ee01b422a801d0016015c2aa83450622049a036c189001e07642f8405787be062400787b1090e12e402b8189001e17c40fb8133024e04941c0807b05d60cac1ce800f09c9015e2f881f70266264c093812510460e0403d82eb0b4a04b2027c7810b52214402c844b008500160c4830f04360f7c16085a90976013c3be800500b2173c14c4005809e1df410d818907be16a400e82c1097a12ec01b8303000a4e2c02b87b10efa003c8cf806c80af47ac15c404f843606241608537253200dc181830f001e013c038808900ae1dda044c3170be101c602782c1097a14dc94c803703120c0c10d800507be0c3c45a919f0eee06cc10d81890b520074007806d80da403483990fd05422bda036c6af01120604809404f843606241ef85a9003a0c3c007804f09561554248900c80af0c6c45a40438dca173c29f84d3074d00e675b8d0f07fe3a2a01bceb51d120ffc68640178016086c00b868f006e151c2b9803902620a74188831d01d100e60b58017806e151c01a8017043600dc01c890d0086086c2b98131053a072c12e87570636015c3b884e70921015e2b9822d068a10241c881a90b660052021c03503ee003c3e6403983ee097400787cd04361d5c18a829d0efa04c42b981af05ce129201bc21b006a4a8474083b3001e215c01b82f70be100de00b821b254201c400592e104ba07dc28d831703ce0644a26877f01d1005e01a8579043607c4005806303a6086c950807125c2077414e813f006e005c82989fb07ee41fa01bd03d07ee40ea00bc695114e086c0ee829d25c204fc95080170086003c01b85310816187c2d780390bba1dac92d403984364a8403890bf047a41fa01bc81f04364a84036853d00e2015c0488037217e41fc01c817702121c9a01bc091103a1fb440d918307ee09a483d906702ee16d401b871f2396044c10080c5045215d209fc21b254201b429e807100ae41cc86f90cb2082421c0ba85bf007e226440d881f229e460c055818d04020a5c42584c3077610cc95481090a6a024439340638016086c2bc81dd03a6071c14e820f04121a3c8e4815f12d614f415f80631ff20fdc7ff4063832642fc836907f027e177c03188cc83270fdc2ee83db20ce41ec0c992cc841f086c86f907321964034843813f0262203482086952392499c15f896a83e3086c2bc81dd053a07c40fb868f09ea082610183f709f1080e81d81311ff107c610d857925c207dc95081dd053a071c1ca83b313b6002c4d790410ed606ba0f7c1ef03e1) (ReplayFast.packedGroup 6 0x1e8c5a38a95155e015c1bf80dd16a21cb4013872b15ee513c2a982cd1c8a116c77a83c280bf12041ab835101820c0c0b7852d00be2a9453d867d007a000c0c38e45154e03bc8018f99202211c43f08ffe80bf05bc02f879d00b1017e1ab84810472201444587f31006220c1bf8351024e0c4c06083ab02060c0c2b180a525ae0f5c3789213092201dc257844f0432133c80181391f3213cc39b854b00be100a03bc48125ae0d84181816f097e2cfc54680dd007a000c3968617014d01663ab8481060605bc54b8b490006015c01e8059025101ae0b787a30a25016624083510a5e14b41f98e4508ee085470e83b305ba46fc38191f7042e1964310831d02c645148a68d3680af174c1db405586ae21ca01ec45b007a0f0a027d03f0d521ae435a904520821d4c821402789020e041ab835104660d741858027264606f41ce4043835a09dc1c3835706a2500c17580c105c100f61ab8039800a1f7201bc00f086900d600589af024e1d3c824402d9616042c55740298056030c00a80d680470e8415d401d801e1b5a00ac005235a062c3bf400d801e483c361817e800b02740068005031200d418e8015062a039402383d110aa27c200ac09d001a00140c48035008e0a6a002c02d002a003404e801d005200e401b821b061e0c0c0b5838b0516008c22a844b0a7e00f4834804f07da001201ec00f0fad00a6006809d005a0e6c011821b001e115402a8638803b003404e802d0436145c01c8037002a0c7418d83150046115401e802900860cb4194845508960c5418d831d001e1dc402c8369065e007424981bf23e2094a021c21b0046115422585170eee173c02b830500860cba02bc68906d221b42dc807680530cb418d831d001a0274122826f04920da49a4910d035601642ff8028807b00dc01c80230436112c02b82430079015e07082e90dce4c6c3bb403d8436145c007803d113a16e402b84550b520c9433a40578d4205ba01ed1d722561a22016c0150396077404e800d063a0c6c18a816b001e0d441c5803d0516094425092e1239207d40238579005a151a01ec0c925be4a840238547002e10f42484015802a24b400a800d013a086c01b803901a20d4401181f7007a0c6c02b403d813a003400a800f004636d410d803d08aa215402c87d6807b005401180cf001a027410d844b08aa03441a88039006e38140058639001e208c0358639006e086c00787571e2e1abc0e24015801e003404e80150436008c22a8639007a48f402a403d813a0034007801503ee086c01184550c72015407d8282802b00540ee81cb007a3eba00ac31d00290156346857e807b003c069401d88aa173200ac00f010d003604e803d002a003c18e801d001a0154253408782de1eac5684055801e3ea407d82ae801b00f418e8015001e015422a83e907d6163c00683d120d21f5a035c555064501560118014803b00f418e80151dea0fac00c800d0606027a00ac0fd007a027402a82cf002a0fac00693d9003a23643bb870f010d007601e83e90b36236497d809d00aa0b3c3ab89e30eee07447d68134802b00f402a801d013a0b3c3568ef511b201ac3ab892301fe19c435885af1e3e3bfc00a8ef681fb027415d80559f5200f61ab831d0636015407e8101081e12cc0399293091a4a8421a82cd092200f4203410180aa027415d805509a103fe1918f1681fb0d5c02a852681e74914194832d0a8a15a202ac357001e129c11f831b063a027402a81dd09664eac975807308264a843bb858f0e520c14079802d129903ce7f3871b0f56060202ac00f063a05ac18a809d00aa274c03e84ff102e05848cc917d0b1e03cc22287d681e70c741ab800f094e0b7c4a59245047e0c6c07f872904b61e0419681010a7d015604e800f094e0d5c18e816b063603cc3bb89130a1e141c8b780ff0d7a00348cc80fd0212015416b802d02de09fc35585d90ca1015604e81d100aa1164082410988aa041600e800f02de1a7c35790fa81ff4914007831d013a03f41578283074607a207ec00f094e0c7407dc3050fad03ce1ab800f094e0b7c18e816b129608fc04e87710e82218c8be80f31b8e0064006844b089a0a3c1c585d5032a0aba079c50302d60ce46e340e9894e0aea04ec627063a1dd40b780e906ae03ec25382df01e6027207dc4350fad03a618e816b0eea078c313831d288e05bc30c81df06a203a425380fb0b6e162207dc2df01e711543c687d681d308bc18c855b05be0f3204ec1df03c60c7434d8357013a03a495285970bde05ec168866b04c503a635b801c813b0d5c3b9858926a645cc287800d0c060c6c07e404986ae0b7c18c82c709da3b7c02880490036027407f404986ae0b1c34d80e904f200240248e8107721d4405e8383185e034407b85330a723b9c8be85b681d30b7c1ab8319058e03a43cf80f3124a39541c0874501561df2079c357058e03a43ad805b0d361adc35580fb226a450407940fba76a03dc7e340f385be11ac7e2842d01ee13c415385e681d31a6c9b485d70d6e44d48a0801c81570e741b0875100a2006c1878303001e170c0fb81cf0c3203a44ad92eb25621ca43bd87451caa0e741b081f7001e1d6c2f380f70123024405540e990fe00fa028c339053d006e18783031dbe016c00785c303ee129c22584550a7e01443ad81cf003618642f384b70052)) (q (ReplayFast.packedGroup 6 0x8bc00783530006026c25a8017096609d40188edf13ea26e200bc027000e000c04d84b512be08bc0c384df091e106420b868900fd001e00180070056005c97c801f006a0e0c13a89cf00b607fc29d88170b22095a01ac027002e1df400f8003000e0fc41f682c70056481c01a88f303ee357409381470e8203dc3c0829106c2110a01ac01f000e00ac00181f71b9e00ce0698056803f00cc0fb801f01a200d4044401f804e007c01e8007006604cc04680170efe0b1c015838304ea273c0ff851f007500d6013801f002e1df401a8741000e00cc099808b011a07dc3bf802b0006482407b878105220dec1b083d70456019c31a8f6501c63c941ca891c803f005c3be80350e8200cc0fb80070056257c21280d1003d00f601380170efa00d43a0803303ee001c163802b01661eec4af8425003d00d60138007058e005c3bf8033026624fc04692f90efa0e9401a80b3238647ec67d827b0982025402885bc806b009c003803303ee0b1c01a895f01a209940444035804e07dc00b8007058e00ac00191c7008606641bd4033804e005c3be877f000e0b1c00180091d0216ac0fb82b1139e482469b81eb04f6023470080db2662009c0c381f7009e0b1c0158033001600f401a82cc807b07dc13240358cea3cac4d786f90dd23e82019c027058e00ac0198e9901ee00f4794401f81ee022200bc62b000f001c00b8627003e09e40048e81032e0d740fb800322d6186473c803500160fbc2a6806d04d2014a01ac6190c4e45f4001916b018a032c083401f800e188c001801f03ee48ac1e88035000600fc9a9827501a6021201ac0070c46007c00181f70136005c0288035061e012c02e80492872257c06980988093000c00b801f000e00fc0fb809b0c4648ac1e8936900ba05bc02485fd06be257c056404b804e048c47a82b509e210b42534035804e00d201fc06f03ee396200fc027002e007c01ac31905be017200fc0070266078400b81f701560e0c6ac80f7012204ca00bc007014a1dbc4958027014a1c0421a83610522007a003c0270efa00fc01a837b086a16a400b8425000e012a00bc7410bf2005a025c02700061dfc01f803506c239e421a837b0b52013c38683d705221e043be81990ce6471c115863511ea4c6c0258395068e12446d0404b8efa1dfc76f8f650a06012c10d403f804e0e8401440358efa00d400a80e9007e0bc400b403f806a03a44998015007e14d401e895f04f6012c038403f8efa00d49d580e880774be43bf930b04be00f47c381fd1e7900d63be877f000607dc01a812711b2005c7d68111026500d600181f725f21df43bf80351caa1d6c9d5845f022214f401d80f712be1e7a01dc1f7185e14f498589cf01ed00d601a8133017a3eb427e821a806b48ac28488550435000e01380030e8a1df48a28367004e000c3a2877d228a039c311877b006a072496d8729047e4ac201ac02700061d143be914501ce188c495877b070207cc040872907320a4400f84348007009c0fb803500060b1c16f8319074200ec3ad8fa9095200fc069882f06f6015201dc02703ee00d400183a10266013c01d827501a6034402ac0f71f8e082c7cf403b804e07dc01a8133009e000c16382df06320e841dc8edf00a2136416183b30012167c06980d101ee14e401d4003804e07dc01a838100aa000c0078435050200ac117862701f24b3c33786ad02d901568a680b280074534001804f0cea00f41658f86809f4b5c0504003804e07dc01a813300860dec052843525ae0f5c96d870d24f207843be872d009e01841bf800b0006113c546404f9e7a06047c286a31f11010e0058675007a3e1c0a4810d1e8500f60a2816e806b00d4021862b007900d60138055008600ac060803513fa106420e9145009e30c40a380df251a02fc02c878105220d84115923080b3030406980f700af25447e34055804e010c163822f00aa01bc8a2862b186245944a04055804e10d41178043058e00ac1d5822300ae01f449d91628087009c1d5838103ca1a3c0218055045e0f440b840578d9a0eac02183d30aad015600781f7006a1a3c06080551326013c4a8405581a6013e13a81ad0bcd00f61d5803d009e1df417381ea80870e04311877f0efa173c1718042809f013c2e385d10efd013e8a6819c807b00d41d5802705120d746f9815907720e0401e82c707a618ac021c65d043500f612e80c705b60f440ea8062806b0eac1c280eb016d00c688d82751329009e1ab800b004e1204018803507520cac14083b906220e040078357007a010c26c82ed259e4b042fd89290c52073c0f6854c808712041b0835706a2148c29683ab262a23b4248823a807b12040078031006a0ea41b0828107720c441ab83510a5a00f402189df070a19e437680bf009e24a201ac35706a215f401a404f807a1204018828106ae18a4a2381ed1f5a439c7ff820d0e5e04bc07683b915ed00f601884810502003c1ab805520b201a408786dc80631204140800f06ae22b43dc80d70c4e069c6d584db04e1009e2408351009e009c01e8aa725ae00c201ec04f09020d440138a7b02de0c0c552803d0cfa223454f83131862453437888c71531009e0278027090205bc086879d00b24b5c1eb800909223f42027c027060605bc1a887a3155e04340274027860605bc1ab83510a5a0eac093805f00d6) (q (ReplayFast.packedGroup 6 0xf543e4842506ee024c58a86f12512002a001c00102de000c0fb8011002a1e8c0038aaf001a003c005400d86fe001416685530006513c01a800c801f000c5578005059a070c23f8b4702ae004c0074015800205bc00187a3152900460008488801f000400282cd02de2a542f0824c800b0014004c00101710016000800f00121f34000802700220b1c01c800b001e0024589826902de19f400282df12961f5c88690e301a644dc0d680150e8600a40be84eb0faa509483483ec802b000406981ad070e1df490c875306561612008c19f0002003c004801102420ebc3e64011801e05ac004c00300122d1c000800303ee2abc0b78fab15c2259c19d400f800200440b7800f15f60054002801700320f5c3334019962a2b9c17c80f104b1005e0008027001e004457d8b1302de19f43eb83d706962b9c005828711c9005601382c6802300043e6800f800607dc0048aaf161600b473988030fee20dc0038305014a093454a86f1122e0aa4006caf710ae2d42004c0010ca9001e000816f0f3a1a9a000c011000209dc0188007078a273c0114007804e004413b8001082a00640108629000e003c006800902d6049c0cf84970a4219e400d850903660762004c027000200340048021000e07dc2d8831f002e00540138007001a07dc18f85b10022000413b8415004219842c3401581660b3424882fb002a3cd200bc00706e2066a006c011000209dc314801f0032003c006816b02be048408b840d02e607ec0128426801b00440d6800104ee10543148311229a2732004c02700020084004802700320364000802124ba004413b80310c52007c20a811d078a005c1868663033e38040064017804e006406c801104ee00040108629016e38044e84011800e004400b819a80230004314800f05021054008852100360f8c01b4011804e000414084150c5206140fb801700320084003809b07560c441dc914d21724c5433c89cd092a0cac173807b0bee0a4c0a5801d005638340088f688057009c00c809b229a0c440008629050210541dc89cd05ce42e40fb8021000e005c33c81850bee01ec19582930296076200ec027000200843148007141a12440d14019804e00ac0008629000e003c34d82c7001600bc00e874f006609f41408277003202cc0d2915f00760b3c42381d309d20c9a01dc027001e000416380b3086a0084314800707624e2c0d980b502b63e32019c027000200ac017800f063218a4019401d804e00bc007831900560004314801d0067105400f801b02aa17d447f401b800218a4007841f1212006a00ec027005e003c015843500020b1c314800704fa0a0400c80b302d60e241458033003a05e408c40338016001c9de8079034900be013800f086a000416386290b26166c2d0802f04fa09dc33b8699003900be013859b001e0c64000802b0c5200ec20a402b804e00043148007001e067c24b80d50a1e00ac01785930e8e00cc13e82770cee258400e4033804e003c00080d50a1e00bc37587470a4214ac294849d07c6125c0cf8629000e105400f803727c60cdc0b5838b051625a4108939b022900be0138001001e12741f180d50a1e125c31480070e9a00bc01b86f7033500be0038001092e00ba015c001092e18a4003802b005f0a040cd4001804e0e84013800f045e005c019800116a600bc5464033804e003c21a8023800e066a00cc28104fa0132000c02300320004007822702cd008e011801900021854261800f008245cc975935308a23a04166813b0d09008e01383a08033009c00084c3074246b2000c0270986001c011827900024dac31f8111081e011c8e483d127b2023c96f858f0b22084c00c816b0d7a0a2c34c8389271a0c7c2d8803280030104261802304f2003c00084512006009c0078435000203bc01f8a7d007a008c499804108a2130c003800f26ee491c97586bb03de0b3432386f8807f00f401180011266130c13c800706e2106c33c923503220acc021403d800203bc07880231266010422884c304f2001c007803d04fa0dc411b80b101ea04ec864403d8986003c020800108a2008c4998279098e0b541f28169007d00062618023000e003c0dc84670cc2199402492eb00e64eac9228fa90bea4ddc0478185008a13b4261802304f2020c003800f13aa00f40218c0520e240247f0900b00021f92024c00f004606e42338661098609e41038043030a02a41408007062e273c1ae839d24de09b2021c00701de275201fc0070df228343d98448807b001c05d86610335008e013800f004500ee1a9811e806f003c4944035815e0eda019c00f00c900c600786128057003c4c740298522135a00fc00f0db9004e182801280370d4c4614007804e0e840034017804e00da00ac027001e005c051824d005608bc05d80151581005e013800f002e00ac11780bb151a005600a8464802f1e9c5064007804e003c117802880070c7400392d703ee000c01380d1045e003c07b800f0065000e0fb8003002e469440b933500361d6c4e7821e8037009c03a895f000e000c8a2862b186209d44e786e300a23d9404b87c2802f009c00383530006005c8a28c3104ea00c4371897b1dbe11d465f8cf8802f009c00b8383000e08bc00781f725ae000c13a911b006201442f380f3226e44d40d8849f0016471c0b28901003601b200bc027000e) (ReplayFast.packedGroup 1 0x1800916260004013800900061f343eb83d715ce2a1400282cd0aa603b4a1187f9110a1fd443a814102de10ac33e856f0bc222440668ab9095a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34169 : (runProg 6 (evenMask 217) (s34169,get4 s34169 0) p34169).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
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
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3966 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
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
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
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
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6081 := (m.poolC false [5, 53] [12] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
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
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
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
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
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
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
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
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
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
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  intro h8 h12 h44 h63 h64 h72 h76 h78 h80 h84 h103 h108 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s34169 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3460,Z7259,(R u1 Z3 1)⟩,⟨Z1095,Z4500,Z1095,Z1095⟩,⟨Z1830,Z5460,Z1830,Z1830⟩,⟨Z2628,Z6406,Z2628,Z2628⟩⟩,⟨⟨Z139,Z3707,Z7599,Z139⟩,⟨(R u84 Z1245 84),(R (R (R Z4755 u8 8) u72 72) u78 78),(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨Z2031,(R Z5681 u103 103),Z2031,Z2031⟩,⟨Z2797,Z6562,Z2797,Z2797⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),(R (R Z3998 u8 8) u72 72),(R (R Z7823 u44 44) u108 108),(R (R Z511 u76 76) u78 78)⟩,⟨(R u12 Z1423 12),(R (R (R Z4841 u8 8) u72 72) u103 103),(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨Z2231,Z5986,Z2231,Z2231⟩,⟨Z2973,(R (R Z6822 u44 44) u108 108),Z2973,Z2973⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4230,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1580 93),(R Z5128 u78 78),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u80 Z2476 80),Z6162,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7011,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3506,Z7323,(R u65 Z29 65)⟩,⟨Z1144,Z4546,Z1144,Z1144⟩,⟨(R Z1866 u108 108),Z5528,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2668,Z6438,Z2668,Z2668⟩⟩,⟨⟨Z256,Z3759,(R (R Z7669 u44 44) u108 108),Z256⟩,⟨Z1327,(R (R Z4774 u8 8) u72 72),Z1327,Z1327⟩,⟨Z2070,Z5722,Z2070,Z2070⟩,⟨Z2844,(R (R Z6602 u44 44) u108 108),Z2844,Z2844⟩⟩,⟨⟨Z557,(R (R (R Z4020 u8 8) u72 72) u103 103),Z557,Z557⟩,⟨(R u29 Z1468 29),(R (R Z4859 u8 8) u72 72),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6034,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z2993,Z6869,Z2993,Z2993⟩⟩,⟨⟨Z953,(R Z4338 u103 103),Z953,Z953⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5161 u78 78),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2515 113),(R (R Z6206 u44 44) u108 108),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R u64 (R u63 Z3268 63) 64),Z7063,(R u64 (R u63 Z3268 63) 64),(R u64 (R u63 Z3268 63) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3575,(R (R Z7377 u44 44) u108 108),(R u65 Z62 65)⟩,⟨Z1174,(R Z4627 u103 103),Z1174,Z1174⟩,⟨Z1943,Z5587,Z1943,Z1943⟩,⟨Z2748,Z6474,Z2748,Z2748⟩⟩,⟨⟨(R Z323 u8 8),Z3847,Z7736,(R Z323 u8 8)⟩,⟨Z1368,(R (R Z4806 u8 8) u72 72),Z1368,Z1368⟩,⟨Z2133,Z5777,Z2133,Z2133⟩,⟨Z2863,(R (R Z6642 u44 44) u108 108),Z2863,Z2863⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4044 u8 8) u72 72),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1496 93),(R (R (R Z4877 u8 8) u72 72) u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2329,(R (R Z6076 u44 44) u108 108),Z2329,Z2329⟩,⟨Z3033,Z6913,Z3033,Z3033⟩⟩,⟨⟨(R u84 Z1018 84),Z4382,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1751,Z5245,Z1751,Z1751⟩,⟨(R u113 Z2549 113),Z6256,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3317,Z7147,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3641,Z7513,(R u1 Z99 1)⟩,⟨Z1205,Z4694,Z1205,Z1205⟩,⟨Z1970,Z5618,Z1970,Z1970⟩,⟨Z2774,Z6518,Z2774,Z2774⟩⟩,⟨⟨(R u65 Z452 65),Z3881,(R (R Z7777 u44 44) u108 108),(R u65 Z452 65)⟩,⟨Z1400,(R (R Z4823 u8 8) u72 72),Z1400,Z1400⟩,⟨(R Z2183 u108 108),(R Z5820 u103 103),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u49 Z2895 49),Z6696,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u80 Z756 80),(R Z4175 u78 78),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1530 93),(R (R Z4896 u8 8) u72 72),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2363 109),Z6122,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u64 Z3059 64),Z6982,(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨(R u84 Z1034 84),Z4436,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1791,Z5281,Z1791,Z1791⟩,⟨(R u49 Z2587 49),Z6354,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3357,Z7219,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3465,Z7269,(R u1 Z12 1)⟩,⟨Z1108,Z4508,Z1108,Z1108⟩,⟨(R Z1844 u44 44),(R Z5465 u103 103),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R Z2651 u20 20),Z6414,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R (R Z164 u8 8) u20 20),Z3716,(R (R Z7613 u44 44) u108 108),(R (R Z164 u8 8) u20 20)⟩,⟨(R u93 Z1281 93),(R (R (R Z4759 u8 8) u72 72) u78 78),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2036,Z5694,Z2036,Z2036⟩,⟨Z2810,(R (R Z6574 u44 44) u108 108),Z2810,Z2810⟩⟩,⟨⟨(R u12 Z516 12),(R (R Z4006 u8 8) u72 72),(R (R Z7830 u44 44) u108 108),(R u12 Z516 12)⟩,⟨(R u12 Z1432 12),(R (R Z4845 u8 8) u72 72),(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨Z2235,Z5996,Z2235,Z2235⟩,⟨Z2979,(R (R Z6841 u44 44) u108 108),Z2979,Z2979⟩⟩,⟨⟨(R Z905 u20 20),Z4243,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u93 Z1591 93),(R Z5139 u78 78),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2493 49),Z6178,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R u64 Z3169 64),(R (R Z7018 u44 44) u108 108),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3540,(R (R Z7336 u44 44) u108 108),(R u65 Z34 65)⟩,⟨Z1148,Z4556,Z1148,Z1148⟩,⟨(R Z1870 u108 108),(R Z5534 u103 103),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u84 Z2673 84),Z6450,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R Z270 u8 8),Z3794,Z7697,(R Z270 u8 8)⟩,⟨Z1337,(R (R Z4778 u8 8) u72 72),Z1337,Z1337⟩,⟨(R (R Z2080 u72 72) u103 103),(R Z5729 u103 103),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R u64 Z2848 64),Z6614,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4027 u8 8) u72 72),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1484 93),(R (R Z4863 u8 8) u72 72),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2316 109),Z6050,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2997,Z6893,Z2997,Z2997⟩⟩,⟨⟨(R Z960 u20 20),Z4354,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5170 u78 78) u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2519 113),Z6220,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R u64 (R u63 Z3272 63) 64),Z7086,(R u64 (R u63 Z3272 63) 64),(R u64 (R u63 Z3272 63) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3594,(R (R Z7381 u44 44) u108 108),(R u65 Z66 65)⟩,⟨Z1184,Z4651,Z1184,Z1184⟩,⟨Z1949,Z5598,Z1949,Z1949⟩,⟨Z2755,Z6482,Z2755,Z2755⟩⟩,⟨⟨Z343,Z3854,Z7745,Z343⟩,⟨Z1375,(R (R Z4810 u8 8) u72 72),Z1375,Z1375⟩,⟨(R Z2157 u44 44),(R Z5789 u103 103),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2872,Z6654,Z2872,Z2872⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4134 u78 78),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1500,(R (R (R Z4881 u8 8) u72 72) u103 103),Z1500,Z1500⟩,⟨(R u45 Z2333 45),Z6084,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3045,Z6948,Z3045,Z3045⟩⟩,⟨⟨(R u84 Z1022 84),Z4388,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1756,Z5255,Z1756,Z1756⟩,⟨(R u113 Z2553 113),Z6264,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3325,(R (R Z7156 u44 44) u108 108),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3651,Z7525,(R u1 Z103 1)⟩,⟨(R (R Z1224 u8 8) u20 20),Z4710,(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨Z1974,Z5636,Z1974,Z1974⟩,⟨Z2778,Z6534,Z2778,Z2778⟩⟩,⟨⟨Z466,Z3885,Z7782,Z466⟩,⟨Z1407,(R (R Z4828 u8 8) u72 72),Z1407,Z1407⟩,⟨Z2187,(R Z5833 u103 103),Z2187,Z2187⟩,⟨(R u113 Z2933 113),(R (R Z6741 u44 44) u108 108),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u80 Z813 80),(R Z4182 u78 78),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R Z1552 u78 78),(R Z5063 u78 78),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u45 Z2393 45),Z6132,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3067,Z6989,Z3067,Z3067⟩⟩,⟨⟨(R u84 Z1038 84),Z4456,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R Z1812 u103 103),(R Z5290 u103 103),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2591 49),Z6362,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3382,Z7232,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3491,(R (R Z7274 u44 44) u108 108),(R u65 Z21 65)⟩,⟨Z1128,Z4526,Z1128,Z1128⟩,⟨Z1850,Z5477,Z1850,Z1850⟩,⟨Z2659,(R (R Z6422 u44 44) u108 108),Z2659,Z2659⟩⟩,⟨⟨(R u1 Z195 1),Z3733,Z7638,(R u1 Z195 1)⟩,⟨(R u93 Z1293 93),(R (R (R Z4763 u8 8) u72 72) u78 78),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2044,Z5710,Z2044,Z2044⟩,⟨(R Z2835 u127 127),Z6582,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z524,(R (R Z4010 u8 8) u72 72),Z524,Z524⟩,⟨(R u84 Z1444 84),(R (R Z4850 u8 8) u72 72),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R Z2239 u108 108),Z6006,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z2985,(R (R Z6856 u44 44) u108 108),Z2985,Z2985⟩⟩,⟨⟨(R u84 Z920 84),Z4314,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R Z1627 u16 16),(R Z5146 u78 78),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2507 113),Z6186,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3207 u128 128),Z7028,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3547,(R (R Z7346 u44 44) u108 108),(R u1 Z38 1)⟩,⟨Z1158,Z4584,Z1158,Z1158⟩,⟨(R Z1920 u103 103),Z5548,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2708 113),Z6458,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3810,Z7708,(R Z296 u72 72)⟩,⟨Z1353,(R (R Z4782 u8 8) u72 72),Z1353,Z1353⟩,⟨(R u45 Z2089 45),Z5740,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2852,Z6622,Z2852,Z2852⟩⟩,⟨⟨(R u12 Z568 12),(R (R Z4034 u8 8) u72 72),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u93 Z1488 93),(R (R (R Z4868 u8 8) u72 72) u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2320 109),Z6058,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u63 Z3006 63),Z6904,(R u63 Z3006 63),(R u63 Z3006 63)⟩⟩,⟨⟨(R u84 Z969 84),Z4360,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1712,(R Z5190 u78 78),Z1712,Z1712⟩,⟨(R u49 Z2524 49),Z6228,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u64 Z3276 64),(R (R Z7111 u44 44) u108 108),(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3614,Z7491,(R u65 Z70 65)⟩,⟨Z1195,Z4663,Z1195,Z1195⟩,⟨Z1957,Z5602,Z1957,Z1957⟩,⟨Z2763,Z6494,Z2763,Z2763⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3866,(R (R Z7751 u44 44) u108 108),(R (R Z350 u72 72) u103 103)⟩,⟨Z1383,(R (R Z4815 u8 8) u72 72),Z1383,Z1383⟩,⟨(R Z2162 u44 44),(R Z5794 u103 103),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z2879,Z6662,Z2879,Z2879⟩⟩,⟨⟨(R Z695 u16 16),(R Z4143 u78 78),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1505 29),(R (R Z4886 u8 8) u72 72),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2337 45),Z6092,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3049,Z6954,Z3049,Z3049⟩⟩,⟨⟨(R u84 Z1026 84),Z4408,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1762,Z5264,Z1762,Z1762⟩,⟨(R u113 Z2557 113),Z6272,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3333,(R (R Z7181 u44 44) u108 108),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3675,(R (R Z7539 u44 44) u108 108),(R u65 Z117 65)⟩,⟨Z1229,Z4715,Z1229,Z1229⟩,⟨Z1984,Z5654,Z1984,Z1984⟩,⟨Z2782,(R (R Z6544 u44 44) u108 108),Z2782,Z2782⟩⟩,⟨⟨(R u12 Z475 12),(R (R (R Z3979 u8 8) u72 72) u78 78),(R (R Z7800 u44 44) u108 108),(R u12 Z475 12)⟩,⟨Z1411,(R (R Z4832 u8 8) u72 72),Z1411,Z1411⟩,⟨(R Z2210 u44 44),Z5954,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z2946,Z6760,Z2946,Z2946⟩⟩,⟨⟨(R u80 (R (R Z827 u72 72) u78 78) 80),Z4198,(R u80 (R (R Z827 u72 72) u78 78) 80),(R u80 (R (R Z827 u72 72) u78 78) 80)⟩,⟨(R u29 Z1556 29),(R Z5100 u78 78),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2397 45),(R (R Z6142 u44 44) u108 108),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3082,(R (R Z6994 u44 44) u108 108),Z3082,Z3082⟩⟩,⟨⟨Z1042,Z4464,Z1042,Z1042⟩,⟨(R Z1817 u103 103),Z5427,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2605 113),Z6378,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3433,Z7243,Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3498,Z7281,(R u65 Z25 65)⟩,⟨Z1139,Z4539,Z1139,Z1139⟩,⟨Z1857,Z5504,Z1857,Z1857⟩,⟨(R u84 Z2663 84),Z6430,(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨(R u65 Z239 65),Z3739,(R (R Z7660 u44 44) u108 108),(R u65 Z239 65)⟩,⟨Z1316,(R (R Z4769 u8 8) u72 72),Z1316,Z1316⟩,⟨(R Z2055 u8 8),Z5714,(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨(R (R Z2839 u103 103) u127 127),Z6590,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z551,(R (R Z4015 u8 8) u72 72),Z551,Z551⟩,⟨Z1452,(R (R Z4854 u8 8) u72 72),Z1452,Z1452⟩,⟨(R u45 Z2298 45),Z6014,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2989,(R (R Z6864 u44 44) u108 108),Z2989,Z2989⟩⟩,⟨⟨(R u84 Z924 84),Z4328,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u80 Z1646 80),(R Z5153 u78 78),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u113 Z2511 113),Z6196,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u63 (R Z3237 u61 61) 63),(R (R Z7046 u44 44) u108 108),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3566,Z7354,(R u1 Z42 1)⟩,⟨Z1166,Z4611,Z1166,Z1166⟩,⟨Z1931,(R Z5564 u103 103),Z1931,Z1931⟩,⟨(R u113 Z2726 113),(R (R Z6466 u44 44) u108 108),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z300,Z3821,(R (R Z7715 u44 44) u108 108),Z300⟩,⟨Z1357,(R (R Z4802 u8 8) u72 72),Z1357,Z1357⟩,⟨(R u109 Z2116 109),Z5754,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u64 Z2857 64),(R (R Z6634 u44 44) u108 108),(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),(R (R Z4039 u8 8) u72 72),(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨(R u93 Z1492 93),(R (R Z4872 u8 8) u72 72),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2324 109),Z6068,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u63 Z3018 63),Z6908,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z980,Z4370,Z980,Z980⟩,⟨Z1736,Z5225,Z1736,Z1736⟩,⟨(R u49 Z2529 49),Z6246,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R u64 Z3281 64),Z7124,(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3632,Z7502,(R u1 Z89 1)⟩,⟨Z1199,Z4668,Z1199,Z1199⟩,⟨Z1966,Z5610,Z1966,Z1966⟩,⟨Z2770,Z6502,Z2770,Z2770⟩⟩,⟨⟨(R u65 Z434 65),Z3876,(R (R Z7769 u44 44) u108 108),(R u65 Z434 65)⟩,⟨Z1388,(R (R Z4819 u8 8) u72 72),Z1388,Z1388⟩,⟨Z2179,Z5805,Z2179,Z2179⟩,⟨(R Z2888 u128 128),Z6676,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4162 u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1509 29),(R (R Z4891 u8 8) u72 72),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2357 109),Z6106,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u64 Z3053 64),Z6966,(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩,⟨⟨(R u84 Z1030 84),Z4416,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1773,Z5272,Z1773,Z1773⟩,⟨(R u49 Z2576 49),Z6284,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3341,Z7206,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3684,(R (R Z7571 u44 44) u108 108),(R u65 Z127 65)⟩,⟨Z1236,Z4724,Z1236,Z1236⟩,⟨Z1996,Z5667,Z1996,Z1996⟩,⟨Z2786,Z6554,Z2786,Z2786⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R (R Z3991 u8 8) u72 72),(R (R Z7818 u44 44) u108 108),(R (R Z507 u76 76) u78 78)⟩,⟨(R u12 Z1416 12),(R (R Z4836 u8 8) u72 72),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R Z2214 u44 44),Z5974,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z2962,Z6774,Z2962,Z2962⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4213,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z5118 u78 78),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u109 Z2421 109),Z6150,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R Z3100 u128 128),Z7003,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u93 Z1077 93),Z4487,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1822,Z5440,Z1822,Z1822⟩,⟨(R u113 Z2615 113),Z6390,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3454,(R (R Z7250 u44 44) u108 108),Z3454,Z3454⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3462,(R (R Z7265 u44 44) u108 108),(R u1 Z4 1)⟩,⟨Z1096,Z4502,Z1096,Z1096⟩,⟨Z1831,Z5461,Z1831,Z1831⟩,⟨Z2645,Z6408,Z2645,Z2645⟩⟩,⟨⟨Z141,Z3708,(R (R Z7605 u44 44) u108 108),Z141⟩,⟨(R Z1251 u72 72),(R (R (R Z4756 u8 8) u72 72) u78 78),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2032,(R Z5683 u103 103),Z2032,Z2032⟩,⟨(R u63 Z2802 63),Z6564,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨Z512,(R (R Z3999 u8 8) u72 72),(R (R Z7824 u44 44) u108 108),Z512⟩,⟨(R u12 Z1425 12),(R (R Z4842 u8 8) u72 72),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨Z2232,Z5990,Z2232,Z2232⟩,⟨Z2975,(R (R Z6832 u44 44) u108 108),Z2975,Z2975⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4231,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1581 93),(R Z5131 u78 78),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2482 u108 108) u128 128),Z6164,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7013,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3527,(R (R Z7325 u44 44) u108 108),(R u65 Z30 65)⟩,⟨Z1145,Z4547,Z1145,Z1145⟩,⟨Z1867,Z5529,Z1867,Z1867⟩,⟨(R u84 Z2669 84),Z6440,(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨Z267,Z3763,(R (R Z7671 u44 44) u108 108),Z267⟩,⟨Z1328,(R (R Z4775 u8 8) u72 72),Z1328,Z1328⟩,⟨Z2073,Z5723,Z2073,Z2073⟩,⟨(R u64 Z2845 64),(R (R Z6604 u44 44) u108 108),(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R Z559 u76 76),(R (R Z4022 u8 8) u72 72),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1473 29),(R (R (R Z4860 u8 8) u72 72) u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2313 109),Z6038,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2994,Z6884,Z2994,Z2994⟩⟩,⟨⟨(R Z957 u20 20),(R Z4340 u103 103),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5162 u78 78),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2516 113),(R (R Z6208 u44 44) u108 108),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R u64 (R u63 Z3269 63) 64),Z7082,(R u64 (R u63 Z3269 63) 64),(R u64 (R u63 Z3269 63) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3578,(R (R Z7378 u44 44) u108 108),(R u65 Z63 65)⟩,⟨Z1177,(R Z4640 u103 103),Z1177,Z1177⟩,⟨Z1945,Z5589,Z1945,Z1945⟩,⟨Z2749,Z6476,Z2749,Z2749⟩⟩,⟨⟨(R Z325 u8 8),Z3848,(R (R Z7741 u44 44) u108 108),(R Z325 u8 8)⟩,⟨Z1369,(R (R Z4807 u8 8) u72 72),Z1369,Z1369⟩,⟨Z2136,Z5780,Z2136,Z2136⟩,⟨Z2867,(R (R Z6644 u44 44) u108 108),Z2867,Z2867⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4122 u78 78),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1497 93),(R (R (R Z4878 u8 8) u72 72) u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2330 45),Z6078,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3034,(R (R Z6925 u44 44) u108 108),Z3034,Z3034⟩⟩,⟨⟨(R u84 Z1019 84),Z4383,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1752,Z5248,Z1752,Z1752⟩,⟨(R u113 Z2550 113),Z6258,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3318,(R (R Z7152 u44 44) u108 108),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3642,(R (R Z7515 u44 44) u108 108),(R u1 Z100 1)⟩,⟨Z1210,Z4696,Z1210,Z1210⟩,⟨Z1971,Z5622,Z1971,Z1971⟩,⟨Z2775,Z6520,Z2775,Z2775⟩⟩,⟨⟨Z455,Z3882,(R (R Z7778 u44 44) u108 108),Z455⟩,⟨Z1402,(R (R Z4824 u8 8) u72 72),Z1402,Z1402⟩,⟨(R Z2184 u108 108),(R Z5821 u103 103),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u113 Z2921 113),Z6704,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u80 Z758 80),(R Z4176 u78 78),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1531 93),(R (R Z4898 u8 8) u72 72),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2382,Z6126,Z2382,Z2382⟩,⟨Z3061,(R (R Z6985 u44 44) u108 108),Z3061,Z3061⟩⟩,⟨⟨(R u84 Z1035 84),Z4442,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1799,Z5283,Z1799,Z1799⟩,⟨(R u49 Z2588 49),Z6356,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3359,(R (R Z7220 u44 44) u108 108),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3467,Z7270,(R u1 Z18 1)⟩,⟨Z1111,Z4514,Z1111,Z1111⟩,⟨Z1845,Z5466,Z1845,Z1845⟩,⟨(R Z2652 u20 20),Z6416,(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨(R u84 Z177 84),Z3719,(R (R Z7614 u44 44) u108 108),(R u84 Z177 84)⟩,⟨(R u93 Z1286 93),(R (R (R (R Z4760 u8 8) u72 72) u78 78) u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2038,Z5705,Z2038,Z2038⟩,⟨Z2817,(R (R Z6576 u44 44) u108 108),Z2817,Z2817⟩⟩,⟨⟨(R u12 Z518 12),(R (R Z4007 u8 8) u72 72),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1440,(R (R Z4846 u8 8) u72 72),Z1440,Z1440⟩,⟨(R Z2236 u108 108),Z5998,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2982,Z6843,Z2982,Z2982⟩⟩,⟨⟨(R Z906 u20 20),Z4246,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u93 Z1593 93),(R (R Z5140 u78 78) u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2497 49),Z6180,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R Z3183 u61 61),(R (R Z7019 u44 44) u108 108),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩⟩,⟨⟨⟨Z35,Z3542,Z7337,Z35⟩,⟨Z1149,Z4568,Z1149,Z1149⟩,⟨(R u45 Z1873 45),Z5538,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u84 Z2674 84),Z6452,(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨Z292,Z3795,(R (R Z7698 u44 44) u108 108),Z292⟩,⟨Z1347,(R (R Z4779 u8 8) u72 72),Z1347,Z1347⟩,⟨(R (R Z2081 u72 72) u103 103),(R Z5730 u103 103),(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨(R u64 Z2849 64),Z6616,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R Z563 u76 76),(R (R Z4030 u8 8) u72 72),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1485 93),(R (R Z4864 u8 8) u72 72),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2317 109),Z6052,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z2998,(R (R Z6894 u44 44) u108 108),Z2998,Z2998⟩⟩,⟨⟨Z962,Z4356,Z962,Z962⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5174 u78 78),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2521 113),Z6222,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R u64 (R u63 Z3273 63) 64),(R (R Z7088 u44 44) u108 108),(R u64 (R u63 Z3273 63) 64),(R u64 (R u63 Z3273 63) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3595,Z7384,(R u65 Z67 65)⟩,⟨Z1186,Z4654,Z1186,Z1186⟩,⟨Z1951,Z5599,Z1951,Z1951⟩,⟨Z2756,Z6484,Z2756,Z2756⟩⟩,⟨⟨(R Z347 u72 72),Z3857,(R (R Z7748 u44 44) u108 108),(R Z347 u72 72)⟩,⟨Z1380,(R (R Z4811 u8 8) u72 72),Z1380,Z1380⟩,⟨(R Z2158 u44 44),(R Z5790 u103 103),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2873,Z6656,Z2873,Z2873⟩⟩,⟨⟨(R Z692 u16 16),(R Z4136 u78 78),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1501 29),(R (R Z4883 u8 8) u72 72),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2334 45),Z6086,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3046 u127 127),Z6949,(R Z3046 u127 127),(R Z3046 u127 127)⟩⟩,⟨⟨(R u84 Z1023 84),(R Z4392 u103 103),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1759,Z5256,Z1759,Z1759⟩,⟨(R u113 Z2554 113),(R (R Z6266 u44 44) u108 108),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3326,Z7175,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3656,Z7526,(R u1 Z104 1)⟩,⟨(R (R Z1226 u8 8) u20 20),Z4711,(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨Z1975,Z5641,Z1975,Z1975⟩,⟨Z2779,Z6536,Z2779,Z2779⟩⟩,⟨⟨(R u12 Z470 12),Z3886,(R (R Z7797 u44 44) u108 108),(R u12 Z470 12)⟩,⟨Z1408,(R (R Z4829 u8 8) u72 72),Z1408,Z1408⟩,⟨(R Z2188 u108 108),(R Z5835 u103 103),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u113 Z2934 113),(R (R Z6757 u44 44) u108 108),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80),(R Z4184 u78 78),(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80)⟩,⟨Z1553,(R Z5089 u78 78),Z1553,Z1553⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6134,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨(R u64 Z3070 64),Z6990,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u84 Z1039 84),Z4458,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R Z1813 u103 103),Z5308,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2602 113),Z6366,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3384,Z7236,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3493,(R (R Z7275 u44 44) u108 108),(R u65 Z22 65)⟩,⟨Z1133,Z4527,Z1133,Z1133⟩,⟨Z1851,(R Z5484 u103 103),Z1851,Z1851⟩,⟨Z2660,(R (R Z6424 u44 44) u108 108),Z2660,Z2660⟩⟩,⟨⟨(R u65 Z221 65),Z3735,(R (R Z7645 u44 44) u108 108),(R u65 Z221 65)⟩,⟨(R u93 Z1299 93),(R (R (R Z4764 u8 8) u72 72) u78 78),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2047,Z5711,Z2047,Z2047⟩,⟨(R Z2836 u103 103),Z6584,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z525,(R (R Z4012 u8 8) u72 72),Z525,Z525⟩,⟨Z1446,(R (R (R Z4851 u8 8) u72 72) u103 103),Z1446,Z1446⟩,⟨(R Z2240 u108 108),Z6008,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z2986,Z6857,Z2986,Z2986⟩⟩,⟨⟨(R u84 Z921 84),Z4316,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u80 Z1638 80),(R Z5148 u78 78),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2508 113),Z6190,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3208 u128 128),Z7041,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3550,Z7348,(R u1 Z39 1)⟩,⟨Z1160,Z4594,Z1160,Z1160⟩,⟨Z1924,Z5555,Z1924,Z1924⟩,⟨(R u113 Z2713 113),Z6460,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z3813,(R (R Z7712 u44 44) u108 108),(R (R Z297 u72 72) u78 78)⟩,⟨Z1354,(R (R Z4799 u8 8) u72 72),Z1354,Z1354⟩,⟨(R u45 Z2095 45),Z5747,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2853,Z6624,Z2853,Z2853⟩⟩,⟨⟨(R u12 Z573 12),(R (R Z4035 u8 8) u72 72),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u93 Z1489 93),(R (R Z4869 u8 8) u72 72),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2321 109),Z6062,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3009,Z6905,Z3009,Z3009⟩⟩,⟨⟨(R u84 Z970 84),Z4362,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1723,Z5213,Z1723,Z1723⟩,⟨(R u49 Z2525 49),Z6238,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R u64 Z3277 64),Z7119,(R u64 Z3277 64),(R u64 Z3277 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3615,Z7492,(R u65 Z71 65)⟩,⟨Z1196,Z4664,Z1196,Z1196⟩,⟨Z1961,Z5605,Z1961,Z1961⟩,⟨Z2764,Z6496,Z2764,Z2764⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3868,(R (R Z7752 u44 44) u108 108),(R (R Z351 u72 72) u103 103)⟩,⟨Z1384,(R (R Z4816 u8 8) u72 72),Z1384,Z1384⟩,⟨Z2170,Z5798,Z2170,Z2170⟩,⟨Z2882,Z6666,Z2882,Z2882⟩⟩,⟨⟨Z696,(R Z4147 u78 78),Z696,Z696⟩,⟨(R u29 Z1506 29),(R (R Z4887 u8 8) u72 72),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2338 45),Z6094,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R Z3050 u127 127),Z6956,(R Z3050 u127 127),(R Z3050 u127 127)⟩⟩,⟨⟨(R u84 Z1027 84),Z4410,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1763,Z5266,Z1763,Z1763⟩,⟨(R u113 Z2558 113),Z6276,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3335,Z7183,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3679,(R (R Z7546 u44 44) u108 108),(R u65 Z118 65)⟩,⟨Z1231,Z4716,Z1231,Z1231⟩,⟨Z1987,Z5660,Z1987,Z1987⟩,⟨Z2783,Z6546,Z2783,Z2783⟩⟩,⟨⟨Z478,(R (R Z3982 u8 8) u72 72),(R (R Z7801 u44 44) u108 108),Z478⟩,⟨Z1412,(R (R Z4833 u8 8) u72 72),Z1412,Z1412⟩,⟨(R Z2211 u44 44),Z5958,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z2949,Z6766,Z2949,Z2949⟩⟩,⟨⟨(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),Z4202,(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z5115 u78 78),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R (R Z6144 u44 44) u108 108),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3087,Z6996,Z3087,Z3087⟩⟩,⟨⟨(R u29 Z1044 29),Z4476,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1818,Z5433,Z1818,Z1818⟩,⟨(R u113 Z2612 113),Z6382,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3434,Z7245,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3500,Z7284,(R u65 Z26 65)⟩,⟨Z1140,Z4540,Z1140,Z1140⟩,⟨Z1860,Z5506,Z1860,Z1860⟩,⟨Z2665,Z6432,Z2665,Z2665⟩⟩,⟨⟨Z244,Z3741,Z7662,Z244⟩,⟨Z1321,(R (R Z4770 u8 8) u72 72),Z1321,Z1321⟩,⟨(R Z2056 u8 8),Z5715,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2840,Z6592,Z2840,Z2840⟩⟩,⟨⟨Z554,(R (R Z4016 u8 8) u72 72),Z554,Z554⟩,⟨(R u84 Z1454 84),(R (R Z4855 u8 8) u72 72),(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨(R u45 Z2299 45),Z6016,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2990,(R (R Z6865 u44 44) u108 108),Z2990,Z2990⟩⟩,⟨⟨(R u84 Z925 84),Z4330,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u80 Z1649 80),(R Z5155 u78 78),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u113 Z2512 113),Z6198,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u64 (R u63 Z3265 63) 64),Z7047,(R u64 (R u63 Z3265 63) 64),(R u64 (R u63 Z3265 63) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3569,(R (R Z7355 u44 44) u108 108),(R u1 Z43 1)⟩,⟨Z1167,Z4612,Z1167,Z1167⟩,⟨Z1936,Z5569,Z1936,Z1936⟩,⟨Z2731,(R (R Z6468 u44 44) u108 108),Z2731,Z2731⟩⟩,⟨⟨Z320,Z3823,(R (R Z7716 u44 44) u108 108),Z320⟩,⟨Z1358,(R (R Z4803 u8 8) u72 72),Z1358,Z1358⟩,⟨(R u109 Z2121 109),(R Z5761 u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u64 Z2858 64),(R (R Z6636 u44 44) u108 108),(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),(R (R Z4040 u8 8) u72 72),(R (R (R u12 Z588 12) u16 16) u44 44),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨(R u93 Z1493 93),(R (R Z4873 u8 8) u72 72),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2325 109),Z6070,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3023,Z6909,Z3023,Z3023⟩⟩,⟨⟨Z988,Z4374,Z988,Z988⟩,⟨Z1737,(R Z5227 u103 103),Z1737,Z1737⟩,⟨(R u49 Z2530 49),Z6248,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R u64 Z3282 64),(R (R Z7130 u44 44) u108 108),(R u64 Z3282 64),(R u64 Z3282 64)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3633,Z7503,(R u1 Z90 1)⟩,⟨Z1200,Z4682,Z1200,Z1200⟩,⟨Z1967,Z5611,Z1967,Z1967⟩,⟨Z2771,(R (R Z6506 u44 44) u108 108),Z2771,Z2771⟩⟩,⟨⟨(R u65 Z441 65),Z3878,Z7770,(R u65 Z441 65)⟩,⟨Z1394,(R (R Z4820 u8 8) u72 72),Z1394,Z1394⟩,⟨Z2180,Z5811,Z2180,Z2180⟩,⟨(R Z2890 u128 128),Z6680,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4163 u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1510 29),(R (R Z4892 u8 8) u72 72),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2358 109),Z6114,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3054,Z6971,Z3054,Z3054⟩⟩,⟨⟨(R u84 Z1031 84),Z4422,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1774,Z5273,Z1774,Z1774⟩,⟨(R u49 Z2577 49),Z6286,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3351,(R (R Z7208 u44 44) u108 108),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3689,(R (R Z7590 u44 44) u108 108),(R u65 Z128 65)⟩,⟨(R u84 Z1238 84),(R (R (R Z4751 u8 8) u72 72) u78 78),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z1998,Z5668,Z1998,Z1998⟩,⟨Z2787,Z6556,Z2787,Z2787⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),(R (R Z3992 u8 8) u72 72),(R (R Z7819 u44 44) u108 108),(R (R Z508 u76 76) u78 78)⟩,⟨Z1417,(R (R Z4838 u8 8) u72 72),Z1417,Z1417⟩,⟨Z2215,Z5978,Z2215,Z2215⟩,⟨Z2965,(R (R Z6799 u44 44) u108 108),Z2965,Z2965⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4218,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1567 29),(R Z5120 u78 78),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2435,Z6154,Z2435,Z2435⟩,⟨(R (R Z3101 u108 108) u128 128),Z7004,(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩,⟨⟨(R u93 Z1082 93),Z4492,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1824,Z5441,Z1824,Z1824⟩,⟨(R u113 Z2616 113),Z6392,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3455,Z7251,Z3455,Z3455⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3463,Z7266,(R u1 Z5 1)⟩,⟨Z1101,Z4504,Z1101,Z1101⟩,⟨Z1834,Z5462,Z1834,Z1834⟩,⟨Z2649,Z6410,Z2649,Z2649⟩⟩,⟨⟨(R u12 Z150 12),Z3710,Z7607,(R u12 Z150 12)⟩,⟨Z1254,(R (R (R Z4757 u8 8) u72 72) u78 78),Z1254,Z1254⟩,⟨Z2033,(R Z5685 u103 103),Z2033,Z2033⟩,⟨(R u63 Z2805 63),Z6570,(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨(R u12 Z513 12),(R (R Z4002 u8 8) u72 72),(R (R Z7825 u44 44) u108 108),(R u12 Z513 12)⟩,⟨Z1426,(R (R Z4843 u8 8) u72 72),Z1426,Z1426⟩,⟨Z2233,Z5992,Z2233,Z2233⟩,⟨Z2976,Z6834,Z2976,Z2976⟩⟩,⟨⟨Z883,Z4234,Z883,Z883⟩,⟨(R u93 Z1582 93),(R Z5135 u78 78),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2490 49),Z6170,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7016 u44 44) u108 108),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3531,Z7330,(R u65 Z31 65)⟩,⟨Z1146,Z4548,Z1146,Z1146⟩,⟨(R Z1868 u108 108),Z5530,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2671,Z6442,Z2671,Z2671⟩⟩,⟨⟨(R Z268 u8 8),Z3765,(R (R Z7690 u44 44) u108 108),(R Z268 u8 8)⟩,⟨Z1329,(R (R (R Z4776 u8 8) u72 72) u103 103),Z1329,Z1329⟩,⟨(R (R Z2078 u72 72) u103 103),(R Z5726 u103 103),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2846,Z6606,Z2846,Z2846⟩⟩,⟨⟨(R Z560 u76 76),(R (R Z4023 u8 8) u72 72),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1477 29),(R (R Z4861 u8 8) u72 72),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2314 109),Z6046,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2995,Z6887,Z2995,Z2995⟩⟩,⟨⟨(R Z958 u20 20),Z4342,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5163 u78 78),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2517 113),Z6210,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R u64 (R u63 Z3270 63) 64),Z7083,(R u64 (R u63 Z3270 63) 64),(R u64 (R u63 Z3270 63) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3589,(R (R Z7379 u44 44) u108 108),(R u65 Z64 65)⟩,⟨Z1180,(R Z4642 u103 103),Z1180,Z1180⟩,⟨Z1946,Z5591,Z1946,Z1946⟩,⟨Z2750,Z6478,Z2750,Z2750⟩⟩,⟨⟨Z326,Z3849,Z7742,Z326⟩,⟨Z1370,(R (R Z4808 u8 8) u72 72),Z1370,Z1370⟩,⟨Z2144,Z5784,Z2144,Z2144⟩,⟨Z2869,(R (R Z6646 u44 44) u108 108),Z2869,Z2869⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4123 u78 78),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1498 93),(R (R (R Z4879 u8 8) u72 72) u103 103),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2331 45),Z6081,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3035,Z6930,Z3035,Z3035⟩⟩,⟨⟨(R u84 Z1020 84),Z4384,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1754,(R Z5250 u103 103),Z1754,Z1754⟩,⟨(R u113 Z2551 113),Z6260,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3319,(R (R Z7153 u44 44) u108 108),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3645,Z7522,(R u1 Z101 1)⟩,⟨Z1216,Z4698,Z1216,Z1216⟩,⟨Z1972,(R Z5630 u103 103),Z1972,Z1972⟩,⟨Z2776,Z6524,Z2776,Z2776⟩⟩,⟨⟨Z459,Z3883,(R (R Z7779 u44 44) u108 108),Z459⟩,⟨Z1405,(R (R Z4826 u8 8) u72 72),Z1405,Z1405⟩,⟨(R Z2185 u108 108),(R Z5824 u103 103),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u113 Z2927 113),(R (R Z6724 u44 44) u108 108),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u80 Z760 80),(R Z4179 u78 78),(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u93 Z1533 93),(R (R Z4899 u8 8) u72 72),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2383 45),Z6128,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u64 Z3063 64),Z6986,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R u84 Z1036 84),Z4450,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1800,(R Z5286 u103 103),Z1800,Z1800⟩,⟨(R u49 Z2589 49),Z6358,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3373,Z7230,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3488,(R (R Z7272 u44 44) u108 108),(R u65 Z19 65)⟩,⟨Z1114,Z4516,Z1114,Z1114⟩,⟨Z1847,Z5467,Z1847,Z1847⟩,⟨(R Z2653 u20 20),Z6418,(R Z2653 u20 20),(R Z2653 u20 20)⟩⟩,⟨⟨(R u84 Z183 84),Z3722,(R (R Z7616 u44 44) u108 108),(R u84 Z183 84)⟩,⟨(R u93 Z1287 93),(R (R (R Z4761 u8 8) u72 72) u78 78),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2041,Z5708,Z2041,Z2041⟩,⟨Z2820,Z6578,Z2820,Z2820⟩⟩,⟨⟨(R u12 Z519 12),(R (R Z4008 u8 8) u72 72),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u84 Z1441 84),(R (R Z4847 u8 8) u72 72),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R Z2237 u108 108),(R (R Z6002 u44 44) u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z2983,Z6848,Z2983,Z2983⟩⟩,⟨⟨(R Z907 u20 20),Z4247,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1606,(R Z5141 u78 78),Z1606,Z1606⟩,⟨(R u49 Z2505 49),Z6182,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3205 u128 128),(R (R Z7020 u44 44) u108 108),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3545,Z7339,(R u1 Z36 1)⟩,⟨Z1154,Z4576,Z1154,Z1154⟩,⟨(R u109 Z1905 109),Z5542,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2675,Z6454,Z2675,Z2675⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z3799,Z7701,(R (R Z294 u72 72) u78 78)⟩,⟨Z1348,(R (R Z4780 u8 8) u72 72),Z1348,Z1348⟩,⟨Z2083,Z5735,Z2083,Z2083⟩,⟨Z2850,Z6618,Z2850,Z2850⟩⟩,⟨⟨Z564,(R (R Z4031 u8 8) u72 72),Z564,Z564⟩,⟨(R u93 Z1486 93),(R (R Z4865 u8 8) u72 72),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2318 109),Z6054,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z2999,Z6896,Z2999,Z2999⟩⟩,⟨⟨(R u84 Z967 84),Z4358,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5175 u78 78),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2522,Z6224,Z2522,Z2522⟩,⟨(R u64 (R u63 Z3274 63) 64),Z7089,(R u64 (R u63 Z3274 63) 64),(R u64 (R u63 Z3274 63) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3596,Z7393,(R u65 Z68 65)⟩,⟨Z1187,Z4658,Z1187,Z1187⟩,⟨Z1953,(R Z5600 u103 103),Z1953,Z1953⟩,⟨Z2757,Z6486,Z2757,Z2757⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3860,(R (R Z7749 u44 44) u108 108),(R (R Z348 u72 72) u103 103)⟩,⟨Z1381,(R (R Z4813 u8 8) u72 72),Z1381,Z1381⟩,⟨(R Z2159 u44 44),(R Z5792 u103 103),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2876,Z6658,Z2876,Z2876⟩⟩,⟨⟨(R Z693 u16 16),(R Z4138 u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1502 29),(R (R Z4884 u8 8) u72 72),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2335 45),Z6088,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3047 u127 127),Z6950,(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨(R u84 Z1024 84),Z4394,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1760,Z5258,Z1760,Z1760⟩,⟨(R u113 Z2555 113),(R (R Z6268 u44 44) u108 108),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3327,Z7176,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3671,(R (R Z7532 u44 44) u108 108),(R u65 Z115 65)⟩,⟨(R (R Z1227 u8 8) u20 20),Z4712,(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨Z1976,Z5643,Z1976,Z1976⟩,⟨Z2780,Z6538,Z2780,Z2780⟩⟩,⟨⟨(R u12 Z471 12),Z3966,(R (R Z7798 u44 44) u108 108),(R u12 Z471 12)⟩,⟨Z1409,(R (R (R Z4830 u8 8) u72 72) u103 103),Z1409,Z1409⟩,⟨Z2189,Z5850,Z2189,Z2189⟩,⟨(R u113 Z2939 113),Z6758,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80),Z4194,(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80)⟩,⟨(R u29 Z1554 29),(R Z5092 u78 78),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2395 45),Z6136,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R Z3076 u44 44),Z6992,(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨(R u84 Z1040 84),Z4462,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R Z1814 u103 103),Z5421,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2603 113),Z6368,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3385,Z7240,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3495,(R (R Z7276 u44 44) u108 108),(R u65 Z23 65)⟩,⟨Z1134,Z4534,Z1134,Z1134⟩,⟨Z1854,(R Z5486 u103 103),Z1854,Z1854⟩,⟨(R u84 Z2661 84),Z6426,(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨(R u65 Z227 65),Z3737,Z7647,(R u65 Z227 65)⟩,⟨Z1304,(R (R (R Z4765 u8 8) u72 72) u78 78),Z1304,Z1304⟩,⟨(R Z2052 u8 8),Z5712,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨(R (R Z2837 u103 103) u127 127),Z6586,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨Z531,(R (R Z4013 u8 8) u72 72),Z531,Z531⟩,⟨(R u84 Z1448 84),(R (R Z4852 u8 8) u72 72),(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨Z2241,Z6010,Z2241,Z2241⟩,⟨Z2987,Z6858,Z2987,Z2987⟩⟩,⟨⟨(R u84 Z922 84),Z4318,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u80 Z1640 80),(R Z5150 u78 78),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u113 Z2509 113),Z6192,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3209,Z7042,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3563,Z7351,(R u1 Z40 1)⟩,⟨Z1161,Z4608,Z1161,Z1161⟩,⟨Z1925,(R Z5560 u103 103),Z1925,Z1925⟩,⟨(R u113 Z2714 113),Z6462,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3816,(R (R Z7713 u44 44) u108 108),(R Z298 u78 78)⟩,⟨Z1355,(R (R Z4800 u8 8) u72 72),Z1355,Z1355⟩,⟨(R u109 Z2110 109),Z5748,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u64 Z2854 64),(R (R Z6630 u44 44) u108 108),(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R u12 Z579 12),(R (R Z4036 u8 8) u72 72),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u93 Z1490 93),(R (R Z4870 u8 8) u72 72),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2322 109),Z6064,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u63 Z3011 63),Z6906,(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨(R u84 Z971 84),Z4363,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1734,Z5218,Z1734,Z1734⟩,⟨(R u49 Z2526 49),Z6242,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R u64 Z3278 64),Z7120,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩⟩,⟨⟨⟨Z87,Z3619,(R (R Z7494 u44 44) u108 108),Z87⟩,⟨Z1197,Z4666,Z1197,Z1197⟩,⟨Z1962,Z5606,Z1962,Z1962⟩,⟨Z2768,Z6498,Z2768,Z2768⟩⟩,⟨⟨(R Z352 u103 103),Z3874,Z7754,(R Z352 u103 103)⟩,⟨Z1385,(R (R Z4817 u8 8) u72 72),Z1385,Z1385⟩,⟨Z2171,Z5799,Z2171,Z2171⟩,⟨Z2885,Z6668,Z2885,Z2885⟩⟩,⟨⟨Z724,(R Z4155 u78 78),Z724,Z724⟩,⟨(R u29 Z1507 29),(R (R Z4889 u8 8) u72 72),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2339 45),Z6096,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3051 u127 127),Z6962,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R u84 Z1028 84),Z4414,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1765,Z5270,Z1765,Z1765⟩,⟨Z2574,Z6278,Z2574,Z2574⟩,⟨Z3337,Z7203,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3680,(R (R Z7547 u44 44) u108 108),(R u65 Z125 65)⟩,⟨(R u84 Z1232 84),Z4722,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z1990,Z5665,Z1990,Z1990⟩,⟨Z2784,Z6550,Z2784,Z2784⟩⟩,⟨⟨Z505,(R (R Z3983 u8 8) u72 72),Z7803,Z505⟩,⟨Z1413,(R (R Z4834 u8 8) u72 72),Z1413,Z1413⟩,⟨(R Z2212 u44 44),Z5962,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2958,Z6770,Z2958,Z2958⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4206,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1564 29),(R Z5116 u78 78),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2409 109),Z6146,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3093,Z7001,Z3093,Z3093⟩⟩,⟨⟨(R u93 Z1070 93),Z4478,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1819,Z5434,Z1819,Z1819⟩,⟨(R u113 Z2613 113),Z6384,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3451,Z7248,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3501,Z7290,(R u65 Z27 65)⟩,⟨Z1142,Z4542,Z1142,Z1142⟩,⟨Z1863,Z5521,Z1863,Z1863⟩,⟨Z2666,Z6434,Z2666,Z2666⟩⟩,⟨⟨Z247,Z3756,(R (R Z7667 u44 44) u108 108),Z247⟩,⟨Z1322,(R (R Z4771 u8 8) u72 72),Z1322,Z1322⟩,⟨Z2067,Z5718,Z2067,Z2067⟩,⟨Z2841,Z6594,Z2841,Z2841⟩⟩,⟨⟨Z555,(R (R (R Z4018 u8 8) u72 72) u103 103),Z555,Z555⟩,⟨(R u84 Z1457 84),(R (R Z4856 u8 8) u72 72),(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R u45 Z2302 45),Z6024,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z2991,(R (R Z6866 u44 44) u108 108),Z2991,Z2991⟩⟩,⟨⟨Z934,Z4334,Z934,Z934⟩,⟨(R Z1654 u128 128),(R (R Z5157 u78 78) u103 103),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u113 Z2513 113),Z6200,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R u64 (R u63 Z3266 63) 64),Z7049,(R u64 (R u63 Z3266 63) 64),(R u64 (R u63 Z3266 63) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3572,(R (R Z7363 u44 44) u108 108),(R u1 Z44 1)⟩,⟨Z1170,Z4614,Z1170,Z1170⟩,⟨Z1937,Z5573,Z1937,Z1937⟩,⟨Z2734,Z6470,Z2734,Z2734⟩⟩,⟨⟨(R Z321 u8 8),Z3829,Z7733,(R Z321 u8 8)⟩,⟨Z1359,(R (R Z4804 u8 8) u72 72),Z1359,Z1359⟩,⟨(R u109 Z2122 109),Z5770,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2859,(R (R Z6638 u44 44) u108 108),Z2859,Z2859⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),(R (R Z4042 u8 8) u72 72),(R (R (R u12 Z591 12) u16 16) u44 44),(R (R (R u12 Z591 12) u16 16) u44 44)⟩,⟨(R u93 Z1494 93),(R (R Z4874 u8 8) u72 72),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2326 109),Z6072,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3028,(R (R Z6910 u44 44) u108 108),Z3028,Z3028⟩⟩,⟨⟨(R u84 Z1016 84),Z4378,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1749,Z5231,Z1749,Z1749⟩,⟨(R u49 Z2531 49),Z6252,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R u64 Z3283 64),(R (R Z7138 u44 44) u108 108),(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3635,(R (R Z7505 u44 44) u108 108),(R u1 Z91 1)⟩,⟨Z1201,Z4683,Z1201,Z1201⟩,⟨Z1968,Z5613,Z1968,Z1968⟩,⟨Z2772,(R (R Z6508 u44 44) u108 108),Z2772,Z2772⟩⟩,⟨⟨(R u65 Z446 65),Z3879,Z7771,(R u65 Z446 65)⟩,⟨Z1395,(R (R Z4821 u8 8) u72 72),Z1395,Z1395⟩,⟨Z2181,Z5812,Z2181,Z2181⟩,⟨(R Z2891 u128 128),Z6692,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z750,(R Z4167 u78 78),Z750,Z750⟩,⟨(R u93 Z1527 93),(R (R Z4894 u8 8) u72 72),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2360 109),Z6118,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3056,(R (R Z6975 u44 44) u108 108),Z3056,Z3056⟩⟩,⟨⟨(R u84 Z1032 84),Z4426,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1788,Z5275,Z1788,Z1788⟩,⟨(R u49 Z2578 49),Z6288,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3352,Z7210,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3690,Z7592,(R u65 Z129 65)⟩,⟨(R u84 Z1240 84),(R (R (R Z4753 u8 8) u72 72) u78 78),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z2001,Z5670,Z2001,Z2001⟩,⟨(R u63 Z2795 63),Z6558,(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨(R Z509 u76 76),(R (R Z3994 u8 8) u72 72),(R (R Z7820 u44 44) u108 108),(R Z509 u76 76)⟩,⟨(R u12 Z1419 12),(R (R Z4839 u8 8) u72 72),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨Z2229,Z5980,Z2229,Z2229⟩,⟨Z2968,Z6809,Z2968,Z2968⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4226,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z5124 u78 78),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R (R Z2457 u16 16) u44 44),Z6156,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨(R (R Z3103 u108 108) u128 128),(R (R Z7009 u44 44) u108 108),(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩⟩,⟨⟨(R u93 Z1083 93),Z4494,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1825,Z5454,Z1825,Z1825⟩,⟨(R u113 Z2617 113),Z6394,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3456,Z7257,Z3456,Z3456⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3464,Z7268,(R u1 Z8 1)⟩,⟨Z1107,Z4506,Z1107,Z1107⟩,⟨Z1837,Z5464,Z1837,Z1837⟩,⟨(R Z2650 u20 20),Z6412,(R Z2650 u20 20),(R Z2650 u20 20)⟩⟩,⟨⟨(R u12 Z156 12),Z3715,(R (R Z7612 u44 44) u108 108),(R u12 Z156 12)⟩,⟨(R u29 Z1255 29),(R (R (R Z4758 u8 8) u72 72) u78 78),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2035,Z5690,Z2035,Z2035⟩,⟨(R u63 Z2807 63),Z6572,(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R u12 Z515 12),(R (R Z4003 u8 8) u72 72),(R (R Z7828 u44 44) u108 108),(R u12 Z515 12)⟩,⟨(R u12 Z1429 12),(R (R Z4844 u8 8) u72 72),(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨Z2234,Z5994,Z2234,Z2234⟩,⟨Z2978,Z6840,Z2978,Z2978⟩⟩,⟨⟨(R Z904 u20 20),Z4242,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u93 Z1590 93),(R Z5138 u78 78),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2491 49),Z6172,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3158,(R (R Z7017 u44 44) u108 108),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3536,Z7332,(R u65 Z32 65)⟩,⟨Z1147,Z4553,Z1147,Z1147⟩,⟨(R Z1869 u108 108),Z5532,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u84 Z2672 84),Z6444,(R u84 Z2672 84),(R u84 Z2672 84)⟩⟩,⟨⟨(R Z269 u8 8),Z3793,Z7692,(R Z269 u8 8)⟩,⟨Z1330,(R (R Z4777 u8 8) u72 72),Z1330,Z1330⟩,⟨(R (R Z2079 u72 72) u103 103),(R Z5728 u103 103),(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2847,Z6612,Z2847,Z2847⟩⟩,⟨⟨(R Z561 u76 76),(R (R Z4026 u8 8) u72 72),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R Z4862 u8 8) u72 72),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2315 109),Z6048,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2996,Z6892,Z2996,Z2996⟩⟩,⟨⟨(R Z959 u20 20),Z4350,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5168 u78 78) u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2518 113),Z6218,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R u64 (R u63 Z3271 63) 64),Z7085,(R u64 (R u63 Z3271 63) 64),(R u64 (R u63 Z3271 63) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3591,(R (R Z7380 u44 44) u108 108),(R u65 Z65 65)⟩,⟨Z1182,(R Z4644 u103 103),Z1182,Z1182⟩,⟨Z1948,Z5595,Z1948,Z1948⟩,⟨Z2754,Z6480,Z2754,Z2754⟩⟩,⟨⟨Z340,Z3850,Z7743,Z340⟩,⟨Z1374,(R (R Z4809 u8 8) u72 72),Z1374,Z1374⟩,⟨Z2156,Z5786,Z2156,Z2156⟩,⟨Z2870,(R (R Z6648 u44 44) u108 108),Z2870,Z2870⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4130 u78 78),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1499 93),(R (R (R Z4880 u8 8) u72 72) u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2332 45),Z6082,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3041,Z6946,Z3041,Z3041⟩⟩,⟨⟨(R u84 Z1021 84),Z4386,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1755,Z5254,Z1755,Z1755⟩,⟨(R u113 Z2552 113),Z6262,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3320,(R (R Z7154 u44 44) u108 108),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3649,(R (R Z7524 u44 44) u108 108),(R u1 Z102 1)⟩,⟨(R (R Z1222 u8 8) u20 20),Z4702,(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨Z1973,Z5635,Z1973,Z1973⟩,⟨Z2777,Z6528,Z2777,Z2777⟩⟩,⟨⟨(R u12 Z460 12),Z3884,(R (R Z7780 u44 44) u108 108),(R u12 Z460 12)⟩,⟨Z1406,(R (R Z4827 u8 8) u72 72),Z1406,Z1406⟩,⟨(R Z2186 u108 108),(R Z5832 u103 103),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u113 Z2928 113),Z6736,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z776,(R Z4180 u78 78),Z776,Z776⟩,⟨(R u93 Z1535 93),(R (R Z4901 u8 8) u72 72),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6130,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨(R u64 Z3065 64),Z6987,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R u84 Z1037 84),Z4454,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1811,(R Z5288 u103 103),Z1811,Z1811⟩,⟨(R u49 Z2590 49),Z6360,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3375,(R (R Z7231 u44 44) u108 108),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3489,(R (R Z7273 u44 44) u108 108),(R u65 Z20 65)⟩,⟨Z1119,Z4519,Z1119,Z1119⟩,⟨Z1848,Z5474,Z1848,Z1848⟩,⟨(R Z2654 u20 20),Z6420,(R Z2654 u20 20),(R Z2654 u20 20)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3724,(R (R Z7636 u44 44) u108 108),(R (R Z189 u72 72) u76 76)⟩,⟨(R u93 Z1292 93),(R (R (R Z4762 u8 8) u72 72) u78 78),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2042,(R Z5709 u103 103),Z2042,Z2042⟩,⟨(R (R Z2834 u103 103) u127 127),Z6580,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R u12 Z522 12),(R (R Z4009 u8 8) u72 72),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1443,(R (R Z4849 u8 8) u72 72),Z1443,Z1443⟩,⟨(R Z2238 u108 108),(R (R Z6004 u44 44) u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z2984,(R (R Z6849 u44 44) u108 108),Z2984,Z2984⟩⟩,⟨⟨Z908,Z4248,Z908,Z908⟩,⟨(R u64 Z1624 64),(R Z5145 u78 78),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u113 Z2506 113),Z6184,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3206 u128 128),Z7025,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3546,Z7341,(R u1 Z37 1)⟩,⟨Z1155,Z4580,Z1155,Z1155⟩,⟨(R u109 Z1906 109),Z5547,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2682 49),Z6456,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z3800,(R (R Z7705 u44 44) u108 108),(R (R Z295 u72 72) u78 78)⟩,⟨Z1349,(R (R Z4781 u8 8) u72 72),Z1349,Z1349⟩,⟨(R u45 Z2084 45),Z5736,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u64 Z2851 64),Z6620,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R u12 Z567 12),(R (R Z4032 u8 8) u72 72),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1487 93),(R (R Z4866 u8 8) u72 72),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2319 109),Z6056,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u63 Z3005 63),Z6903,(R u63 Z3005 63),(R u63 Z3005 63)⟩⟩,⟨⟨(R u84 Z968 84),Z4359,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5176 u78 78),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2523 49),Z6226,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R u64 Z3275 64),(R (R Z7100 u44 44) u108 108),(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3613,Z7395,(R u65 Z69 65)⟩,⟨Z1193,Z4662,Z1193,Z1193⟩,⟨Z1956,Z5601,Z1956,Z1956⟩,⟨Z2762,Z6488,Z2762,Z2762⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3861,(R (R Z7750 u44 44) u108 108),(R (R Z349 u72 72) u103 103)⟩,⟨Z1382,(R (R Z4814 u8 8) u72 72),Z1382,Z1382⟩,⟨(R Z2160 u44 44),(R Z5793 u103 103),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨Z2878,Z6660,Z2878,Z2878⟩⟩,⟨⟨(R Z694 u16 16),(R Z4142 u78 78),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1503 29),(R (R Z4885 u8 8) u72 72),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2336 45),Z6090,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R Z3048 u127 127),(R (R Z6952 u44 44) u108 108),(R Z3048 u127 127),(R Z3048 u127 127)⟩⟩,⟨⟨(R u84 Z1025 84),Z4402,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1761,(R Z5260 u103 103),Z1761,Z1761⟩,⟨(R u113 Z2556 113),Z6270,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3328,Z7177,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3672,Z7533,(R u65 Z116 65)⟩,⟨(R u84 Z1228 84),Z4714,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z1983,Z5650,Z1983,Z1983⟩,⟨Z2781,(R (R Z6542 u44 44) u108 108),Z2781,Z2781⟩⟩,⟨⟨(R u12 Z472 12),(R (R (R Z3978 u8 8) u72 72) u78 78),(R (R Z7799 u44 44) u108 108),(R u12 Z472 12)⟩,⟨Z1410,(R (R Z4831 u8 8) u72 72),Z1410,Z1410⟩,⟨Z2209,Z5869,Z2209,Z2209⟩,⟨Z2942,Z6759,Z2942,Z2942⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),Z4196,(R u80 (R (R Z826 u76 76) u78 78) 80),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨(R u29 Z1555 29),(R Z5093 u78 78),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u63 (R u45 Z2396 45) 63),Z6138,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3080,Z6993,Z3080,Z3080⟩⟩,⟨⟨(R u84 Z1041 84),Z4463,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1815,Z5422,Z1815,Z1815⟩,⟨(R u113 Z2604 113),(R (R Z6374 u44 44) u108 108),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3432,(R (R Z7241 u44 44) u108 108),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3496,Z7280,(R u65 Z24 65)⟩,⟨Z1137,Z4538,Z1137,Z1137⟩,⟨Z1856,Z5491,Z1856,Z1856⟩,⟨Z2662,Z6428,Z2662,Z2662⟩⟩,⟨⟨(R u65 Z233 65),Z3738,(R (R Z7653 u44 44) u108 108),(R u65 Z233 65)⟩,⟨Z1307,(R (R (R Z4766 u8 8) u72 72) u78 78),Z1307,Z1307⟩,⟨(R Z2053 u8 8),Z5713,(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨(R (R Z2838 u103 103) u127 127),Z6588,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨Z550,(R (R Z4014 u8 8) u72 72),Z550,Z550⟩,⟨(R u84 Z1450 84),(R (R Z4853 u8 8) u72 72),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u45 Z2297 45),Z6012,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2988,(R (R Z6863 u44 44) u108 108),Z2988,Z2988⟩⟩,⟨⟨(R u84 Z923 84),Z4327,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u80 Z1644 80),(R Z5152 u78 78),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2510 113),Z6194,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u64 (R u63 Z3216 63) 64),Z7045,(R u64 (R u63 Z3216 63) 64),(R u64 (R u63 Z3216 63) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3564,Z7353,(R u1 Z41 1)⟩,⟨Z1165,Z4610,Z1165,Z1165⟩,⟨Z1928,(R Z5563 u103 103),Z1928,Z1928⟩,⟨(R u113 Z2719 113),Z6464,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z3818,(R (R Z7714 u44 44) u108 108),(R (R Z299 u72 72) u78 78)⟩,⟨Z1356,(R (R Z4801 u8 8) u72 72),Z1356,Z1356⟩,⟨(R u109 Z2115 109),Z5750,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u64 Z2855 64),(R (R Z6632 u44 44) u108 108),(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R (R Z4038 u8 8) u72 72),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u93 Z1491 93),(R (R Z4871 u8 8) u72 72),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2323 109),Z6066,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u63 Z3016 63),Z6907,(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩,⟨⟨(R u84 Z972 84),Z4364,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1735,Z5220,Z1735,Z1735⟩,⟨(R u49 Z2528 49),Z6244,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R u64 Z3279 64),(R (R Z7121 u44 44) u108 108),(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩⟩,⟨⟨⟨Z88,Z3620,Z7501,Z88⟩,⟨Z1198,Z4667,Z1198,Z1198⟩,⟨Z1963,Z5608,Z1963,Z1963⟩,⟨Z2769,Z6500,Z2769,Z2769⟩⟩,⟨⟨Z406,Z3875,Z7759,Z406⟩,⟨Z1386,(R (R (R Z4818 u8 8) u72 72) u103 103),Z1386,Z1386⟩,⟨Z2172,Z5804,Z2172,Z2172⟩,⟨(R Z2887 u128 128),Z6674,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R Z745 u16 16),(R Z4156 u78 78),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1508 29),(R (R Z4890 u8 8) u72 72),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2356 109),Z6102,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3052,(R (R Z6964 u44 44) u108 108),Z3052,Z3052⟩⟩,⟨⟨(R u84 Z1029 84),Z4415,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1770,Z5271,Z1770,Z1770⟩,⟨Z2575,Z6280,Z2575,Z2575⟩,⟨Z3339,Z7204,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3682,(R (R Z7550 u44 44) u108 108),(R u65 Z126 65)⟩,⟨(R u84 Z1234 84),Z4723,(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨Z1995,Z5666,Z1995,Z1995⟩,⟨Z2785,Z6552,Z2785,Z2785⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R (R Z3990 u8 8) u72 72),Z7808,(R (R Z506 u76 76) u78 78)⟩,⟨Z1414,(R (R Z4835 u8 8) u72 72),Z1414,Z1414⟩,⟨(R Z2213 u44 44),Z5968,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z2959,(R (R Z6772 u44 44) u108 108),Z2959,Z2959⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4210,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1565 29),(R Z5117 u78 78),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2412 109),Z6148,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R (R Z3099 u108 108) u128 128),(R (R Z7002 u44 44) u108 108),(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩,⟨⟨(R u93 Z1076 93),Z4486,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1821,Z5436,Z1821,Z1821⟩,⟨(R u113 Z2614 113),Z6386,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3452,Z7249,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3505,(R (R Z7313 u44 44) u108 108),(R u65 Z28 65)⟩,⟨Z1143,Z4543,Z1143,Z1143⟩,⟨(R Z1865 u108 108),Z5526,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u84 Z2667 84),Z6436,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨Z255,Z3758,(R (R Z7668 u44 44) u108 108),Z255⟩,⟨Z1323,(R (R Z4772 u8 8) u72 72),Z1323,Z1323⟩,⟨Z2068,Z5719,Z2068,Z2068⟩,⟨(R u64 Z2842 64),Z6596,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨Z556,(R (R (R Z4019 u8 8) u72 72) u103 103),Z556,Z556⟩,⟨(R Z1462 u76 76),(R (R Z4857 u8 8) u72 72),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u45 Z2306 45),Z6030,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2992,(R (R Z6867 u44 44) u108 108),Z2992,Z2992⟩⟩,⟨⟨Z936,Z4336,Z936,Z936⟩,⟨Z1659,(R Z5158 u78 78),Z1659,Z1659⟩,⟨(R u113 Z2514 113),Z6202,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R u64 (R u63 Z3267 63) 64),(R (R Z7061 u44 44) u108 108),(R u64 (R u63 Z3267 63) 64),(R u64 (R u63 Z3267 63) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3574,(R (R Z7370 u44 44) u108 108),(R u1 Z45 1)⟩,⟨Z1172,Z4616,Z1172,Z1172⟩,⟨Z1940,Z5581,Z1940,Z1940⟩,⟨Z2744,Z6472,Z2744,Z2744⟩⟩,⟨⟨(R Z322 u8 8),Z3830,(R (R Z7734 u44 44) u108 108),(R Z322 u8 8)⟩,⟨Z1360,(R (R (R Z4805 u8 8) u72 72) u103 103),Z1360,Z1360⟩,⟨(R u109 Z2128 109),Z5772,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u64 Z2860 64),(R (R Z6640 u44 44) u108 108),(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨Z618,(R (R Z4043 u8 8) u72 72),Z618,Z618⟩,⟨(R u93 Z1495 93),(R (R (R Z4876 u8 8) u72 72) u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2328 109),(R (R Z6074 u44 44) u108 108),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3029,Z6911,Z3029,Z3029⟩⟩,⟨⟨(R u84 Z1017 84),Z4381,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1750,Z5237,Z1750,Z1750⟩,⟨(R u49 Z2532 49),Z6254,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R u64 Z3284 64),(R (R Z7145 u44 44) u108 108),(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3639,Z7509,(R u1 Z92 1)⟩,⟨Z1203,Z4686,Z1203,Z1203⟩,⟨Z1969,Z5615,Z1969,Z1969⟩,⟨Z2773,Z6512,Z2773,Z2773⟩⟩,⟨⟨(R u65 Z447 65),Z3880,(R (R Z7776 u44 44) u108 108),(R u65 Z447 65)⟩,⟨Z1396,(R (R Z4822 u8 8) u72 72),Z1396,Z1396⟩,⟨Z2182,Z5814,Z2182,Z2182⟩,⟨(R Z2892 u128 128),Z6694,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u80 Z755 80),(R Z4174 u78 78),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1528 93),(R (R Z4895 u8 8) u72 72),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2361 109),Z6120,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u64 Z3057 64),Z6979,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨(R u84 Z1033 84),Z4434,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1789,(R Z5277 u103 103),Z1789,Z1789⟩,⟨(R u49 Z2579 49),Z6350,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3353,Z7216,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3691,(R (R Z7598 u44 44) u108 108),(R u65 Z130 65)⟩,⟨Z1242,(R (R (R Z4754 u8 8) u72 72) u78 78),Z1242,Z1242⟩,⟨Z2030,Z5677,Z2030,Z2030⟩,⟨(R u63 Z2796 63),Z6560,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z3996 u8 8) u72 72),(R (R Z7821 u44 44) u108 108),(R Z510 u78 78)⟩,⟨Z1420,(R (R Z4840 u8 8) u72 72),Z1420,Z1420⟩,⟨Z2230,Z5984,Z2230,Z2230⟩,⟨Z2970,(R (R Z6811 u44 44) u108 108),Z2970,Z2970⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4227,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z5125 u78 78),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u80 Z2470 80),Z6158,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨(R (R Z3104 u108 108) u128 128),Z7010,(R (R Z3104 u108 108) u128 128),(R (R Z3104 u108 108) u128 128)⟩⟩,⟨⟨Z1091,Z4498,Z1091,Z1091⟩,⟨Z1828,Z5455,Z1828,Z1828⟩,⟨Z2626,Z6402,Z2626,Z2626⟩,⟨Z3458,(R (R Z7258 u44 44) u108 108),Z3458,Z3458⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34169 ok34169)
