import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s26069 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 864776894858919964) (lf 548871) (lf 548871)) (node (lf 25841409253391) (lf 918833285130780702) (lf 25841409253391) (lf 25841409253391)) (node (lf 8560226109437932765320) (lf 9150503900445091135552) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1957999) (lf 7674512145478718750734) (lf 1957999) (lf 1957999))) (node (node (lf 1946263557) (lf 864786796906020910) (lf 1946263557) (lf 1946263557)) (node (lf 103916265447589) (lf 1008905279020367912) (lf 103916265447589) (lf 103916265447589)) (node (lf 1744981) (lf 114359612276816) (lf 1744981) (lf 1744981)) (node (lf 16712130803) (lf 8781478923887937257494) (lf 16712130803) (lf 16712130803))) (node (node (lf 5838921751) (lf 1008918479804039244) (lf 5838921751) (lf 5838921751)) (node (lf 1116998273120780468) (lf 9150485875051465343020) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 999920077649821850) (lf 882802294390292528) (lf 999920077649821850) (lf 999920077649821850)) (node (lf 3514795) (lf 9076843016143592292400) (lf 3514795) (lf 3514795))) (node (node (lf 88859811120685952352403462) (lf 7896017197248293535772) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12953526449) (lf 7822284277342989189172) (lf 12953526449) (lf 12953526449)) (node (lf 15638241477) (lf 1062939681140604964) (lf 15638241477) (lf 15638241477)) (lf 3162439))) (node (node (node (lf 7158066364012550996100) (lf 100066497314846) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 131404458746023) (lf 900825483422728222) (lf 131404458746023) (lf 131404458746023)) (node (lf 112713566560397) (lf 1008916274136858696) (lf 112713566560397) (lf 112713566560397)) (node (lf 893033) (lf 6789194530728616263694) (lf 893033) (lf 893033))) (node (node (lf 918828892453707908) (lf 1008913530995081268) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 65424767508503) (lf 954873077803057192) (lf 65424767508503) (lf 65424767508503)) (node (lf 65426780905495) (lf 675618017685717006) (lf 65426780905495) (lf 65426780905495)) (node (lf 8121147497) (lf 6789194542823244169252) (lf 8121147497) (lf 8121147497))) (node (node (lf 237595) (lf 1008922871206674499) (lf 237595) (lf 237595)) (node (lf 1564851) (lf 9298167914032467279916) (lf 1564851) (lf 1564851)) (node (lf 14832804045) (lf 1044943975603830854) (lf 14832804045) (lf 14832804045)) (node (lf 3440925) (lf 9076689904751377694788) (lf 3440925) (lf 3440925))) (node (node (lf 57728185999397) (lf 7896107269240841109532) (lf 57728185999397) (lf 57728185999397)) (node (lf 117111747322053) (lf 9150539922645040398388) (lf 117111747322053) (lf 117111747322053)) (node (lf 6912794663) (lf 1071953477465129008) (lf 6912794663) (lf 6912794663)) (lf 3539279))) (node (node (node (lf 13221798021) (lf 136347495456798) (lf 13221798021) (lf 13221798021)) (node (lf 3288703017) (lf 1008918473160097822) (lf 3288703017) (lf 3288703017)) (node (lf 61028331806735) (lf 9298122895628379537484) (lf 61028331806735) (lf 61028331806735)) (node (lf 1108019665060905138) (lf 9076734911060837531662) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 5436219405) (lf 900825483422752832) (lf 5436219405) (lf 5436219405)) (node (lf 100617327796375) (lf 1117009263874179112) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798001593970114710) (lf 747682760227078164) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1121531563521933496) (lf 8781587017975575740452) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10551960982613777399830) (lf 85764591566876) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8389107757) (lf 9297978763947629002798) (lf 8389107757) (lf 8389107757)) (node (lf 1843297) (lf 747675612596191246) (lf 1843297) (lf 1843297)) (lf 3326247)) (node (node (lf 59926403964941) (lf 9298275991627431346204) (lf 59926403964941) (lf 59926403964941)) (node (lf 127008023060679) (lf 900819986267308086) (lf 127008023060679) (lf 127008023060679)) (node (lf 108807751456828358694338600) (lf 1044949471886901328) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3318163))) (node (node (node (lf 13356032135) (lf 878297596391964716) (lf 13356032135) (lf 13356032135)) (node (lf 12148170899) (lf 1135030259721961502) (lf 12148170899) (lf 12148170899)) (node (lf 5436448841) (lf 9298167936022699835476) (lf 5436448841) (lf 5436448841)) (node (lf 136905641205973) (lf 9002947938064399990804) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 5704491029) (lf 1135014321366990912) (lf 5704491029) (lf 5704491029)) (node (lf 4362543159) (lf 9297969755648862617644) (lf 4362543159) (lf 4362543159)) (node (lf 761939) (lf 792723704772952100) (lf 761939) (lf 761939)) (node (lf 135255903944894) (lf 8560172046994641551398) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 29140078370853) (lf 6420241642551826022428) (lf 29140078370853) (lf 29140078370853)) (node (lf 4228309039) (lf 1135002771931119662) (lf 4228309039) (lf 4228309039)) (node (lf 1892515) (lf 1098959682066612244) (lf 1892515) (lf 1892515)) (lf 3359031)) (node (node (lf 130304007577765) (lf 963864884028997662) (lf 130304007577765) (lf 130304007577765)) (node (lf 128106595147973) (lf 9150539923744552026166) (lf 128106595147973) (lf 128106595147973)) (node (lf 8389501005) (lf 8559964867118130970636) (lf 8389501005) (lf 8389501005)) (lf 3342711)))) (node (node (node (node (lf 1204357) (lf 85767142006812) (lf 1204357) (lf 1204357)) (node (lf 91277957943850287122169870) (lf 1008905279020367902) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 13758980235) (lf 1135012667535769664) (lf 13758980235) (lf 13758980235)) (node (lf 16040911023) (lf 6789077437138304417806) (lf 16040911023) (lf 16040911023))) (node (node (lf 42334217805837) (lf 963865983540813870) (lf 42334217805837) (lf 42334217805837)) (node (lf 134702591025301) (lf 918834384642424872) (lf 134702591025301) (lf 134702591025301)) (node (lf 12544308438262509879364) (lf 134150821576820) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16712130743) (lf 8560172038198548529174) (lf 16712130743) (lf 16712130743))) (node (node (lf 100065692762246) (lf 116553870327875) (lf 100065692762246) (lf 100065692762246)) (node (lf 516157) (lf 9150503889449974857772) (lf 516157) (lf 516157)) (node (lf 8389402717) (lf 1062946279485440048) (lf 8389402717) (lf 8389402717)) (node (lf 3440913) (lf 8560172056890246201400) (lf 3440913) (lf 3440913))) (node (node (lf 1035927981531652258) (lf 7896026204447548293148) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 614467) (lf 9150485879449511854132) (lf 614467) (lf 614467)) (node (lf 15906676901) (lf 828753600028540966) (lf 15906676901) (lf 15906676901)) (lf 3408201))) (node (node (node (lf 4630618117) (lf 105557613084702) (lf 4630618117) (lf 4630618117)) (node (lf 8781442908838841073806) (lf 963875879145439262) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 130306155323533) (lf 9298113886230101524552) (lf 130306155323533) (lf 130306155323533)) (node (lf 892977) (lf 8707655914397899292686) (lf 892977) (lf 892977))) (node (node (lf 5301854223) (lf 864791188510081078) (lf 5301854223) (lf 5301854223)) (node (lf 93696104730989123407855638) (lf 112155421147176) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12618104419007622332438) (lf 828747553117241358) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8121131065) (lf 8560081973902582349860) (lf 8121131065) (lf 8121131065))) (node (node (lf 1269899) (lf 1117010363385823299) (lf 1269899) (lf 1269899)) (node (lf 1466523) (lf 810743595673223214) (lf 1466523) (lf 1466523)) (node (lf 14832738461) (lf 1062963871671484496) (lf 14832738461) (lf 14832738461)) (node (lf 3408159) (lf 8781713142954398154832) (lf 3408159) (lf 3408159))) (node (node (lf 1400875) (lf 918820091125661724) (lf 1400875) (lf 1400875)) (node (lf 117111747289221) (lf 9150593965840568942644) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638257831) (lf 936849886690279480) (lf 15638257831) (lf 15638257831)) (lf 3473749))) (node (node (node (lf 2617434119) (lf 94568939094056) (lf 2617434119) (lf 2617434119)) (node (lf 4362477609) (lf 117653516173342) (lf 4362477609) (lf 4362477609)) (node (lf 100948774286038799349235726) (lf 963886874261880910) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 66528305913909) (lf 7674584206371291693076) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 149538950479886) (lf 107215269249088) (lf 149538950479886) (lf 149538950479886)) (node (lf 135802505322663) (lf 1135024762163740712) (lf 135802505322663) (lf 135802505322663)) (node (lf 16711950551) (lf 1044920335634071572) (lf 16711950551) (lf 16711950551)) (node (lf 114852565098911132447113276) (lf 9003056033251550101540) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1573020) (lf 900805692213149724) (lf 1573020) (lf 1573020)) (node (lf 12953559197) (lf 9150449847353957941294) (lf 12953559197) (lf 12953559197)) (node (lf 1843421) (lf 1044913188003184654) (lf 1843421) (lf 1843421)) (lf 3375405)) (node (node (lf 59926403915789) (lf 5234819102) (lf 59926403915789) (lf 59926403915789)) (node (lf 1035937878814244998) (lf 9150485880549023481910) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 136355080093924) (lf 1062977064535949416) (lf 136355080093924) (lf 136355080093924)) (lf 3473761))) (node (node (node (lf 109960357789828) (lf 900814488306475052) (lf 109960357789828) (lf 109960357789828)) (node (lf 8929043885775664726162) (lf 963864884028997672) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 6510223433) (lf 9298276023513268551766) (lf 6510223433) (lf 6510223433)) (node (lf 139104664330421) (lf 8560027923010472411158) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 99516339626117) (lf 109964249645128) (lf 99516339626117) (lf 99516339626117)) (node (lf 4362543157) (lf 8264961094718503436332) (lf 4362543157) (lf 4362543157)) (node (lf 680011) (lf 936838892849070116) (lf 680011) (lf 680011)) (node (lf 1024097) (lf 7674674293757002055728) (lf 1024097) (lf 1024097))) (node (node (lf 99517413499013) (lf 7379472334386467536924) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953575599) (lf 9150548926545760272430) (lf 12953575599) (lf 12953575599)) (node (lf 1990851) (lf 828744803935518742) (lf 1990851) (lf 1990851)) (lf 3359035)) (node (node (lf 103915460010125) (lf 810743593928343582) (lf 103915460010125) (lf 103915460010125)) (node (lf 15638012103) (lf 9298122883533751631926) (lf 15638012103) (lf 15638012103)) (node (lf 139104127639757) (lf 8560027917512914272268) (lf 139104127639757) (lf 139104127639757)) (lf 3416479)))) (node (node (node (node (lf 1204359) (lf 1116978477548462108) (lf 1204359) (lf 1204359)) (node (lf 131403519221931) (lf 900819985864507422) (lf 131403519221931) (lf 131403519221931)) (node (lf 44535388872717) (lf 9150593972437638709312) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449976913) (lf 6493992582353198022670) (lf 7449976913) (lf 7449976913))) (node (node (lf 112710479093893) (lf 1135014320159031342) (lf 112710479093893) (lf 112710479093893)) (node (lf 9002857885867424759956) (lf 1116992771199516712) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 117112149942421) (lf 747682759690207244) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577781975) (lf 8707908120375079010326) (lf 16577781975) (lf 16577781975))) (node (node (lf 117659959222406) (lf 117660831105102) (lf 117659959222406) (lf 117659959222406)) (node (lf 516139) (lf 1116987273641574444) (lf 516139) (lf 516139)) (node (lf 6241820701) (lf 1044936279022436408) (lf 6241820701) (lf 6241820701)) (node (lf 3375385) (lf 8707800052675719594040) (lf 3375385) (lf 3375385))) (node (node (lf 26940786663461) (lf 7527136358968959959068) (lf 26940786663461) (lf 26940786663461)) (node (lf 1663171) (lf 9298077846437966217268) (lf 1663171) (lf 1663171)) (node (lf 9003074085041038983332) (lf 1071947979906990118) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3375437))) (node (node (node (lf 10000343173) (lf 112161125400606) (lf 10000343173) (lf 10000343173)) (node (lf 1450033) (lf 109956397858846) (lf 1450033) (lf 1450033)) (node (lf 8707854109071898132676) (lf 9298276015816687157320) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7047094321) (lf 8560117990604973473806) (lf 7047094321) (lf 7047094321))) (node (node (lf 9597698182) (lf 963870386754863158) (lf 9597698182) (lf 9597698182)) (node (lf 101717107957927) (lf 1117004865827602472) (lf 101717107957927) (lf 101717107957927)) (node (lf 14430134423) (lf 936833944174329870) (lf 14430134423) (lf 14430134423)) (node (lf 136905775554745) (lf 8560118002699601379364) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10478164998020038606868) (lf 1117015863829921888) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4362575925) (lf 9297969756748374245422) (lf 4362575925) (lf 4362575925)) (node (lf 6510338127) (lf 828739306377379852) (lf 6510338127) (lf 6510338127)) (lf 3522847)) (node (node (lf 11745468587) (lf 963856087936253980) (lf 11745468587) (lf 11745468587)) (node (lf 8412670170696942895236) (lf 7527136373262611120182) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16577781959) (lf 1098979473275912248) (lf 16577781959) (lf 16577781959)) (lf 3424599))) (node (node (node (lf 10134560903) (lf 105564055535656) (lf 10134560903) (lf 10134560903)) (node (lf 105564995961004) (lf 963886874261880862) (lf 105564995961004) (lf 105564995961004)) (node (lf 53331750412365) (lf 1117010363385823310) (lf 53331750412365) (lf 53331750412365)) (node (lf 136905641320661) (lf 8560081965106489327636) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 12013707411) (lf 963875879145463872) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651925142) (lf 783720898397323308) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16711852233) (lf 792718756635082774) (lf 16711852233) (lf 16711852233)) (node (lf 139104597278908) (lf 8560081975002093977638) (lf 139104597278908) (lf 139104597278908))) (node (node (lf 303139) (lf 1134992876326076444) (lf 303139) (lf 303139)) (node (lf 16980091061) (lf 9298059828740921819182) (lf 16980091061) (lf 16980091061)) (node (lf 1892581) (lf 747678911131074580) (lf 1892581) (lf 1892581)) (lf 3506477)) (node (node (lf 97318390292645) (lf 136347495235614) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535120453701) (lf 8265060179407863906358) (lf 44535120453701) (lf 44535120453701)) (node (lf 136355080077512) (lf 1108015259832991852) (lf 136355080077512) (lf 136355080077512)) (lf 3178857))) (node (node (node (lf 9597722763) (lf 107213927071788) (lf 9597722763) (lf 9597722763)) (node (lf 64324987297813) (lf 864786790262095912) (lf 64324987297813) (lf 64324987297813)) (node (lf 14027423944) (lf 85222084378644) (lf 14027423944) (lf 14027423944)) (node (lf 9150688575524852891828) (lf 7674638250666331865110) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 810733704834072708) (lf 1117002671837872200) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 8120705081) (lf 7527136367765052981292) (lf 8120705081) (lf 8120705081)) (node (lf 1810635) (lf 792724804284579878) (lf 1810635) (lf 1810635)) (node (lf 991297) (lf 8560172052492199690288) (lf 991297) (lf 991297))) (node (node (lf 1026915284114751620) (lf 8264916049926136627228) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1564847) (lf 9298276001523035996206) (lf 1564847) (lf 1564847)) (node (lf 7852597349) (lf 1044917586049695766) (lf 7852597349) (lf 7852597349)) (lf 3408193)) (node (node (lf 8707709976289488486564) (lf 954858784151683102) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912455598217) (lf 7527172407557188288576) (lf 114912455598217) (lf 114912455598217)) (node (lf 139104127590573) (lf 7305703363693911605260) (lf 139104127590573) (lf 139104127590573)) (lf 3383707)))) (node (node (node (node (lf 1335435) (lf 94568939094046) (lf 1335435) (lf 1335435)) (node (lf 131404458762415) (lf 963870381587218462) (lf 131404458762415) (lf 131404458762415)) (node (lf 100344237589254090412032012) (lf 9150503904843137646664) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7449944113) (lf 8781388847497343172622) (lf 7449944113) (lf 7449944113))) (node (node (lf 918820095354028164) (lf 900818892459933748) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1499191) (lf 963875879145439272) (lf 1499191) (lf 1499191)) (node (lf 121510330671253) (lf 936833944040112140) (lf 121510330671253) (lf 121510330671253)) (node (lf 2039929) (lf 7674593222366639472676) (lf 2039929) (lf 2039929))) (node (node (lf 18790662164) (lf 138546787237955) (lf 18790662164) (lf 18790662164)) (node (lf 1564861) (lf 8265105209906579554348) (lf 1564861) (lf 1564861)) (node (lf 15101305045) (lf 936856485035114564) (lf 15101305045) (lf 15101305045)) (node (lf 3490073) (lf 9003056044246666379320) (lf 3490073) (lf 3490073))) (node (node (lf 57727649128487) (lf 9150449837458353291292) (lf 57727649128487) (lf 57727649128487)) (node (lf 97926681115943860034904130) (lf 1116991671688085556) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7449927751) (lf 891809492369981488) (lf 7449927751) (lf 7449927751)) (lf 3539277))) (node (node (node (lf 11074117765) (lf 117658683621406) (lf 11074117765) (lf 11074117765)) (node (lf 4362477615) (lf 1135017065582231582) (lf 4362477615) (lf 4362477615)) (node (lf 8707854107422429315212) (lf 1117004865827618892) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16577896691) (lf 8560172033800502018062) (lf 16577896691) (lf 16577896691))) (node (node (lf 95667109314694) (lf 1008913531129298998) (lf 95667109314694) (lf 95667109314694)) (node (lf 105015777091735) (lf 123151745400872) (lf 105015777091735) (lf 105015777091735)) (node (lf 16577650839) (lf 1071941932995690510) (lf 16577650839) (lf 16577650839)) (node (lf 16712114409) (lf 8560172045895129923620) (lf 16712114409) (lf 16712114409))) (node (node (lf 14832345229) (lf 1135030264486920288) (lf 14832345229) (lf 14832345229)) (node (lf 4094074925) (lf 819750794927980590) (lf 4094074925) (lf 4094074925)) (node (lf 6375989279) (lf 1098955284020101132) (lf 6375989279) (lf 6375989279)) (lf 3309861)) (node (node (lf 15772016811) (lf 9150539909450900865052) (lf 15772016811) (lf 15772016811)) (node (lf 98531217821735768226848834) (lf 8265006136212335362102) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 8121032777) (lf 1044942874817134660) (lf 8121032777) (lf 8121032777)) (lf 3391835))) (node (node (node (lf 11208351879) (lf 136352529055784) (lf 11208351879) (lf 11208351879)) (node (lf 12886352044) (lf 1008923970718318622) (lf 12886352044) (lf 12886352044)) (node (lf 5436465225) (lf 1135043453861691470) (lf 5436465225) (lf 5436465225)) (node (lf 134706483601589) (lf 8560172037099036901396) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 7748434236364146507923) (lf 1116998268757762112) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1515577) (lf 7822230229749414133804) (lf 1515577) (lf 1515577)) (node (lf 136353804878024) (lf 936833944711200790) (lf 136353804878024) (lf 136353804878024)) (node (lf 16510730462) (lf 8560118003799113007142) (lf 16510730462) (lf 16510730462))) (node (node (lf 1368227) (lf 85767141785628) (lf 1368227) (lf 1368227)) (node (lf 1564735) (lf 9298077843139431333934) (lf 1564735) (lf 1564735)) (node (lf 1876131) (lf 891794099207192596) (lf 1876131) (lf 1876131)) (lf 3522863)) (node (node (lf 130303739125925) (lf 864785690750451742) (lf 130303739125925) (lf 130303739125925)) (node (lf 12101532530700077023300) (lf 1008906378532208694) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 16040943819) (lf 6051198665889813790732) (lf 16040943819) (lf 16040943819)) (lf 3539313))) (node (node (node (lf 13624270987) (lf 1116987276527599660) (lf 13624270987) (lf 13624270987)) (node (lf 101716973740197) (lf 1116988373152940072) (lf 101716973740197) (lf 101716973740197)) (node (lf 16309199059) (lf 96767426232368) (lf 16309199059) (lf 16309199059)) (node (lf 66528440148023) (lf 9002803823975835500566) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 954862087519248516) (lf 954875276826345539) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 136902151184567) (lf 7527172396562072010796) (lf 136902151184567) (lf 136902151184567)) (node (lf 1826971) (lf 1044926383417786406) (lf 1826971) (lf 1826971)) (node (lf 3219847) (lf 8781587024572645507120) (lf 3219847) (lf 3219847))) (node (node (lf 30239724216359) (lf 9150368772665060474908) (lf 30239724216359) (lf 30239724216359)) (node (lf 12953575609) (lf 8264961099116549947444) (lf 12953575609) (lf 12953575609)) (node (lf 7852564549) (lf 792723703497883684) (lf 7852564549) (lf 7852564549)) (lf 3547567)) (node (node (lf 8707709976289488437388) (lf 1135002771930857502) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15638077641) (lf 9150485886046581620800) (lf 15638077641) (lf 15638077641)) (node (lf 1135037413930598572) (lf 8560117989505461846028) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 878296495806578716))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 900805692213452828) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 61026049777679) (lf 98961281417246) (lf 61026049777679) (lf 61026049777679)) (node (lf 1663051) (lf 9298077853035035983936) (lf 1663051) (lf 1663051)) (node (lf 7449960495) (lf 6051207674188580175886) (lf 7449960495) (lf 7449960495))) (node (node (lf 3020136461) (lf 864786790463569966) (lf 3020136461) (lf 3020136461)) (node (lf 103916265447573) (lf 1116991671687872552) (lf 103916265447573) (lf 103916265447573)) (node (lf 46734814781461) (lf 127553751810152) (lf 46734814781461) (lf 46734814781461)) (node (lf 136905775538359) (lf 9002839852772854530070) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 47832447049751) (lf 1117004865827602499) (lf 47832447049751) (lf 47832447049751)) (node (lf 136351858475188) (lf 9298059827641410191404) (lf 136351858475188) (lf 136351858475188)) (node (lf 1810525) (lf 891809493645049904) (lf 1810525) (lf 1810525)) (node (lf 3547567) (lf 9003074054247129382960) (lf 3547567) (lf 3547567))) (node (node (lf 100617059360903) (lf 9150395794262824747036) (lf 100617059360903) (lf 100617059360903)) (node (lf 869299194305118384) (lf 9150449850652492824628) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15638241445) (lf 1071946880395362340) (lf 15638241445) (lf 15638241445)) (lf 3211591))) (node (node (node (lf 1089541) (lf 100060054863902) (lf 1089541) (lf 1089541)) (node (lf 131403384938639) (lf 918839882200645662) (lf 131403384938639) (lf 131403384938639)) (node (lf 130305886871693) (lf 1117002666804363336) (lf 130305886871693) (lf 130305886871693)) (node (lf 7315726417) (lf 7305703364793423233038) (lf 7315726417) (lf 7315726417))) (node (node (lf 1171471) (lf 1116991671687995444) (lf 1171471) (lf 1171471)) (node (lf 65424633159703) (lf 963880277192015912) (lf 65424633159703) (lf 65424633159703)) (node (lf 12618104422856248672326) (lf 738675560569667598) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 8121147449) (lf 7231916400593078714404) (lf 8121147449) (lf 8121147449))) (node (node (lf 253979) (lf 1117009263874179139) (lf 253979) (lf 253979)) (node (lf 1564843) (lf 9298276000423524368428) (lf 1564843) (lf 1564843)) (node (lf 16980353237) (lf 1062958374113345606) (lf 16980353237) (lf 16980353237)) (node (lf 3473693) (lf 8560226107782356140102) (lf 3473693) (lf 3473693))) (node (node (lf 57728186064937) (lf 8265042150715703230492) (lf 57728186064937) (lf 57728186064937)) (node (lf 125907840344261) (lf 9298113875234985246772) (lf 125907840344261) (lf 125907840344261)) (node (lf 16040927463) (lf 1098975075229401136) (lf 16040927463) (lf 16040927463)) (lf 3375445))) (node (node (node (lf 1105927) (lf 138549404860446) (lf 1105927) (lf 1105927)) (node (lf 4362477613) (lf 1117004865827602462) (lf 4362477613) (lf 4362477613)) (node (lf 43435743043599) (lf 9150593979034708475980) (lf 43435743043599) (lf 43435743043599)) (node (lf 2007157) (lf 6493929535256949604372) (lf 2007157) (lf 2007157))) (node (node (lf 149536802717708) (lf 918839888039215168) (lf 149536802717708) (lf 149536802717708)) (node (lf 135801968418983) (lf 1135023662652096552) (lf 135801968418983) (lf 135801968418983)) (node (lf 15101255893) (lf 792718756500865044) (lf 15101255893) (lf 15101255893)) (node (lf 1024123) (lf 9002947946860493013028) (lf 1024123) (lf 1024123))) (node (node (lf 10551960982613777399822) (lf 774704900767727644) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8389107741) (lf 7379562416274619760686) (lf 8389107741) (lf 8389107741)) (node (lf 6510321745) (lf 792711608869978126) (lf 6510321745) (lf 6510321745)) (lf 3424553)) (node (node (lf 26941055082509) (lf 95660598951966) (lf 26941055082509) (lf 26941055082509)) (node (lf 127007083520135) (lf 7822320307239519846454) (lf 127007083520135) (lf 127007083520135)) (node (lf 136904835915977) (lf 1062963870396416080) (lf 136904835915977) (lf 136904835915977)) (lf 3375457))) (node (node (node (lf 7305658333200028598407) (lf 810742501865848876) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 16308936883) (lf 1135043453861691422) (lf 16308936883) (lf 16308936883)) (node (lf 6510223437) (lf 9298276022413756923988) (lf 6510223437) (lf 6510223437)) (node (lf 136905641074869) (lf 6493992586751244533782) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 5704687637) (lf 918844280247222339) (lf 5704687637) (lf 5704687637)) (node (lf 3825655849) (lf 7084369473998944649260) (lf 3825655849) (lf 3825655849)) (node (lf 761931) (lf 828752501791981604) (lf 761931) (lf 761931)) (node (lf 1024121) (lf 8560226090190170095654) (lf 1024121) (lf 1024121))) (node (node (lf 88255274378863047984037892) (lf 6641602571436743295004) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4228309023) (lf 8265096203806836424750) (lf 4228309023) (lf 4228309023)) (node (lf 1990891) (lf 738672811387944982) (lf 1990891) (lf 1990891)) (lf 3424567)) (node (node (lf 103915728511117) (lf 1008900880973791262) (lf 103915728511117) (lf 103915728511117)) (node (lf 110514274869385) (lf 9298113876334496874550) (lf 110514274869385) (lf 110514274869385)) (node (lf 8389500973) (lf 6125057699778824273932) (lf 8389500973) (lf 8389500973)) (lf 3449251)))) (node (node (node (node (lf 1335429) (lf 954848888547205148) (lf 1335429) (lf 1335429)) (node (lf 91277957943850287122137102) (lf 1116991671687872542) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1053954476615417994) (lf 9150539929242110165056) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 131407344877742) (lf 7674521152677973508110) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 95118293049483) (lf 1008913530592428078) (lf 95118293049483) (lf 95118293049483)) (node (lf 134702322458773) (lf 100060793061416) (lf 134702322458773) (lf 134702322458773)) (node (lf 12544200348022960848916) (lf 135250333204598) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 136905775308983) (lf 7674737329858134196246) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 117657878806662) (lf 116561319460942) (lf 117657878806662) (lf 117657878806662)) (node (lf 499763) (lf 9298077842039919706156) (lf 499763) (lf 499763)) (node (lf 6510321693) (lf 1071953478740197424) (lf 6510321693) (lf 6510321693)) (node (lf 3457297) (lf 7674737348549831868472) (lf 3457297) (lf 3457297))) (node (node (lf 1035923583015338118) (lf 9150404801462079504412) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 680003) (lf 9298059832039456702516) (lf 680003) (lf 680003)) (node (lf 16443547845) (lf 936839991085629478) (lf 16443547845) (lf 16443547845)) (lf 3424585))) (node (node (node (lf 4630683653) (lf 109962102112286) (lf 4630683653) (lf 4630683653)) (node (lf 8781505959783715651726) (lf 1116998268757737502) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 130306960629957) (lf 9150548940839411433544) (lf 130306960629957) (lf 130306960629957)) (node (lf 7315529777) (lf 8781442890692871716878) (lf 7315529777) (lf 7315529777))) (node (node (lf 5301985295) (lf 918834390481076278) (lf 5301985295) (lf 5301985295)) (node (lf 93696104703966975552176150) (lf 954875276826345512) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 103367511432038389123694614) (lf 882790748645785614) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8121032761) (lf 8781442902787499622436) (lf 8121032761) (lf 8121032761))) (node (node (lf 1286173) (lf 1135024764781297750) (lf 1286173) (lf 1286173)) (node (lf 1400987) (lf 7822230230848925761582) (lf 1400987) (lf 1400987)) (node (lf 16980353181) (lf 1071971070926241872) (lf 16980353181) (lf 16980353181)) (node (lf 3440927) (lf 9076861048134287851600) (lf 3440927) (lf 3440927))) (node (node (lf 3154485291) (lf 7896125283639350624284) (lf 3154485291) (lf 3154485291)) (node (lf 8412670172896167502018) (lf 9298167918430513791028) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16577847527) (lf 1044936277747367992) (lf 16577847527) (lf 16577847527)) (lf 3539285))) (node (node (node (lf 4764917767) (lf 107214061027368) (lf 4764917767) (lf 4764917767)) (node (lf 401449) (lf 123151745400862) (lf 401449) (lf 401449)) (node (lf 100949364581849158054887438) (lf 1117009263874179150) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 68727329169461) (lf 8560027921910960783380) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 149538950479884) (lf 954868685058244672) (lf 149538950479884) (lf 149538950479884)) (node (lf 135801968320663) (lf 1117015860944044072) (lf 135801968320663) (lf 135801968320663)) (node (lf 16711868617) (lf 738675561106538518) (lf 16711868617) (lf 16711868617)) (node (lf 139104664527037) (lf 6789194543922755797030) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1835164) (lf 918820090991067164) (lf 1835164) (lf 1835164)) (node (lf 16980123837) (lf 900815588220796974) (lf 16980123837) (lf 16980123837)) (node (lf 1843409) (lf 1062927586512699406) (lf 1843409) (lf 1843409)) (lf 3391789)) (node (node (lf 90673421184014633310388236) (lf 116553870016542) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 8486466154191170060422) (lf 9298059833138968330294) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 128108541542600) (lf 1071984263790706792) (lf 128108541542600) (lf 128108541542600)) (lf 3490145))) (node (node (node (lf 13422895238) (lf 918828892922937388) (lf 13422895238) (lf 13422895238)) (node (lf 1482805) (lf 1008900880973791272) (lf 1482805) (lf 1482805)) (node (lf 663625) (lf 9298276029010826690656) (lf 663625) (lf 663625)) (node (lf 9298276040563618513108) (lf 6494001593950499291158) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 117108525670533) (lf 954873083104755784) (lf 117108525670533) (lf 117108525670533)) (node (lf 3825639465) (lf 9150404810258172526636) (lf 3825639465) (lf 3825639465)) (node (lf 104576584825608356753915930) (lf 936838890701586468) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1024065) (lf 8560118009296671146032) (lf 1024065) (lf 1024065))) (node (node (lf 125906229502117) (lf 7527046286976412385308) (lf 125906229502117) (lf 125906229502117)) (node (lf 1581247) (lf 9298122879135705120814) (lf 1581247) (lf 1581247)) (node (lf 1990819) (lf 882787999464062998) (lf 1990819) (lf 1990819)) (lf 3391803)) (node (node (lf 130304812884133) (lf 864786790262095902) (lf 130304812884133) (lf 130304812884133)) (node (lf 13490512009) (lf 9150593966940080570422) (lf 13490512009) (lf 13490512009)) (node (lf 139104127639725) (lf 8781388846397831544844) (lf 139104127639725) (lf 139104127639725)) (lf 3441021)))) (node (node (node (node (lf 1335431) (lf 1134996726765027356) (lf 1335431) (lf 1335431)) (node (lf 105015240155303) (lf 918834384642424862) (lf 105015240155303) (lf 105015240155303)) (node (lf 59928820162573) (lf 9298167925027583557696) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449976881) (lf 6789140487533087719438) (lf 7449976881) (lf 7449976881))) (node (node (lf 112711552835717) (lf 819754099167117364) (lf 112711552835717) (lf 112711552835717)) (node (lf 9002839869819446395028) (lf 1135007169977434152) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16443416773) (lf 792718755963994124) (lf 16443416773) (lf 16443416773)) (node (lf 16577781943) (lf 9003056025554968707094) (lf 16577781943) (lf 16577781943))) (node (node (lf 963870385950048390) (lf 123151745400899) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1007679) (lf 1135001672419491884) (lf 1007679) (lf 1007679)) (node (lf 8389369933) (lf 1098979474550980664) (lf 8389369933) (lf 8389369933)) (node (lf 3408153) (lf 8781587028970692018232) (lf 3408153) (lf 3408153))) (node (node (lf 31338833174565) (lf 864776895597117468) (lf 31338833174565) (lf 31338833174565)) (node (lf 1728707) (lf 954862082686828596) (lf 1728707) (lf 1728707)) (node (lf 1892455) (lf 1098969577671262246) (lf 1892455) (lf 1892455)) (lf 3391821))) (node (node (node (lf 11074084997) (lf 5235040286) (lf 11074084997) (lf 11074084997)) (node (lf 3288719405) (lf 954873077803057182) (lf 3288719405) (lf 3288719405)) (node (lf 8117504253868195217548) (lf 954875276826361932) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 663601) (lf 8707691943194918322190) (lf 663601) (lf 663601))) (node (node (lf 95667109314694) (lf 963870381587324982) (lf 95667109314694) (lf 95667109314694)) (node (lf 101717107957911) (lf 1135019264605519912) (lf 101717107957911) (lf 101717107957911)) (node (lf 14967038151) (lf 936826796073680910) (lf 14967038151) (lf 14967038151)) (node (lf 16712130793) (lf 8707691955289546227748) (lf 16712130793) (lf 16712130793))) (node (node (lf 10478164998020038606860) (lf 1117015860944044099) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4362575917) (lf 7084369475098456277038) (lf 4362575917) (lf 4362575917)) (node (lf 6510338079) (lf 936825697434468364) (lf 6510338079) (lf 6510338079)) (lf 3178789)) (node (node (lf 11611234443) (lf 1116978477548552220) (lf 11611234443) (lf 11611234443)) (node (lf 8412670172895966150788) (lf 864791189248278582) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16577781927) (lf 1107986672530669624) (lf 16577781927) (lf 16577781927)) (lf 3473751))) (node (node (node (lf 11208302727) (lf 107215269134376) (lf 11208302727) (lf 11208302727)) (node (lf 11879694508) (lf 1008922871206674462) (lf 11879694508) (lf 11879694508)) (node (lf 5436465229) (lf 1135024762163740750) (lf 5436465229) (lf 5436465229)) (node (lf 136905641320629) (lf 9002839851673342902292) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 14161191059) (lf 1008911880586788928) (lf 14161191059) (lf 14161191059)) (node (lf 9076626847213796245654) (lf 7895990184446622285868) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16711950537) (lf 792716006044074006) (lf 16711950537) (lf 16711950537)) (node (lf 139104060407996) (lf 9002803832771928522790) (lf 139104060407996) (lf 139104060407996))) (node (node (lf 319523) (lf 810733698323644444) (lf 319523) (lf 319523)) (node (lf 12684992669) (lf 7822338317239982850094) (lf 12684992669) (lf 12684992669)) (node (lf 1925349) (lf 792714907404861460) (lf 1925349) (lf 1925349)) (lf 3359023)) (node (node (lf 97318390292621) (lf 138546786926622) (lf 97318390292621) (lf 97318390292621)) (node (lf 57729259987013) (lf 9150503894947532996662) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040960235) (lf 6051171644292049518604) (lf 16040960235) (lf 16040960235)) (lf 3211625))) (node (node (node (lf 11476770955) (lf 963864884029186092) (lf 11476770955) (lf 11476770955)) (node (lf 93089501971846011145191444) (lf 954858784151683112) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 15034097868) (lf 85222218596374) (lf 15034097868) (lf 15034097868)) (node (lf 9298262528114529304756) (lf 8560081966206000955414) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 954848892909928580) (lf 1135017065582231619) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 8120639529) (lf 864785691690139692) (lf 8120639529) (lf 8120639529)) (node (lf 1810587) (lf 828753601303609382) (lf 1810587) (lf 1810587)) (node (lf 8120967233) (lf 8560181059691454447664) (lf 8120967233) (lf 8120967233))) (node (node (lf 1026919682161262724) (lf 9150359765465805717532) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1581121) (lf 7084369478396991160372) (lf 1581121) (lf 1581121)) (node (lf 7047258181) (lf 1062931984559210518) (lf 7047258181) (lf 7047258181)) (lf 3440961)) (node (node (lf 8707655931444491223180) (lf 963865983540641822) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15638012101) (lf 900825483825446976) (lf 15638012101) (lf 15638012101)) (node (lf 130307497500845) (lf 7674638245168773726220) (lf 130307497500845) (lf 130307497500845)) (lf 85766403506204)))) (node (node (node (node (lf 1597579) (lf 107213926793246) (lf 1597579) (lf 1597579)) (node (lf 131403519221903) (lf 1008906378532012062) (lf 131403519221903) (lf 131403519221903)) (node (lf 100344827939109294114947084) (lf 9298077857433082495048) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 909393) (lf 6494001589552452780046) (lf 909393) (lf 909393))) (node (node (lf 918828891447050372) (lf 98961281540148) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 31339772796967) (lf 1008911876090232872) (lf 31339772796967) (lf 31339772796967)) (node (lf 134704470204565) (lf 1062934733606715404) (lf 134704470204565) (lf 134704470204565)) (node (lf 8121147509) (lf 8560036937906308562980) (lf 8121147509) (lf 8121147509))) (node (node (lf 153935386165268) (lf 138551552344142) (lf 153935386165268) (lf 153935386165268)) (node (lf 1548467) (lf 9150548925446248644652) (lf 1548467) (lf 1548467)) (node (lf 15101305037) (lf 1062957274601717828) (lf 15101305037) (lf 15101305037)) (node (lf 3522841) (lf 8781713129760258621496) (lf 3522841) (lf 3522841))) (node (node (lf 57728185999399) (lf 7527172387765978988572) (lf 57728185999399) (lf 57728185999399)) (node (lf 97926681079912863791333380) (lf 1135006070466002996) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449927719) (lf 936845488643768368) (lf 7449927719) (lf 7449927719)) (lf 3359055))) (node (node (node (lf 13221601413) (lf 117653516083230) (lf 13221601413) (lf 13221601413)) (node (lf 4362477615) (lf 112155421147166) (lf 4362477615) (lf 4362477615)) (node (lf 8707854109071898083468) (lf 1135019264605536332) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16443662515) (lf 7674737325460087685134) (lf 16443662515) (lf 16443662515))) (node (node (lf 3288457229) (lf 1116992774085738550) (lf 3288457229) (lf 3288457229)) (node (lf 135802505339063) (lf 136347495546920) (lf 135802505339063) (lf 135802505339063)) (node (lf 135804116164807) (lf 1107970730014720014) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905641238713) (lf 7674737337554715590692) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 8117414155484147122316) (lf 1135043456478969976) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4094074909) (lf 7896026214343152943150) (lf 4094074909) (lf 4094074909)) (node (lf 15101321431) (lf 666610819303374862) (lf 15101321431) (lf 15101321431)) (lf 3162407)) (node (node (lf 8633859947400709554314) (lf 9298113862040845713436) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 98531217785703672605851654) (lf 9150449851752004452406) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8121032745) (lf 1062957273326649412) (lf 8121032745) (lf 8121032745)) (lf 3440987))) (node (node (node (lf 13355835527) (lf 138549404860456) (lf 13355835527) (lf 13355835527)) (node (lf 1466419) (lf 1117010363385823262) (lf 1466419) (lf 1466419)) (node (lf 6510223439) (lf 9150548947436481200212) (lf 6510223439) (lf 6510223439)) (node (lf 139104933028069) (lf 7674737328758622568468) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1220629) (lf 1116999922857476160) (lf 1220629) (lf 1220629)) (node (lf 35737953558581) (lf 7896017206044386557996) (lf 35737953558581) (lf 35737953558581)) (node (lf 136354475983048) (lf 1044920335768289302) (lf 136354475983048) (lf 136354475983048)) (node (lf 16510730430) (lf 8707691956389057855526) (lf 16510730430) (lf 16510730430))) (node (node (lf 1400995) (lf 954848888546983964) (lf 1400995) (lf 1400995)) (node (lf 4362592311) (lf 963865983540903982) (lf 4362592311) (lf 4362592311)) (node (lf 1925351) (lf 936830095480979476) (lf 1925351) (lf 1925351)) (lf 3391797)) (node (node (lf 130303739125901) (lf 900814488306286622) (lf 130303739125901) (lf 130303739125901)) (node (lf 1477224663142154308) (lf 1116992771199713334) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 16040943787) (lf 6493920523659648335884) (lf 16040943787) (lf 16040943787)) (lf 3277173))) (node (node (node (lf 7453250302387237781643) (lf 1116987273641484332) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 134702591025331) (lf 819754091852234792) (lf 134702591025331) (lf 134702591025331)) (node (lf 16309215443) (lf 101165472743480) (lf 16309215443) (lf 16309215443)) (node (lf 13798705064518622167126) (lf 9076590800270807924758) (lf 13798705064518622167126) (lf 13798705064518622167126))) (node (node (lf 1237015) (lf 963882476215304227) (lf 1237015) (lf 1237015)) (node (lf 136902151184565) (lf 900814488709169196) (lf 136902151184565) (lf 136902151184565)) (node (lf 1728715) (lf 1062940781927301158) (lf 1728715) (lf 1728715)) (node (lf 3227907) (lf 8707908134668730171440) (lf 3227907) (lf 3227907))) (node (node (lf 30239321546759) (lf 7084360458003596869660) (lf 30239321546759) (lf 30239321546759)) (node (lf 12953575601) (lf 9150404814656219037748) (lf 12953575601) (lf 12953575601)) (node (lf 6778560549) (lf 828752500516913188) (lf 6778560549) (lf 6778560549)) (lf 3178821)) (node (node (lf 1433647) (lf 819754091852234782) (lf 1433647) (lf 1433647)) (node (lf 14027399305) (lf 9298059838636526469184) (lf 14027399305) (lf 14027399305)) (node (lf 1067481769849749676) (lf 8560226075896518934540) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 810737553593761820))))) (node (node (node (node (node (lf 1106053) (lf 918820090991370268) (lf 1106053) (lf 1106053)) (node (lf 91276186993368266130636814) (lf 954862082686615582) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 5302231115) (lf 963875879145553984) (lf 5302231115) (lf 5302231115)) (node (lf 7449731119) (lf 6124994650483552600078) (lf 7449731119) (lf 7449731119))) (node (node (lf 5167620109) (lf 918841538044854318) (lf 5167620109) (lf 5167620109)) (node (lf 101716973625493) (lf 1135006070465789992) (lf 101716973625493) (lf 101716973625493)) (node (lf 51132995510293) (lf 129752775065708) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712130791) (lf 7305793441184017317910) (lf 16712130791) (lf 16712130791))) (node (node (lf 118209782145171) (lf 1135019267223158860) (lf 118209782145171) (lf 118209782145171)) (node (lf 136352328261814) (lf 7896125292435443646508) (lf 136352328261814) (lf 136352328261814)) (node (lf 6510321749) (lf 936845489918836784) (lf 6510321749) (lf 6510321749)) (node (lf 3375377) (lf 7305793459875714990136) (lf 3375377) (lf 3375377))) (node (node (lf 127005875364007) (lf 9297969746852769595420) (lf 127005875364007) (lf 127005875364007)) (node (lf 565315) (lf 9298023803242437673012) (lf 565315) (lf 565315)) (node (lf 16443613413) (lf 1098968478159634468) (lf 16443613413) (lf 16443613413)) (lf 3293511))) (node (node (node (lf 1409392645) (lf 107214597963806) (lf 1409392645) (lf 1409392645)) (node (lf 7010555477762724118670) (lf 105558351282206) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 130306155323589) (lf 1135017065582280776) (lf 130306155323589) (lf 130306155323589)) (node (lf 7315726385) (lf 7674638246268285353998) (lf 7315726385) (lf 7315726385))) (node (node (lf 3154239499) (lf 1135006073083625524) (lf 3154239499) (lf 3154239499)) (node (lf 93694038668630720082395158) (lf 1117002666804314152) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 12617996332616565440534) (lf 747682759824424974) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 66528440295481) (lf 7305703376888051138596) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1286299) (lf 1135023662652096579) (lf 1286299) (lf 1286299)) (node (lf 1564827) (lf 7084360467899201519662) (lf 1564827) (lf 1564827)) (node (lf 14832803997) (lf 1071965573368102982) (lf 14832803997) (lf 14832803997)) (node (lf 3522845) (lf 8707908152260916215888) (lf 3522845) (lf 3522845))) (node (node (lf 10920940896786848227366) (lf 9150485866255372320796) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 112713432342661) (lf 9150548929844295155764) (lf 112713432342661) (lf 112713432342661)) (node (lf 16577798375) (lf 882806691161735224) (lf 16577798375) (lf 16577798375)) (lf 3391829))) (node (node (node (lf 2617368583) (lf 138546787147806) (lf 2617368583) (lf 2617368583)) (node (lf 4362477613) (lf 1135019264605519902) (lf 4362477613) (lf 4362477613)) (node (lf 61028197523471) (lf 9298167931624653324364) (lf 61028197523471) (lf 61028197523471)) (node (lf 68727597867093) (lf 7674521155976508391444) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 149538950201356) (lf 105564055650368) (lf 149538950201356) (lf 149538950201356)) (node (lf 135801968418967) (lf 1008923970718318632) (lf 135801968418967) (lf 135801968418967)) (node (lf 14430150857) (lf 828747553519894548) (lf 14430150857) (lf 14430150857)) (node (lf 2072701) (lf 9076734923155465437220) (lf 2072701) (lf 2072701))) (node (node (lf 86441664369572064459407374) (lf 810733698323562524) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953559221) (lf 864786791201767470) (lf 12953559221) (lf 12953559221)) (node (lf 1585320401457348688) (lf 828740405889007630) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3457321)) (node (node (lf 59926672416805) (lf 109955994943518) (lf 59926672416805) (lf 59926672416805)) (node (lf 1035945575462789314) (lf 7896107283534492270646) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 136904835899593) (lf 1071971069651173456) (lf 136904835899593) (lf 136904835899593)) (lf 3408225))) (node (node (node (lf 9195012228) (lf 878301994438541356) (lf 9195012228) (lf 9195012228)) (node (lf 12282388627) (lf 864785690750451752) (lf 12282388627) (lf 12282388627)) (node (lf 6510223437) (lf 9150593984532266614870) (lf 6510223437) (lf 6510223437)) (node (lf 139104664461525) (lf 6789140491931134230550) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 46732801187861) (lf 918844288233209928) (lf 46732801187861) (lf 46732801187861)) (node (lf 66524279136297) (lf 7379517379178834346028) (lf 66524279136297) (lf 66524279136297)) (node (lf 778315) (lf 882795697320525860) (lf 778315) (lf 778315)) (node (lf 8389599329) (lf 8707908129171172032550) (lf 8389599329) (lf 8389599329))) (node (node (lf 88255274414891845003001860) (lf 6715389547731715719196) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4228243487) (lf 9150539919346505515054) (lf 4228243487) (lf 4228243487)) (node (lf 1925315) (lf 747680010642702358) (lf 1925315) (lf 1925315)) (lf 3473719)) (node (node (lf 130304812916909) (lf 1116987273641295902) (lf 130304812916909) (lf 130304812916909)) (node (lf 14027399367) (lf 8265105215404137693238) (lf 14027399367) (lf 14027399367)) (node (lf 7315497005) (lf 6493992581253686394892) (lf 7315497005) (lf 7315497005)) (lf 3187075)))) (node (node (node (node (lf 1597573) (lf 963856087936163868) (lf 1597573) (lf 1597573)) (node (lf 97318524510375) (lf 1135006070465789982) (lf 97318524510375) (lf 97318524510375)) (node (lf 1679437) (lf 9150548936441364922432) (lf 1679437) (lf 1679437)) (node (lf 7449976937) (lf 8559964868217642598414) (lf 7449976937) (lf 7449976937))) (node (node (lf 112710479093899) (lf 1116988376039227438) (lf 112710479093899) (lf 112710479093899)) (node (lf 6936804533563976614036) (lf 954863182198259752) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12544308438262509879316) (lf 698136016963354636) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16577880279) (lf 8560181045397803286550) (lf 16577880279) (lf 16577880279))) (node (node (lf 117659959222418) (lf 117658683621454) (lf 117659959222418) (lf 117659959222418)) (node (lf 499755) (lf 963864884029276204) (lf 499755) (lf 499755)) (node (lf 6241820749) (lf 1098975076504469552) (lf 6241820749) (lf 6241820749)) (node (lf 3490065) (lf 8560181064089500958776) (lf 3490065) (lf 3490065))) (node (node (lf 1035927981061849222) (lf 9297978754052024352796) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1614019) (lf 7896125296833490157620) (lf 1614019) (lf 1614019)) (node (lf 16443547813) (lf 1044926382142717990) (lf 16443547813) (lf 16443547813)) (lf 3457353))) (node (node (node (lf 4630814725) (lf 109955995164702) (lf 4630814725) (lf 4630814725)) (node (lf 8781505959783715618958) (lf 1135012667535654942) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 121509793800333) (lf 9298122893429356281928) (lf 121509793800333) (lf 121509793800333)) (node (lf 860241) (lf 9076590795872761413646) (lf 860241) (lf 860241))) (node (node (lf 43433863667727) (lf 100060793167926) (lf 43433863667727) (lf 43433863667727)) (node (lf 93696104730989123407757334) (lf 963882476215304232) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14430134471) (lf 891797947900542990) (lf 14430134471) (lf 14430134471)) (node (lf 136905775554793) (lf 9002803831672416895012) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10478020865789331144716) (lf 1135024762163740739) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 855787295240175770) (lf 7896017207143898185774) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1826911) (lf 639588122027474956) (lf 1826911) (lf 1826911)) (node (lf 3473695) (lf 8781713156148537688168) (lf 3473695) (lf 3473695))) (node (node (lf 7181033515) (lf 9150503880653881835548) (lf 7181033515) (lf 7181033515)) (node (lf 7822338331541218279556) (lf 9298276004821570879540) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16040911047) (lf 1062950676256882744) (lf 16040911047) (lf 16040911047)) (lf 3359063))) (node (node (node (lf 4765048839) (lf 98966985670696) (lf 4765048839) (lf 4765048839)) (node (lf 532529) (lf 136347495546910) (lf 532529) (lf 532529)) (node (lf 100949364644900102929465358) (lf 1135023662652096590) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 112434676557187076642734132) (lf 6789194534027151147028) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 1543675923) (lf 954868679756505152) (lf 1543675923) (lf 1543675923)) (node (lf 7010591510958326464662) (lf 1135030259721961512) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101239497) (lf 747682760361295894) (lf 15101239497) (lf 15101239497)) (node (lf 139104597410012) (lf 7231916401692590342182) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 15033958556) (lf 963856087935860764) (lf 15033958556) (lf 15033958556)) (node (lf 12685058221) (lf 7822320302841473335342) (lf 12685058221) (lf 12685058221)) (node (lf 843843) (lf 1098956383531728910) (lf 843843) (lf 843843)) (lf 3440941)) (node (node (lf 90673421238059478307651596) (lf 117653515862046) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1035945575395639430) (lf 918834384776822838) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1117020816129425608) (lf 1071986462813962348) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3514795))) (node (node (node (lf 13422895236) (lf 918841537910636588) (lf 13422895236) (lf 13422895236)) (node (lf 31339638464533) (lf 1116987273641295912) (lf 31339638464533) (lf 31339638464533)) (node (lf 794705) (lf 85221547507724) (lf 794705) (lf 794705)) (node (lf 9298276040563618513076) (lf 6789149499130388987926) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 117110136348821) (lf 954873077803057219) (lf 117110136348821) (lf 117110136348821)) (node (lf 8120639541) (lf 9297978762848117375020) (lf 8120639541) (lf 8120639541)) (node (lf 1827037) (lf 1044925283906158628) (lf 1827037) (lf 1827037)) (node (lf 8389402689) (lf 8707691961886615994416) (lf 8389402689) (lf 8389402689))) (node (node (lf 810742502000967812) (lf 7822194192156302082076) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 12819292335) (lf 9150593962542034059310) (lf 12819292335) (lf 12819292335)) (node (lf 8929278100447367282850) (lf 891795198718820374) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3350935)) (node (node (lf 130303739076749) (lf 900815587817930782) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027399365) (lf 9298167919530025418806) (lf 14027399365) (lf 14027399365)) (node (lf 130307900154029) (lf 6494001588452941152268) (lf 130307900154029) (lf 130307900154029)) (lf 3473789)))) (node (node (node (node (lf 1597575) (lf 1134992876326379548) (lf 1597575) (lf 1597575)) (node (lf 97318524477583) (lf 100060793061406) (lf 97318524477583) (lf 97318524477583)) (node (lf 59928551661581) (lf 9298276011418640646208) (lf 59928551661581) (lf 59928551661581)) (node (lf 909417) (lf 7674584203072756809742) (lf 909417) (lf 909417))) (node (node (lf 112711552966797) (lf 878301994975412276) (lf 112711552966797) (lf 112711552966797)) (node (lf 9002857884217955877012) (lf 900825483422728232) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14295802005) (lf 828747552983023628) (lf 14295802005) (lf 14295802005)) (node (lf 16577650871) (lf 6494001601647080685604) (lf 16577650871) (lf 16577650871))) (node (node (lf 3825393685) (lf 136347495546947) (lf 3825393685) (lf 3825393685)) (node (lf 417835) (lf 7896161321232462676012) (lf 417835) (lf 417835)) (node (lf 6241755165) (lf 1107986673805738040) (lf 6241755165) (lf 6241755165)) (node (lf 3424537) (lf 8707908139066776682552) (lf 3424537) (lf 3424537))) (node (node (lf 57727112241189) (lf 7822284264148849655836) (lf 57727112241189) (lf 57727112241189)) (node (lf 1613893) (lf 963869282075787316) (lf 1613893) (lf 1613893)) (node (lf 7047274567) (lf 828759097586679856) (lf 7047274567) (lf 7047274567)) (lf 3440973))) (node (node (node (lf 13221568645) (lf 116559171977246) (lf 13221568645) (lf 13221568645)) (node (lf 3288719405) (lf 963880277192015902) (lf 3288719405) (lf 3288719405)) (node (lf 8707800064226900869260) (lf 963882476215320652) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13577299093589848621104) (lf 8781478919489890746382) (lf 13577299093589848621104) (lf 13577299093589848621104))) (node (node (lf 11678113930) (lf 963877534855512118) (lf 11678113930) (lf 11678113930)) (node (lf 135802102669491) (lf 116553870327848) (lf 135802102669491) (lf 135802102669491)) (node (lf 16577650887) (lf 1044920335231418382) (lf 16577650887) (lf 16577650887)) (node (lf 136905775456441) (lf 9002839860469435924516) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10537312397) (lf 1135030262339436640) (lf 10537312397) (lf 10537312397)) (node (lf 4362575901) (lf 7379517380278345973806) (lf 4362575901) (lf 4362575901)) (node (lf 6376054863) (lf 1044912088491556876) (lf 6376054863) (lf 6376054863)) (lf 3195173)) (node (node (lf 15772000427) (lf 1134992876326469660) (lf 15772000427) (lf 15772000427)) (node (lf 1630279) (lf 7822284278442500816950) (lf 1630279) (lf 1630279)) (node (lf 15503777959) (lf 891820487486259268) (lf 15503777959) (lf 15503777959)) (lf 3539287))) (node (node (node (lf 13355786375) (lf 112163272884264) (lf 13355786375) (lf 13355786375)) (node (lf 105564995961004) (lf 1117009263874179102) (lf 105564995961004) (lf 105564995961004)) (node (lf 5436465229) (lf 1117015860944044110) (lf 5436465229) (lf 5436465229)) (node (lf 139104664576213) (lf 7305793440084505690132) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12013723795) (lf 1008911876090257472) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651826838) (lf 8264925065921484406828) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123159665344712) (lf 828747553654112278) (lf 123159665344712) (lf 123159665344712)) (node (lf 1139544861982818492) (lf 9076590809066900946982) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 352291) (lf 900805692213231644) (lf 352291) (lf 352291)) (node (lf 16980091053) (lf 7896125293534955274286) (lf 16980091053) (lf 16980091053)) (node (lf 1990885) (lf 828743704423890964) (lf 1990885) (lf 1990885)) (lf 3457327)) (node (node (lf 130304007577771) (lf 783720896249823262) (lf 130304007577771) (lf 130304007577771)) (node (lf 57729796874311) (lf 9298077847537477845046) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906726091) (lf 7674485122781442850828) (lf 15906726091) (lf 15906726091)) (lf 3285391))) (node (node (node (lf 13624254603) (lf 1008900885470511148) (lf 13624254603) (lf 13624254603)) (node (lf 93091568025198314593337364) (lf 963865983540641832) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 15034097864) (lf 90170356465700) (lf 15034097864) (lf 15034097864)) (node (lf 9298276040562678857908) (lf 8707655918795945803798) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 954862087519248530) (lf 112161125417036) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 106115288719541) (lf 7896071249239915102252) (lf 106115288719541) (lf 106115288719541)) (node (lf 1827027) (lf 882796796832153638) (lf 1827027) (lf 1827027)) (node (lf 794689) (lf 8560226095687728234544) (lf 794689) (lf 794689))) (node (node (lf 8412526040113556504708) (lf 9297933718055750565916) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4362543153) (lf 7379517383576880857140) (lf 4362543153) (lf 4362543153)) (node (lf 7047258149) (lf 1098960781578240022) (lf 7047258149) (lf 7047258149)) (lf 3473729)) (node (node (lf 8707709976289488486540) (lf 1008901980485435422) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 13490495625) (lf 7822320312737077985344) (lf 13490495625) (lf 13490495625)) (node (lf 139104127393965) (lf 8560081960708442816524) (lf 139104127393965) (lf 139104127393965)) (lf 89620666974236)))) (node (node (node (node (lf 1335443) (lf 95662008287262) (lf 1335443) (lf 1335443)) (node (lf 131403384971431) (lf 1116992771199516702) (lf 131403384971431) (lf 131403384971431)) (node (lf 114912724082885) (lf 954873077803106376) (lf 114912724082885) (lf 114912724082885)) (node (lf 909361) (lf 6789149494732342476814) (lf 909361) (lf 909361))) (node (node (lf 918828892453707914) (lf 954862087988478004) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 31339772698647) (lf 1116998268757737512) (lf 31339772698647) (lf 31339772698647)) (node (lf 9003002017000365523092) (lf 675618011243266062) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 66528440393833) (lf 8707610890496253411364) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 18790940694) (lf 963886879429279828) (lf 18790940694) (lf 18790940694)) (node (lf 1548459) (lf 9298122878036193493036) (lf 1548459) (lf 1548459)) (node (lf 16980386013) (lf 1071964473856475204) (lf 16980386013) (lf 16980386013)) (node (lf 3375389) (lf 7674737355146901635140) (lf 3375389) (lf 3375389))) (node (node (lf 31339370061861) (lf 900805692616146972) (lf 31339370061861) (lf 31339370061861)) (node (lf 97926681115941660810297348) (lf 7896161325630509187124) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7986798663) (lf 1044931879700856880) (lf 7986798663) (lf 7986798663)) (lf 3408207))) (node (node (node (lf 11074183301) (lf 123151745310750) (lf 11074183301) (lf 11074183301)) (node (lf 401455) (lf 954875276826345502) (lf 401455) (lf 401455)) (node (lf 61028331806791) (lf 7896161338824648720460) (lf 61028331806791) (lf 61028331806791)) (node (lf 16577880275) (lf 8560226076996030562318) (lf 16577880275) (lf 16577880275))) (node (node (lf 5435940877) (lf 1116992771199623222) (lf 5435940877) (lf 5435940877)) (node (lf 135802102669479) (lf 138546787237928) (lf 135802102669479) (lf 135802102669479)) (node (lf 118211661586583) (lf 698140415546802196) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712114361) (lf 8560181053094384680996) (lf 16712114361) (lf 16712114361))) (node (node (lf 10551816850382935736334) (lf 1135043453861691459) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 8389107765) (lf 8264961095818015064110) (lf 8389107765) (lf 8389107765)) (node (lf 1843423) (lf 675618018558132238) (lf 1843423) (lf 1843423)) (lf 3211559)) (node (node (lf 1417261) (lf 9150548916650155622428) (lf 1417261) (lf 1417261)) (node (lf 98531217821732469624815622) (lf 9298023804341949300790) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047028777) (lf 936857583271673926) (lf 7047028777) (lf 7047028777)) (lf 3473755))) (node (node (node (lf 11208417415) (lf 138546787147816) (lf 11208417415) (lf 11208417415)) (node (lf 3691421747) (lf 1135024762163740702) (lf 3691421747) (lf 3691421747)) (node (lf 6510223439) (lf 9298122900026426048596) (lf 6510223439) (lf 6510223439)) (node (lf 139104933028053) (lf 8560181044298291658772) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1946329107) (lf 1135012670153392192) (lf 1946329107) (lf 1946329107)) (node (lf 3825655861) (lf 8264952087519248678956) (lf 3825655861) (lf 3825655861)) (node (lf 136354475966664) (lf 1107970730551590934) (lf 136354475966664) (lf 136354475966664)) (node (lf 16510599358) (lf 9002839861568947552294) (lf 16510599358) (lf 16510599358))) (node (node (lf 1466531) (lf 1116978477548240924) (lf 1466531) (lf 1466531)) (node (lf 4362592303) (lf 1008901980485697582) (lf 4362592303) (lf 4362592303)) (node (lf 1990887) (lf 1044916486538067988) (lf 1990887) (lf 1990887)) (lf 3424565)) (node (node (lf 103915728511141) (lf 918828887084204062) (lf 103915728511141) (lf 103915728511141)) (node (lf 1477237857751474244) (lf 1135007169977630774) (lf 1477237857751474244) (lf 1477237857751474244)) (node (lf 1071986469458493610) (lf 6789068428839538032652) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 3252619))) (node (node (node (lf 1155085) (lf 1135001675037114412) (lf 1155085) (lf 1155085)) (node (lf 99517816152213) (lf 864790088797028392) (lf 99517816152213) (lf 99517816152213)) (node (lf 14430134419) (lf 107762542510148) (lf 14430134419) (lf 14430134419)) (node (lf 13798705064518622167094) (lf 7674674279463350894614) (lf 13798705064518622167094) (lf 13798705064518622167094))) (node (node (lf 3691241495) (lf 963882476215304259) (lf 3691241495) (lf 3691241495)) (node (lf 105565532897460) (lf 7822320301741961707564) (lf 105565532897460) (lf 105565532897460)) (node (lf 1728667) (lf 1071947981182058534) (lf 1728667) (lf 1728667)) (node (lf 3449251) (lf 8781695110963702595632) (lf 3449251) (lf 3449251))) (node (node (lf 88859811084653856798556166) (lf 7379508363183486566428) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12953559225) (lf 9297978767246163886132) (lf 12953559225) (lf 12953559225)) (node (lf 15906709733) (lf 936838891574001700) (lf 15906709733) (lf 15906709733)) (lf 3195205)) (node (node (lf 26941189316623) (lf 864790088797028382) (lf 26941189316623) (lf 26941189316623)) (node (lf 128107132035209) (lf 918839882334961728) (lf 128107132035209) (lf 128107132035209)) (node (lf 1135037413930401964) (lf 8707800028486463782924) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 819744752848519196))))) (node (node (node (node (node (lf 1138821) (lf 918841536836894748) (lf 1138821) (lf 1138821)) (node (lf 91277957880799342247591950) (lf 963869282075574302) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 15772262603) (lf 1116998268757852224) (lf 15772262603) (lf 15772262603)) (node (lf 16040943791) (lf 6493929531958414721038) (lf 16040943791) (lf 16040943791))) (node (node (lf 5167751181) (lf 95662746656814) (lf 5167751181) (lf 5167751181)) (node (lf 134702591025317) (lf 864791188308672552) (lf 134702591025317) (lf 134702591025317)) (node (lf 64327135043605) (lf 130852286693486) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712130775) (lf 7674728322658879438870) (lf 16712130775) (lf 16712130775))) (node (node (lf 118209782145159) (lf 1135019269370642508) (lf 118209782145159) (lf 118209782145159)) (node (lf 136352328261812) (lf 8265060173910305767468) (lf 136352328261812) (lf 136352328261812)) (node (lf 6510321741) (lf 1044931880975925296) (lf 6510321741) (lf 6510321741)) (node (lf 3408145) (lf 7674728341350577111096) (lf 3408145) (lf 3408145))) (node (node (lf 819750800901554310) (lf 7379517370382741323804) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 581699) (lf 7822320306140008218676) (lf 581699) (lf 581699)) (node (lf 15906676933) (lf 792724803009511462) (lf 15906676933) (lf 15906676933)) (lf 3342663))) (node (node (node (lf 2483134469) (lf 105564055535646) (lf 2483134469) (lf 2483134469)) (node (lf 8781505959783715651750) (lf 954868679756480542) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 114912724033677) (lf 7896161336625625464904) (lf 114912724033677) (lf 114912724033677)) (node (lf 893009) (lf 8560081961807954444302) (lf 893009) (lf 893009))) (node (node (lf 3154370575) (lf 864791194952532022) (lf 3154370575) (lf 3154370575)) (node (lf 93696104730989123407855654) (lf 1135017065582231592) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12618104422856248672278) (lf 792718756098211854) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8121131113) (lf 7674638258362913259556) (lf 8121131113) (lf 8121131113))) (node (node (lf 1269907) (lf 1008923970718318659) (lf 1269907) (lf 1269907)) (node (lf 1466539) (lf 7379508373079091216430) (lf 1466539) (lf 1466539)) (node (lf 16980353229) (lf 1044949473161969744) (lf 16980353229) (lf 16980353229)) (node (lf 3359007) (lf 8781695128555888640080) (lf 3359007) (lf 3359007))) (node (node (lf 10920940896786848227364) (lf 9298059818845317169180) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 125908377247941) (lf 9298122882434240004148) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638257863) (lf 891813890416492600) (lf 15638257863) (lf 15638257863)) (lf 3424597))) (node (node (node (lf 4764852231) (lf 138551552344094) (lf 4764852231) (lf 4764852231)) (node (lf 401453) (lf 116553870327838) (lf 401453) (lf 401453)) (node (lf 100949364644900102929465414) (lf 9298276018015710412876) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 68727597867061) (lf 6493992585651732906004) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1225023082331226124) (lf 105558351306816) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 105015642742935) (lf 1117010363385823272) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101255881) (lf 936833944576983060) (lf 15101255881) (lf 15101255881)) (node (lf 8389566573) (lf 8707908128071660404772) (lf 8389566573) (lf 8389566573))) (node (node (lf 15101075613) (lf 864776894657314844) (lf 15101075613) (lf 15101075613)) (node (lf 12953559213) (lf 7896071250339426730030) (lf 12953559213) (lf 12953559213)) (node (lf 1843423) (lf 936826796946096142) (lf 1843423) (lf 1843423)) (lf 3244331)) (node (node (lf 59926672416781) (lf 112155286634526) (lf 59926672416781) (lf 59926672416781)) (node (lf 963880284776317062) (lf 8265042165009354391606) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1117020816129425608) (lf 1098992667415445584) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3440993))) (node (node (node (lf 109960357789828) (lf 864785697394393132) (lf 109960357789828) (lf 109960357789828)) (node (lf 16308953267) (lf 954857684640038952) (lf 16308953267) (lf 16308953267)) (node (lf 663629) (lf 9298167937122211463254) (lf 663629) (lf 663629)) (node (lf 139104664461493) (lf 7674584207470803320854) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 117108525670547) (lf 109956397858883) (lf 117108525670547) (lf 117108525670547)) (node (lf 8120639543) (lf 7896026213243641315372) (lf 8120639543) (lf 8120639543)) (node (lf 1007711) (lf 936838887815544859) (lf 1007711) (lf 1007711)) (node (lf 8389599297) (lf 9003056034351061729318) (lf 8389599297) (lf 8389599297))) (node (node (lf 88255274414894044026257412) (lf 7084324429206577840156) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953575607) (lf 9298113871936450363438) (lf 12953575607) (lf 12953575607)) (node (lf 1925283) (lf 792716006916489238) (lf 1925283) (lf 1925283)) (lf 3522871)) (node (node (lf 130304007577741) (lf 1135001672419213342) (lf 130304007577741) (lf 130304007577741)) (node (lf 128107132035271) (lf 9150548930943806783542) (lf 128107132035271) (lf 128107132035271)) (node (lf 68726792233005) (lf 7305649320498383061004) (lf 68726792233005) (lf 68726792233005)) (lf 3219847)))) (node (node (node (node (lf 1138823) (lf 1008892084880957468) (lf 1138823) (lf 1138823)) (node (lf 97318524510351) (lf 864791188308672542) (lf 97318524510351) (lf 97318524510351)) (node (lf 59928820162629) (lf 9298122889031309770816) (lf 59928820162629) (lf 59928820162629)) (node (lf 909421) (lf 8707538820807587446798) (lf 909421) (lf 909421))) (node (node (lf 95118293049477) (lf 1116988373153112110) (lf 95118293049477) (lf 95118293049477)) (node (lf 9002857885867424759972) (lf 1008906378532012072) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14295916741) (lf 738675560435449868) (lf 14295916741) (lf 14295916741)) (node (lf 16577880247) (lf 8560226081394077073430) (lf 16577880247) (lf 16577880247))) (node (node (lf 963870385950048390) (lf 117653516173379) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 516147) (lf 1008900880974069804) (lf 516147) (lf 516147)) (node (lf 8389369941) (lf 936849887965347896) (lf 8389369941) (lf 8389369941)) (node (lf 3522833) (lf 8560226100085774745656) (lf 3522833) (lf 3522833))) (node (node (lf 8486322024707295297670) (lf 7379562406379015110684) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1630403) (lf 9150503893848021368884) (lf 1630403) (lf 1630403)) (node (lf 15369543845) (lf 1062940780652232742) (lf 15369543845) (lf 15369543845)) (lf 3539273))) (node (node (node (lf 9463472261) (lf 109964249595934) (lf 9463472261) (lf 9463472261)) (node (lf 8781505959233624260750) (lf 918844280247222302) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130305886822541) (lf 9150593976835685220424) (lf 130305886822541) (lf 130305886822541)) (node (lf 860209) (lf 7674674275065304383502) (lf 860209) (lf 860209))) (node (node (lf 95667109314694) (lf 107214598160438) (lf 95667109314694) (lf 95667109314694)) (node (lf 93696104730988573316399126) (lf 1008918473160097832) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 16577650899) (lf 936826793187565582) (lf 16577650899) (lf 16577650899)) (node (lf 16712130805) (lf 7674674287159932289060) (lf 16712130805) (lf 16712130805))) (node (node (lf 10478164980977407000588) (lf 1135024766928781398) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1548349) (lf 9150395804158429397038) (lf 1548349) (lf 1548349)) (node (lf 6510338135) (lf 792710509358350348) (lf 6510338135) (lf 6510338135)) (node (lf 3490079) (lf 9076861061328427384936) (lf 3490079) (lf 3490079))) (node (node (lf 90068884478223274941366282) (lf 9298077833243826683932) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8412634141899923931268) (lf 7379562420672666271798) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040911015) (lf 1071957875511640120) (lf 16040911015) (lf 16040911015)) (lf 3408215))) (node (node (node (lf 9597689991) (lf 107214597963816) (lf 9597689991) (lf 9597689991)) (node (lf 106114751783085) (lf 138546787237918) (lf 106114751783085) (lf 106114751783085)) (node (lf 1712209) (lf 1008923970718318670) (lf 1712209) (lf 1712209)) (node (lf 139104933028083) (lf 7674638249566820237332) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10134659219) (lf 963875884313002048) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651925158) (lf 1135043453861691432) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16711950549) (lf 792716001010737174) (lf 16711950549) (lf 16711950549)) (node (lf 139104597409980) (lf 7674638259462424887334) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 1835200) (lf 1116978477548159004) (lf 1835200) (lf 1835200)) (node (lf 12685058205) (lf 9150485876150976970798) (lf 12685058205) (lf 12685058205)) (node (lf 942147) (lf 738671711876317204) (lf 942147) (lf 942147)) (lf 3457325)) (node (node (lf 90673421238059478307602444) (lf 123151745089566) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1646665) (lf 7896125297933001785398) (lf 1646665) (lf 1646665)) (node (lf 136355080093896) (lf 1099008060578234476) (lf 136355080093896) (lf 136355080093896)) (lf 3539297))) (node (node (node (lf 1006739467) (lf 94568939372588) (lf 1006739467) (lf 1006739467)) (node (lf 64325255864357) (lf 1135001672419213352) (lf 64325255864357) (lf 64325255864357)) (node (lf 123709085556937) (lf 85221681725454) (lf 123709085556937) (lf 123709085556937)) (node (lf 9298276040563618382004) (lf 6789194535126662774806) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 117110136283269) (lf 1117002666804314179) (lf 117110136283269) (lf 117110136283269)) (node (lf 4362543145) (lf 7379562415175108132908) (lf 4362543145) (lf 4362543145)) (node (lf 1810643) (lf 1062939682415673380) (lf 1810643) (lf 1810643)) (node (lf 991329) (lf 9076626843361478115376) (lf 991329) (lf 991329))) (node (node (lf 1026919682631049378) (lf 7895981168451274506268) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1564855) (lf 9298167915131978907694) (lf 1564855) (lf 1564855)) (node (lf 1876069) (lf 936831194992607254) (lf 1876069) (lf 1876069)) (lf 3375425)) (node (node (lf 6936768500368374268044) (lf 95662746484766) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 128107132035269) (lf 9298276005921082507318) (lf 128107132035269) (lf 128107132035269)) (node (lf 139104127590605) (lf 6789194529629104635916) (lf 139104127590605) (lf 139104127590605)) (lf 3539325)))) (node (node (node (node (lf 1204363) (lf 13086556190) (lf 1204363) (lf 1204363)) (node (lf 131403519221927) (lf 954863182198259742) (lf 131403519221927) (lf 131403519221927)) (node (lf 100344827939109294114947140) (lf 7822338331533634011208) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449944145) (lf 8560027918612425900046) (lf 7449944145) (lf 7449944145))) (node (node (lf 774704907278172292) (lf 864790095440904244) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 9002857885867424645268) (lf 105558351282216) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16443416725) (lf 882790748511567884) (lf 16443416725) (lf 16443416725)) (node (lf 9150697582724241866934) (lf 6789149506826970382372) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 153935386165268) (lf 138549404860494) (lf 153935386165268) (lf 153935386165268)) (node (lf 94905178124558540946620442) (lf 9150539918246993887276) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 8389369885) (lf 891820488761327684) (lf 8389369885) (lf 8389369885)) (node (lf 3473689) (lf 8781695115361749106744) (lf 3473689) (lf 3473689))) (node (node (lf 31339370061863) (lf 7896071240443822080028) (lf 31339370061863) (lf 31339370061863)) (node (lf 46734412161093) (lf 1008905279020580916) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047274535) (lf 882802293115224112) (lf 7047274535) (lf 7047274535)) (lf 3457357))) (node (node (node (lf 10000375941) (lf 116553870237726) (lf 10000375941) (lf 10000375941)) (node (lf 3288719401) (lf 1117002666804314142) (lf 3288719401) (lf 3288719401)) (node (lf 8707854109071898132620) (lf 1008918473160114252) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7986913395) (lf 7674728318260832927758) (lf 7986913395) (lf 7986913395))) (node (node (lf 11678113926) (lf 1008906383028650038) (lf 11678113926) (lf 11678113926)) (node (lf 105015777091751) (lf 117653516173352) (lf 105015777091751) (lf 105015777091751)) (node (lf 14430036119) (lf 1062934733740933134) (lf 14430036119) (lf 14430036119)) (node (lf 16712130745) (lf 7674728330355460833316) (lf 16712130745) (lf 16712130745))) (node (node (lf 12684861581) (lf 1135030259721961539) (lf 12684861581) (lf 12684861581)) (node (lf 8389140541) (lf 7527091332868290822190) (lf 8389140541) (lf 8389140541)) (node (lf 6376054815) (lf 1062926487001071628) (lf 6376054815) (lf 6376054815)) (lf 3260709)) (node (node (lf 11745452171) (lf 7896161312436369653788) (lf 11745452171) (lf 11745452171)) (node (lf 47834058006599) (lf 7896071254737473241142) (lf 47834058006599) (lf 47834058006599)) (node (lf 1908841) (lf 936856483760046148) (lf 1908841) (lf 1908841)) (lf 3359067))) (node (node (node (lf 10134610055) (lf 123158389325864) (lf 10134610055) (lf 10134610055)) (node (lf 12886352046) (lf 1135023662652096542) (lf 12886352046) (lf 12886352046)) (node (lf 5436465225) (lf 1135030259721961550) (lf 5436465225) (lf 5436465225)) (node (lf 139104664576181) (lf 7674728321559367811092) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 14161207443) (lf 1116998271643877440) (lf 14161207443) (lf 14161207443)) (node (lf 9076653868811560468630) (lf 9150368781461153497132) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 136354475983060) (lf 891797948437413910) (lf 136354475983060) (lf 136354475983060)) (node (lf 16577847519) (lf 7674674288259443916838) (lf 16577847519) (lf 16577847519))) (node (node (lf 1351843) (lf 918820090991149084) (lf 1351843) (lf 1351843)) (node (lf 16980091037) (lf 9150503890549486485550) (lf 16980091037) (lf 16980091037)) (node (lf 1876163) (lf 882786899952435220) (lf 1876163) (lf 1876163)) (lf 3506479)) (node (node (lf 95119232770189) (lf 810742494416699422) (lf 95119232770189) (lf 95119232770189)) (node (lf 57729796874309) (lf 963870381587415094) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906726059) (lf 5534689831825006821388) (lf 15906726059) (lf 15906726059)) (lf 3482023))) (node (node (node (lf 11476787339) (lf 1008913530458210348) (lf 11476787339) (lf 11476787339)) (node (lf 93091568007182266614972436) (lf 1008901980485435432) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 5839167571) (lf 91269868093478) (lf 5839167571) (lf 5839167571)) (node (lf 2023543) (lf 8781442895090918227990) (lf 2023543) (lf 2023543))) (node (node (lf 954862087049461892) (lf 112155421147203) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 136901614297269) (lf 9150449846254446313516) (lf 136901614297269) (lf 136901614297269)) (node (lf 1827019) (lf 936839992360697894) (lf 1827019) (lf 1827019)) (node (lf 3195139) (lf 8707800048277673082928) (lf 3195139) (lf 3195139))) (node (node (lf 1368103) (lf 7895990175650529263644) (lf 1368103) (lf 1368103)) (node (lf 11806208975238779568176) (lf 7896026217641687826484) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7315693637) (lf 747687707224096804) (lf 7315693637) (lf 7315693637)) (lf 3522881)) (node (node (lf 8707709974640019669132) (lf 1116988373152940062) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128106595131529) (lf 8265042170506912530496) (lf 128106595131529) (lf 128106595131529)) (node (lf 1135037413930598604) (lf 8707655913298387664908) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 774708756574732316)))) (node (node (node (node (lf 1597587) (lf 98966985670686) (lf 1597587) (lf 1597587)) (node (lf 131403384971407) (lf 1135007169977434142) (lf 131403384971407) (lf 131403384971407)) (node (lf 130305886871749) (lf 963880277192065096) (lf 130305886871749) (lf 130305886871749)) (node (lf 7449747505) (lf 7674593210272011567118) (lf 7449747505) (lf 7449747505))) (node (node (lf 7527046286980775231620) (lf 963869282075697204) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 65424767508519) (lf 1135012667535654952) (lf 65424767508519) (lf 65424767508519)) (node (lf 1761367) (lf 698140415144149006) (lf 1761367) (lf 1761367)) (node (lf 66528440393785) (lf 9002758795676143108132) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 18790940692) (lf 963886874261880899) (lf 18790940692) (lf 18790940692)) (node (lf 1548443) (lf 9150593961442522431532) (lf 1548443) (lf 1548443)) (node (lf 15101304989) (lf 936857584546742342) (lf 15101304989) (lf 15101304989)) (node (lf 3391773) (lf 8560181070686570725444) (lf 3391773) (lf 3391773))) (node (node (lf 57727649128485) (lf 7822320292945868685340) (lf 57727649128485) (lf 57727649128485)) (node (lf 97926681115943859833552900) (lf 8265096207105371308084) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7986798631) (lf 1062946278210371632) (lf 7986798631) (lf 7986798631)) (lf 3457359))) (node (node (node (lf 13221666949) (lf 136350381572126) (lf 13221666949) (lf 13221666949)) (node (lf 3288703017) (lf 963882476215304222) (lf 3288703017) (lf 3288703017)) (node (lf 44535523106831) (lf 9150548943038434689100) (lf 44535523106831) (lf 44535523106831)) (node (lf 16577880243) (lf 8707800029585975410702) (lf 16577880243) (lf 16577880243))) (node (node (lf 5436219407) (lf 1135007172595253302) (lf 5436219407) (lf 5436219407)) (node (lf 135802102669463) (lf 1008922871206674472) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804653068487) (lf 738675560972320788) (lf 135804653068487) (lf 135804653068487)) (node (lf 16712016057) (lf 8560226089090658467876) (lf 16712016057) (lf 16712016057))) (node (node (lf 10551960965571011592206) (lf 1135043458626453624) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4094009373) (lf 9150404811357684154414) (lf 4094009373) (lf 4094009373)) (node (lf 1827031) (lf 738668413341433870) (lf 1827031) (lf 1827031)) (lf 3309863)) (node (node (lf 24741897609229) (lf 9298122869240100470812) (lf 24741897609229) (lf 24741897609229)) (node (lf 98531217821735768159698950) (lf 7527172402059630149686) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66527500509225) (lf 1044943974328762438) (lf 66527500509225) (lf 66527500509225)) (lf 3539291))) (node (node (node (lf 13355901063) (lf 783720904101576748) (lf 13355901063) (lf 13355901063)) (node (lf 12282405043) (lf 1117015860944044062) (lf 12282405043) (lf 12282405043)) (node (lf 663631) (lf 9150593983432754987092) (lf 663631) (lf 663631)) (node (lf 139104933028021) (lf 8560226080294565445652) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 3557007381) (lf 1135012667535679552) (lf 3557007381) (lf 3557007381)) (node (lf 35737953558569) (lf 9150395803058917769260) (lf 35737953558569) (lf 35737953558569)) (node (lf 778333) (lf 747687708499165220) (lf 778333) (lf 778333)) (node (lf 15973728446) (lf 7305793449980110340134) (lf 15973728446) (lf 15973728446))) (node (node (lf 1351717) (lf 1134992876326158364) (lf 1351717) (lf 1351717)) (node (lf 4362592287) (lf 1116988373153202222) (lf 4362592287) (lf 4362592287)) (node (lf 1892547) (lf 1062930885047582740) (lf 1892547) (lf 1892547)) (lf 3506485)) (node (node (lf 97318390243469) (lf 954857684640038942) (lf 97318390243469) (lf 97318390243469)) (node (lf 13490512069) (lf 7896161326730020814902) (lf 13490512069) (lf 13490512069)) (node (lf 1941613) (lf 6493929530858903093260) (lf 1941613) (lf 1941613)) (lf 3309943))) (node (node (node (lf 1946263563) (lf 1135014320024813612) (lf 1946263563) (lf 1946263563)) (node (lf 134702322573461) (lf 954862082686615592) (lf 134702322573461) (lf 134702322573461)) (node (lf 8929188018558074372242) (lf 108862054137926) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 113038991888536552793096246) (lf 8560117995003019984918) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 5838725143) (lf 1008918473160097859) (lf 5838725143) (lf 5838725143)) (node (lf 1116998273120780468) (lf 7896107278036934131756) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1663131) (lf 828759098861748272) (lf 1663131) (lf 1663131)) (node (lf 3482023) (lf 9003056039848619868208) (lf 3482023) (lf 3482023))) (node (node (lf 88859811120682653817520134) (lf 7822230220953321111580) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12953559217) (lf 7379562419573154644020) (lf 12953559217) (lf 12953559217)) (node (lf 16443580645) (lf 1044925282631090212) (lf 16443580645) (lf 16443580645)) (lf 3293509)) (node (node (lf 61026184060967) (lf 900818886352863262) (lf 61026184060967) (lf 61026184060967)) (node (lf 15638012041) (lf 7896125303430559924288) (lf 15638012041) (lf 15638012041)) (node (lf 1135037413527748780) (lf 5534689832924518449166) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 864780749122306076))))))
set_option maxRecDepth 524288 in
private def p26069 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x41ea82bc49520ad1da63f88769062d428e1c082588eff0a8c3bf5079a0f23fcc75b50a184220cb284fc55b0b9142760a4834f0659426e2cc84450fb53dce2b1860a9d7f35f48168ebe8fbf05647b9467f8cfe1f7c3a050998062019a1d8c38d076141ee82e9005053241ec76250978aa6182a84ac5a50b91424e0188064a12300bc032508f863a0892846c02f00cd422e14e817ea0ff0e3401d907e8eff1e143bf867ea0f3125424b90791d6d41f625c907ca1130a2424b8670a10f0a24183500582a64012842c13502913ebe10a8faea107157c2b08020a1030e1c151859d20ba410e8218784a0ff10bc1d7442d885a108428044bb8976140283ec2bf021941ee25c810e80ef083c0ea8077037541e62bc8ec2a0ef1a042b650758c760cb2164c2c305920cb27f1c3e10b951f7e3b687e08d9717dc2fd86cb1fc51dfe3e087de8cfb1dfc3e087df0cf941ce01f9010a0e304d4079506f8afa1722802c59f200941b62e985faa0d70af40c650698ba6182a833c5a30c1541961b886dea0af0e3482b50638e1a1ca2830c1b90659417e0a9859f054605fa82bc03f20ad41760a985a102fd416e3f487c50a8941660ac818ca0af0fcc1d8505583f602e2829c785208605f2828c005002a162c24983b0a09f12540795047a08e1a9c761504d83c6074c196504b82020ef2824cf750f05411e0028011092e0a2407b50458d2e16ac7e650438f821cfa820c4f7086140fe3508ec4a07b07fc0be4f8380c23e0a81dc58b09263fca3bbc38d0eed40c61519030a0730e040a4459d8b3a12841de42d58b6201541e542d385a60c8416a50378afe1ae42e6503182a640c281ac009000a0422819c005021540c62cb804902fd40be31c86b10d2d0f161c783c4a05b0ffc03542978d0e1a240864293852e0c6c1494f7380c23dca815c4b5078940a6276902786de1b72088c02f00ca003c04d410d8222004408650258d123eca811c157007205b24e1c2f305de2e0a33ac0a90156270a337c64b0c8e26e22ffc6750aaa19ba2fec5ff0aa617f2810c46f0a3610ea3f6c7ed0e9f1f5c3a7501f8b2a170280ec1ab0411406e2c7817489231244280501985760ad4196501786da0b3280ac0cf021518367878f130c1a3c423cec7930fd21e72809c45f08da119c61b5011819e03da807cf61065a18fc134500d9dee3be43068ef4831f16cc0c74fcb86d23f2a0d9c0b3036601c40fb47638fc61d8a805c129024a026223cc4790c81402603880b0a00f056c0d98020a00b0a7c0bf500383f6182a800c0130ad93ffe2d087db870e0eea3eac7d50fb53ff612f832c9ff700fc07944b182b216bc2b640d781ae12c423f4ff98b5e014c0c54ff7816e1f427fac1b104491fae3f587a78fc61e9a7f9c38d07ea00d41d84ff18b4617227f7c2e705e22eba7f6c38507350ee61c383b89fd71f943c04fe989e613fc219416382a2058a7f3c05100cd3f961c2857307ae0e6a7f1c1d506593f860d88077015d19a633486d08143033c079409d813a001c0504fdf88ca031a7eec53f0d2a1b727edc6db057a08b27ecc12306c603f40a04fd782460d9405681429fab0dac7e9c6810db93f4633286550ad93f3e1b5853d0dba16ac1a5851d0da6174c07a4fcd8a7a3f227e5c1b1049e08aa7e4c36b0dbd3f1e29b812301fe04fc7e2c4a71f871bf439540f98a4e1b4a07ac6d10da618e42c2856c80db03d400480f880d701b4002806a9f8301440354fbf807e0eb237cc017002202c237bc0030df21bda7dec5d908153eee34086dd09ea190238ac7e30e293ee61b886e09f6f16041d54fb58aea058a7d9c36f0db53ec624b84d69c1f0784707414d8a8205327d7c1590b52062a7d6c34902953eae2bf85c89f53042c00b80b09f4f099c1964fa58a4210da7d1c25f059d3e8601f80f69f3f04942804f339e6626b404389729f3b033c0874f9b871a055c02080209f33161c21583aa997332e42804f978b1e01041d74f958f821dfa39ac7e70e693e4e2d383c89f2303441964f8f807a0a2c07b407b825201ea109c213041a0cb21e3c38f078d0f261c783c89f070e3c7c14f8d8a6614e45874f7f86d20e0a393cf7f0e4d11262248f8b8dfe1cb27c4c0b1002e04227c3c53f0dbd3e163748a2c9f0716d41e44f81819e04227bfc7f10f85039e07580e700413df62b1866c879b0e3c1e64f7b871e16d41e64f798a3611bc219479b8fe21e6a7bbc51b08653dd63f3877c9ee716d40c64f718f861eb63f887ac8f3f1c343e246ff8dfe1e7a3a5c7e90e951bf637e87b09edf1dfc3e087389edb0d1c7af4f6b8eba1f8c3904f69825202c27b3c5bb02c23aa27b2c5d30bf117460d882268b9f173c2a885d09ec70b5c193822e9ec3056c0ae832c9ebf06c40fa4f5d881214027adc00701613d6602b80b09eaf1bfc38580c68e3f1dc4386c7e90e3d1c06380870c8eb71fa43ad4f5587220e4c2804f538682145c79c4f5188ee129a7a7c09302d207da7a6c2791e8d3d2e12f8f469e930cdc19a89a69e8f06c41a6832c9e8b048428b81309e87036c08d4f4184120c5415447778b160ec205bc7e50e7502d605a800f016d1c0e38187768eb31c0c3ac47558fae1d523a9c7f10ea53cfe02780b09e7b1dbc79dc7f10e4d1cbe3e6872e9e73048404181331e6f031c79ac71f0fd21c1a799c083010a2c22798c4070861) (q (ReplayFast.packedGroup 6 0x4d4725802b019a3fb437b8579014a3b240c08299053a3ac41c086bd06090e66207857707323fb4240802b20e2392a74dc62d1d353f960958fdd8a82052a75ec62d1d793f6e0f382529faf292407e8bd69f9f014480a4ea780aa012c7538e170c2e38642d683cc9d4f0154025862d212202f46f44045808a3a9a7dfc13500d93ef628d843085773aa475182bb1bc93ade0148eb69f6f3ed451a80fd17893ed608080ff14213ebe0fe817c9f530c6416b4f9d8b020eba2cbc5970b423af23c2c5a50d6a17321dfc78501fe0efa242c03509093e6603a80989d2f099406c47f18fe23ac474b81991d413e5e01485951d6e41241de42bb80523adc2ca82ba80df014c3f44025819a009403786f69f13126c3bb4f6380aa0f1a7a5c40900f53ce61b68f629d8b10447f64ec380ea10843f34ec18b2a1f6a75fc04503fa165c0be4ebb8b5a0f2a75bc4111fc93a6674c8ce89d5f161c1d74ea79c9216840fe8e998f0e19f40be47f18fe23aa40cb8e9a8fe3066c0d18e948fd3085c3f1c5af03151f762da83ca8d97161436547d786de3f6a3e6c33f1e711a962cb86a48f97166482947c180ae3e223dfc04f00c91ef635e90888f770134840415182a23ed23bccfcf1f9904c60908130827b048c09e41438246050a364c6c30d91059e0a8816682cb05440b24133824204ca096c121025904be090812e87330e141cc439f870a0e7a0a2c123028905060918140827f048c09f418182a606021dec387077905f60a9817c877f0e1c1df47678ef21d9a398c7790e611c963bc87248e371de438d470f8ef21c3a3dcc7cd0f951c663e687188f0b1f043c247978fae1e5a3c6c7d70f191d163eb87448e171f5c385478b8fc61e2a3aec7e30eb91d0e3f187428df71fa437d43178fd20c5a3c9c7e90f251d1e3f887468ec31fc43b041af8fba06ba275c7bf09d51ede3dd84ea8ed71ef427547478f6e13aa37dc7b909d50c5e3b58316835f1d1c0d740038df6000a733c5630bf139262d0804d087e1f6a70ac5ad078935f6028909099d7013482e439382ae406a06bc39301ad33a60268ffe8fcf0e447de47e58a723f5a3c0c38d1f7d1db61c68f988e770e347db40d9824e03620ddc15b0375062e0ac818a831305640c4440b8722102a09dc125027505d60ab817482e7055c0b9416f82ae05ba0b8c15702e1061e0ac8186875b0e341d643b3871a0eca1e5c38f079509a60ae826888ff0e4c23f416d82ae05b21d7c38d075d0eae1c683aa80ef056c03b457180b23eba16ac36f1fb907e61c68f96819f0c9c19182ce809707e475d80cf1afa012c02880471eb638520fccd7d07d642a20bfc59702a63fdc0bf41f383e60c740fc404b9afa0b54029804b0ae2033a025cd7d05aa014c733804b1d7615c62da83eb07910b567338e991afa012416a448580aa019a241c017012d0b5606783eb00d50ace2d683c884430fac1c784b505a9033e1108eaf1d7e033c159907d207d0e762e985f68567033c75f82b3207d0aee82487da856733a473382b31c92045475790b11d4e033c34c8381060e0c1412f82bb1d810ace06790b51afa3abc0188ebf208e0192110d0b5019d043e2c3907e819f35f48558d7d090a399c06784831d6e01441108e491d763afc035806500120acc35b86bd09963b14761839d021d0ace24280cf0ae23a9c1c08e6719d20c1418382b905663b022b8cd7d090a399c2b8876d02a63afc75d8595070e066480f87d10fca1cec3c0817d077a07f424f8fa91c29121606785710eda3afc75d8ce9090a33ac0cc87e71d4d3b0612b8f4704b133ae0a98595070e407c3e887e50e761e04825817e844335f401882211cce339e02880648443033c1108ea71d761db42428ce90fcf0e0418283070f63095c3bfc25907370db47a542218ae21db40a98ebf1d7616541c38d7d0332407c3e887e50e761e0482e817d077a0a640fe849f02023854733804f1f39033e06783cf2151033e75f876d1d5e066c2b88ebb0b2a35f46758ce7019e1a9480f8e490fa204543f28e6707361cec028907b1d6e00241fa8066831b014c0ac8ff90b5e0874110818c8efb014c032476d9d3205646be8ebf0c5e18547538ec1042e3fe22b8cd7d1d7e15c42b98ec320763ada3a0c053205519f63b687408b3b102421b418d831a121e158832c819f121c6be8ebf0b2a066c2e087d10fca1cec8458e6700a2033c83d44879afa3afc2b7857320f102ce0278065000e02ca242cebf0b2a0e1c35b86bd1d8a3b0c31b84a10efe16721cec2990739120e01a83f51fcd0e7631b85710b2a0e1c01584870cfa0e721ddc5ab0ba615b21cdc02b070e1f4c3e887e70fca1df43c0839b073a0ef41dd8485090614d420284eb0f62129a352c19b0d4a40147fbcff70b813ea60288fa89eb73d6c03250bb857a1adc182506b82b20af42d98188a057056483547a58b6240aa38fc7e90f49126638f83768923126424850b982a605fa845c1530b2e422a03bc5d700ed426e1a8832c831f085c0c7505382a6426c1019052a16f16ac834418f80ba0564165818ea07b054c81e47b18f621f8c3dd50b58d563afa859c05b0799416e82d87a4a0d716cc83550b18c5e3afa7bdc1db065912fe0308f7a897712fc25d50af8b46172a856c373029142ae1e7806aa15301ac6be50a78a8242961b9814ea0af160482b507b809a) (ReplayFast.packedGroup 6 0xe7e4358c931a12070c1cf81c90aee33821cfc86b03860e7c2bbc03318f10e7e27984ff072a10e44358c931a1210542bb81c3063e0cac0fa8c7919c204944b580230062330c06f812502ce1ce47ca8861073d21be4b4808515f121ae3148c9b01763da465b486181c225aa42fc129008e02c4637481b824a431240cc6e51611201e4038041006a31d2403cc7d006633920e1c1c30ff313e4209c3250dbd0fc609480b883870c7c19581f509fe049c27981290386342464987f919c207241f8843708720e34010815919e215842ac8849032a0fbc68343f199c2072409381291036104c20a8d051a020e340108559075e0fc463c47f99926342418f832b03ea13fc093812509e604a40ab8f9b004210e4680841510da020c40341c383860c7c19581f50ff2049c0948819038a071c64781570042071c0948127038a323c7cd84f309fe10e4648832b064a3da41128c8d10be07f42f3888490bf3244195831f064a13cc1128c8d03fa1b4c4484819863e0cac0fa87f90386218427984ff08723da440c481b824e04a4435886d0041103e40d8413081e325a40dcc99082a346240cc32b024e0c94094822510be206c010886f1032348c435481b90e221b440d8d23815a32ac20a8c8c99f731d40c88c7699df33bc0cf819919bd33be676819119f121860948127071a00842b38561064a3da48a5860a83870c7c19581f50ff2049c0948c9b19f62184010815719de070c0c888489a371a1c36e4861863e0cac0fa87f919f6326c094838d071e346c69180290b4201347d78cef038615ec0c8816310c21cca7d7c55702e1218605b8faf02fa415465b47f989fe049c279812902b200841c68557087218a464d87f902e233ba3fcc125038621b404287f890bf049c094886110be00828aac0ff027d19a629183510cd1454e143816ea2a30224099514f88a2141c044813321c2451a8a6c5d90a01452e0ad81590449452628590eaa28f141c88751458cae199c2b65143847e032a8a0c55d0aa219c289fc50b22751f3e38787cea27b162c7c483b1039f024409d41cb839e0c340e5513b867e020c099513987a2369a89bc5250cba44d23f5c50f0c961b243f59132a26b0d5c368513388ee12323f3c7e70a0144462959110a2630dc4116c6870a7e1b72114c22d064608a23a3c4770e8d44be29e9064a25b1474369512b8b660622894c64b04e9449e1a586d2a24b01640c351238a7e3f22863c58902e11d66104875908993d9e2c290c70bf509061208f66a24318fc866511fa232082288ec58902dd446e34486dca2331cbc3ab511782de44562c685890da9444e0d582350399144e2f385130d9144461ab86d2a21f101420d510d8cbe1b42885c58520d943ee28e83550a7a0dbc36986dd0dbe17ac87d51098dfe1132883c587076144161aa91038a3a1b420a2c3630a6e040c33c814522030aa487fc7630e5543f62d78188a1f716ac07a50f98e4a1eaa87bc539015a051287ac1ef0b1205ca153c179054d43ce202844ca1e3016401050db83b60cb4134855521b51d9610587550ec943be7c5844ca1db16c41e250eb81be04c2874c4e508353dce82285ab1ee5439e3d38488a1cb040415447598eb21e82871d0dd022d43863cb8722a1bf16340b750dd8e1a1c4a86dc5630bed436601e816ca1af0be42e750d58b0605ba869c05f078d3f7e04380a70466050c7ef90d18e161cb27f1c5811fc5433e2d0817ca13719c4335825f21354336068826899d3117c2338ce8a19714f436e50c980b60aca3b5c6ff0ed50aee02c82baa18f158c33850c58a96052a861c55d1ee5430601c8170a093160c7f84ce99fda412467450898b1e422285fc63b04d142f63d784a2a16b00ec1d650b18b1e01041d947e780ea1f9a855c1bb06590e6612f8398a153158c2a98670a11700f4145901aa11301041d844b3896612b4280508180b6402283fc07120f701640584f89807e3e2281ec59b207941e61428172a0e315ec7f64ec58af63b121f7c3ef0b95417620385dca0a7169c2e5504b84be0b42823c05b1f25374e35f85c89ba3374c6e841e9850207a281fc3d1008940ee0198170a03716340b950058aa20f227ffc58302e107a60f4816c9ff300bc3df4ff78066019a797c58f02e53cae1fd806a9d7b0ff42e54ea78b1e05c270cc1df02e1385e1c0814e9ba701ac1ff83fb1e5e18b479547e3892e03da278c01701ed10ee0198064886b10d4278843a83ff168402681ff087a3a6215dc2230fc5044615d811100a601ac0258065005e374c0608e110fd2386430b83ff1c2d37a6327856c857701ac1ff82ba9bcf076c2bcc5d71bcd0aee0258de900d60f3c08880530af20fd415d80bf1d510aee023843f0c62424415d4deb8c62185c7554de9809604440299091017a37ac30b8de89d37097c1464e698b66062a2bcc06b07d604440258053212215e2725c1b90ad9126e24d83b29c93156c2fb4deb80a61fa48488dea9bcf01cc0dd41119bce044470886330095379e03583ff009602fc02581110c5a3aa26bec5a320dd02960528180822301ac1ff81108b2f15fc2d286ad0b9115e605e8de68223012c088862d1c2d0e661b7832c82233a9c03583cf00960fd475e8387008e3a6c0a985971c921e0c3c380bd1eea19f43168eb91bd200bc6be90911cd2003c00883991d8e079c0888097081a))) (q (q (ReplayFast.packedGroup 6 0x21ae641859b8c5e31e22ccc5a1009a02dc801817c877f0efc1ff83f9190218cc63c43bf990a15f44358c850afa42bc6468599000a049409483bf037a025a1dfcc850b32001463d857d077e010c2cd9187021e013c4f7cc7b15f232140928129012e07b44f74af989fe13e427984fd19fa34746958d25207e32e24f7c73f0f96058c39980b7207a45c405f8ca48f97346405f8caa8e7f012c05f8ca28b3731ec6428125025232346438c77021e40f463e91950e7a10a439a809f037a07b463a8163805a15ec0b1459998f632142be83bf0386043c2cc802f232246522cccc850386043c2be8c7b19de21c457c85f708521f2a1dfc32b064a089c63c8d0319e216641df81c3005e21c42e543bf9a060134685804f00a2329c2cd8cd1088a080c39f83bf13dd1f2e82a91971a0634146858cf11a02329c02683d10f95465e0e1908d232b31fc6408c8718fa31dc1e881fea32704940949164a003005480045998b32168467e4fd389f20c947e94fed98f6321409281290132025c20681bd03da33842bd8f6f9fda3dbc0b14e998b423a628c8c00503860fe42148470a31f00147c943e78b4e0f9c649518582ae00e4010516583da025a67dc42519f5456e2b98fec99f703d42fb459b8b3640f40be8203194d32fe2d6860a98f732148c2896911ca323463c8c831936067c63a496992d231ec64d81c309f20c948b24c9b807232fa63dc8e509f20c9463c8c75193623940ce8c7b09f20c948ad4c9b9afa1b7a35dccfb18f11a0e2d185d30afa0c7c19481571936078401e800d02de17e435d9145052106262d487e9042e005402e86830311463601e8c9aa313010464d5185a13e32128bad17518dd33fe63d8cff1905427e47284ff063e13cc194881b207246142c48c9b03c200f401c804102de10cc148909f231645d48c4509fa2fa1ae484f518b990631dc0cd8c7aa313206c8c28c9b007223948b65185a072239427c832522e631ec67f8c830afa16a42e486b31a221b828b9cc7518ee064c63d504f807e413a687cd0f190534462d7821720d1343e63b819518e933fe0d08c74997f16240f6817091cb23940288127024a042c03584c7029523964728cbf006240b467f4cbfa05a239465f918499db3444676819319f1332666481a10336337a664cce3032a33ca65fc02f199232fc64a881b22e6343c05e8ca8997f00cc0d08ccb022a32fa664ccdb19920454688518591ca33fe67f8d11230a460c67681930efa33e28c2c8e51a224614683819719f133fe4729189230a462c678819b19fd462e0d1819919e546160299184a31323948c19189034206543be8cf2a313338c0cd877d19bd461e214900aa30b42440e151838066326a8bec57d0bf5414e2be905291cb2394017800522d60e040e14d29863e13cc2fe85fb0b0a1b42677c127025215942b3802091cb40e4694806500a640b46778d0711ca33c2694c589193634a40b850c78b56182a694c1ed1919326e0f090c6990b45f464d8d2907f6321281cc12520714606195831f024a04a404c809d007207c264dcc9b22fb01ac6424c9b990a0fd464d4cb7824e04a40ac80610041326e22784f309fe10c465b917d193545fe0178098a2fb402c0178c84a2f7086c05a517983e245de27f812509e604a404e8097007610c265bccb7190945d610a9174996f02f48b98cb6a2eb04a402c80b8a2e7013c7b451719a0a34ac81e8cf6a2df32d41ea8caca2db31bc63680bd1901413e0938125209d45ae0928148a2d31af43685167824a052a8b2c6df002600542d186baa2c715f4857486198fe0f547d788611901455e2d69068a18b3ebc64146838ba616bc19283290afa455c6be84b10d060b42649c57d0b9532366468c6d191a324c09280c1218a32028afc581215d425635a9094991b324c0e1804f1036457c64680c11961457e05d80bf1931324e0e18c9322be329c05e881b1a0945864f980ab1491457e0278c788387206c0e147eb81c61faa8aec5d320cd070e8af81c31ed2457405f8c8ca2bb45748af505586560c9482a515f9932070c05d8f691961457606081c2a2b71ad436e51598c9e19028abc1590d7715f419484fd0ba635f42b686bb0d6a1902841c64f0da134361f68d0ca0db16943705055844e0fc27becf7d0bf10e7e2be84250bf6156c1cf503785ee0a4257cc31f09e62be27d7cc7f07a631f27cdcc8107ae31f2691c6a11915330e2c38cc29a1b124c1d54d0989f20c9436e4ce58c623202661c42520d9325e0938125007a03ca648c5d3096125a618f8125064a0e0c0a448e5832a33820e1c81b038521862c383ed084a0eba0e1c1c31a0e18b4682441180ca10020e1cc9309fe049c279812910c225a4010838d071e340468181c31a0a10cc20883d111ca0ffc63c41c390c221c40e1857d0b960ff463c4c8f87f2172a4b4c86110e2070c2be832b063e13cc0ab856703de25a41fc85f915f340dc3684969863e0cac0ab81ef0ace21840e1857d192613fc2798969086617ea4b4c15719c20c7c092832920ae0fcc66183b10926343414a82710ff6020c43148918cba1b42442c84901061fd2438c1270252420a430c861038615f427f832b063e13cc3fc85d30b4631e401981ef0bf63af4219486b8b52172a1cfc3f3063e13cc21290370da217f20e1c1c310d60e7c6808861806a31e22bbc5b10dc1) (ReplayFast.packedGroup 6 0x160c0b941e9807207a21dec58907790ca613f832883fb162c0fe480780823a9a3eec34b22591f5629591348fa701843ee439380820e4a1ddc36b1f920eec36e47d18a2a45423e5c515093245423ddcc9b0b1205cc075813a8f4b097c07690368e7f143c070834302610cce29e902684870ccc12183768e6f0eac294913c8e67144489d44258a2a1092341c36305ce03f409e872d0e561d543b18f408c9b3f140a045c182864344064459b8a6e03fc0a04599848e1f322c9c65f0d9d126e113822b00e243c21f2c51702650abe1b5849b17ee2fcc157836b06e22d0c11b8a94855f0dac510837116861f9439587630e5a1d5429e80a706de0d6454a83e50416081430086d906d60c5433b836f175e28841ac80fd055d15de28a8085018e1c143838f3b0f2643a40a144c1807e1244883449b86d610aa222c5f501f110ae2a0814e884b021409943ef8a721b7436c83590c0243bc0a143e78d0a41da14dc31506b60ddc14d820487cb2d0c0bc8bae877b00e40f681748753107c2158500855b161464842ab855a0c3c155439f86e202d2194c0d1217d07f601f849a82c716940b141899a82350c0cc8d4882fb35040c88d3e82a303fc0808a1c8173049c0949184808b01146418c7b190a06242c9832918fe02e4002804310c205440be901f0fa61f440fe80b71fd632043ed8617087e321c63785af0b56015c63b8c8b206231ca0bec0451906321401285730aea31f48c48c7482a30ca40228c83190a02e4002886118fe062463d815103fa320430b8c870b56348a0a8c0430b261cf43c187db077a0e7c64384450c0a31bc0be805918ed02e61948c7f0312156c2a880451906321443880b907ca0ea41e78faf07a600fc212880718e217ec2fb83ab1a1a0544362848119121cdc13887d50b7219321d4c0451906062443883e5017200941948c7f0752164c63d81fd0e7a1e0c3e987db077a17041cf8f69190e111463743e58ae615d4403439f8b5e16ac63b8c8b0cf233aa0fec1890ab615440228c83190a3dd439a81fd02a217ea05ccc81065231fc0228c8307aa00941d4818910e202e41cf43a9809a011c8ba8c76817304a421e843f190e02e4637439f80460ca463f81890ab615442c98045190631ec64281250fb61e0c7ba873502a217ec206915b18fa201c01f83a5075215d40b28c71133a039460e40b9843602e2194c1890b5a0c9427c857682df321401281e10b120c7c194918d052205ba0c4c1890ff107f621283e6831334240228c83073e07f41f2818883fb06241e78c850ba60114641802518f631fc688906918ee086c0fe859918de10fc399877b190205446618d2907cf31f4206842922b600a46364151808a320c0128c7b190a06f40f381e118da31d4013815083fb009463d81fb042e338463b4189990a174c0228c8303fa06241dfc38f0f4906267d78587031107f60fe8045190631ec1df8c890d4e2a921dfcc850ba631ec2c2863920020acc7b48c7f18de217c1df882f015223a21dfc56d096220ac63b80a9014e3a620fec1fd0d0e43b20fec699190a0efc2c381fc877f31fc64285d3008a320c0128c7b18fa3ebc2b9901f0fa216646888c7683fb32142e98045190607f4212839f8c5a32020fec31f09e60eac44885f683130e3463f831f09e621841ea800b19f63202022cc850afa1fe42d18d09008a0f3c0b1c6b30b8d01160228c850ff2168c2e981fd18fe062463b804d18f6400c74c4045990a00943fc868318ea168c0fe8c7f031231dc026857d18f641a40fd821b219e31bc39e843f0e6a320402281bd02c60fbc63e404583fa31fc3fc8025190a168c834821b18de10fc6408c7b031231dc02681fb219e1cf4684868318ea174c2be831f09e60e7c2fc8c7d0da2011435683cf0b8d07fe02b80b88313321401284f9064a062436f41fd990a0f9c64081fd0c36321a0fecc850afa174c1f485a70b8e0f247e99000808b00b47ba873520e2058c20681bd22f90096022802500aa0fac3e54045804a31e402283e507d232043188c82808b01146468c85021e00948298c8310363e6a022cc8d004a32142cd8c832102463c637881b190231e41c7832b064a32dc63b822503fa458c64384411695009640d8025008a339463c402589821f2c40d80450982013c1df80251a3e02fc656402598f61304022881b077e0c94029832b009e089427c84ff00a2321427984fd004a32c46528c9f07aa07fc3dd8cb9216e32ea012cc7b0982011440d83bf00a60144021873f190a04940948025191a02fc08780970132464c68c81bd081a012c2b98cd0804b0e1c63d8c8507a60f5468c8cf719b2161c7f9810f02a63afc24a8c990e7a009466343bf864a014c195804f044a340c6828ca707aa10fc5a580a71461011640d83bf1a42320c68384c118f6349c3e5804f008a02fc8b747cba11a070a260c3bf18f60f3c57c83f507f61cfc2608d071a42349c0228f69017e32d2022c053009e33e40228cb48e7f001401781c28983130464281250252459464644c1991a0f3c63d8c850656049427c832509fa04a404b8099037a10342f68ca30e7e010c029804f00a227bc11290c7098204442ba8cd11a2e346467a804519551cfe09281290132103404b81bd0f9615cc6688f690e7d1f2e7b487ca99c3013474c4cd1805a3dba651cce11a0200b47f64af9877e)) (q (ReplayFast.packedGroup 6 0xcb40eb9007027613bc27680d920fa1b720b3c34d037a09ac0ae832704c209e40f7808b011e008444588b910ae008e11b81791c2e3a54035909100ca0f3c6f68023006a3b342bd81670e723e540d783fb1d9d385e11b81791b0d383e3f786c89c0b07641964d3f865a07646d186c71b3d328e0a7817718df0d341c1472f9a8634bc05e8d9a85973fc483685c8854f0bd40a741779c2e05da0e7c525194505de0a2834d029e073c153825f02ee0b2c16885b303160164029868918de1cbc1724c6f8d12381469f8c6e9c0b1a2412f834d065a07446548d3f8dc6340267dc6e3185d32a669f8d4503423522397c16b0afe0a3a165c1cf054e017416587e91f650aae385871682ef097c0bb8231069a29dc33a89cf06ca0b547cb872d0eaa082c1028601035245c47e442a7a2de073e0a281cf03aa3d041a681cf04be05140ea814b024a0b3407d8231065a06a470280a706ca04f4396875504121b8c3028c54839f0aac0e7814519520a9c7a042e58b923fc42d286da854f08c40bc8e05014e1cbc17282a68e5f029c1b08e0f0206319429f86df0c02082c3ab872f19f5383e1b0813d0e5a3e6c62a4e058dc6297a155c2ab039f08c40e7822d021a39b459e8a1b17ca02d41b280a70a6e03fc70485c11c0a064c3138e0f1c0539b673689f5016a0b8c07e8b5d1c1139b611681791cda029c07e80b51c0939b652c82e3020239b265dd03519cd073e53b8675151e273c07e8361045a04f40868ac50e5a052c38580b51c0a382414f8cbb01da073c55f4cbb869a34745578cbb15713e6e3028f9a9e831b8c5b64d1b8686438c7a24ca98dc62faa3b2c7610e390aae0a281ff8dc62b2a0eac25f0d120b3a0d2c6010dbd0516566824b034a06c48528c13028a0bd41c0814b228e2fb4530836318ae404c89241a5a14a304c0a282f505f631ac5668bed05b22dbc7ef823706c2298487580fd0e5a1cac3a28763034a1a84155414594c24294609834d028a0d9c1c1824f16de029c1b2823104be2b3416a8c6719721cb43aa81ff02ee0b3c34481d483ff082c102860f035231ec19641d5959a31ac2dd8a6116de0d9412f8939126a0b3c16686930d1e0bcc0ea812903fe32a20eac231069a3ebc196856d035207440ea8209051e183c2bf8f14828b298456690a518260d345f6814507060da45b78fdf014e08dc1718f40828b2b348528c130462093c7ef836b14c22fb41b18b6f014e051418a82050eae1cbc8754145814e0d8c0a28c6b0eca1cb43aa915104151d960538cb90286319c2968d1a854f02d470e414586c60b940a28c670a7e1b7436f86770c021d94153517189f20cb28b7d0fd22561b6a8b2c71f0e25458e11582250b5e456e0299058a2ab02a462b5153801e02628a8c60518ad453e3b08710a0e30dc48385147869a347404a828503dd44f639680a70eaa081289ac0fd055133462928cd0a25b116406451258152443e29c85c08c071bac30150f185de0b8454750eb96de298465a8beca19f09841474fdf9fbe2fb284bc6950dc142066758c54a0ef0c341bb4ff39fe610e2838c6090c0e348a82ac65f0fa9414e03e8087027614a4622503f8e0a1c1c3cd870d089a138c099503d8db640de29f8696a063117c675902781523d5a3f3c7e70e09407e0548598a007418c2124f979f2e29da7ffcf5501e93fce03e81329e6f021479b46038de231aa0d6c1ad0c0608227f6c45f018d3f8e19a84249fbf2b340bc8b6e9fa70d7c6754fc586420a327d7c1b506593e6e3aa820a9a3b025468e4f579eae1cb27cbc9cf19722b127bac36502853dbe09382611e8d30463718c10839f11dc7e340e981d2073a7a0ce21224a3b2a65cc0a706ca32e23a7c74f0e451f9e79d8f40827304e404a87e69e9b19ac1484f4194362f6429c8a1b1a1a050a762c5df08613afe29c8fd89d4f0e3c2084e998aa2425a725c101023533a6674832c9c33117c0644d4197ca03fc50d4d2b961e02a44f1464184c61902694c28f052200f40b8487790ea21dc2b64b078bc62c1a329c2630ca63eea1f6c43907da10da693c2610041349655c80a9139d348e1a68f471ec2098c2b64d2182f2386a68fc7e506ca447a68ec5290275330e3498cc29a0f089c683822a9a3313cc27f9177086d345e7b08e4b065934365ec80a91435342e01c8ffe9a0f016482c4d0384c60cb2680cb6d014e297a67ec5550aa21a5a672c34d19c9310e62a845518852d7667e8b5d015227d267dcb6d19f6315267ec0a70156292a33ac675157133ee3f28a5e99f300ec1d94cf78c7a15b267ac42908e533c60d8834d004a3d340f74ceb815214e40a14ce9836a182a672c1f119c309e41964cd181da04ea663c6090ad9330e347856c997702ac22a80c89913115488745e78bce322265cc537028532de1a9809503e932d60538cb181fa04f2656c60720b932ae01c8e18994f040c29b8140994b13ec2184ca3869a03b404a813a9933145c89d4c8b83e607dc0d882569913021c0e64c878e1e1e8263fc087228531f61b28fde98eb11ac67447bb8a4a1eea636c33f229d1fae1ea8f968f4b198c3d247378b161cda19ec33d0fd52be62289146952b14dc8aa49ef867643aa474c057021506be0138ec482ab05540d74871867e1f422c9c3510b250f961a183e490c300b4838485f8b1a454a417c5a71fc5144e1a085129057) (ReplayFast.packedGroup 6 0x3a9a7efd00900b6013c2004f4b81861f543339111028a008c1b483511ec2195c82a8bd90bf603a41c1832d167a08447e4853f1f61343600280f2984340048044c11826a43025ecc3690aca156c303903d07752ee61b484ed09e642847e44b0f8036003404b4ad588be11ac6104861879e218252cc55d0b91286e8788fdf1771030e0a780230186286c17a825f028a052c6088a5905aa135a52cc12505ea0d141b6825f0426075250dca1b029d02360db808d1e95292e1ad83769437030c1188a4b0296030c1188a1b068a45d2525cbed14c2465c62b4a1b8046030c1b482311496286c6868bd902ce1c141168f3b15a9292e1c0802306d22c3c4e78a4b05c608b422f810d14b23e3673e8d6907f611d2587c23100460da41b180fd232e2ae411682e30e720a9a3a4c57d05c90a9e75f8ca7189d06be4f18ae91f1a465458740c38e920a9c0a7874905b2052c8a5919917da298462b80fd06c63afc054872b01861c540d751998e920df40a5914b05f645d63719174a32f14e48cac0a908be3e526a0cd4114b3040407e8a58a313434454a517597d6297c5658c5506c603f475f853901521cac0618f950e2a01f462191750a52036c09d40c3818645be868813ca2ab02a462a514b828a180a83fc5630ab61a5a81bc7150e553f7e1718a9a9eff16142fc4d3fa0ca1b6c29f85b38b661a5a3a4c749029d304e0ad8159044d30461a78cd101da43025f2c22b20fe089a5e8c0b122952cf6146919102e12b5654a8be4948316242fc49f58152117c7ab8ebe8fdb455453047e78bce01741124749804619d61a28f7e8c07092c1238a6a8bcf08ac11285af20b1144e1a8910c8683180c6088c12840b4244017800f012d008e0a7802306a21fb40a2837922ce052c29591110faa0a2413d9189027506be0a28b21069e465482940e98a520d3c07441a5a126424409d402382961fb40a2814f05ea0de41c08ad522de27d401181ab034a29841b28fde834b06ac0a287ed029e2b541bc82f5069e0b641a081af1436029c0d287050e221d2406185e700fa2f442949195027506be1a086c303561fb40a7837905ea45bc0a28ad505f60d3c09282d906c208140d78675139e06940918cb501fa1c443a487290e5a3d0c2f383170eaa2abc12d82090a520cb4300813b00e606ec7e486db0ac6156c81b41af8356053c1c081790fce361c84981af21220194321813b206a144c2948e6b01fa2902102c3611a02297c5658cb502f20812011c14f07020bd417d826b163e2ba453587e7004527d656a8b3d13ea03f405a8b5d1a7e32ec7034023835e0a1c01150e58cf243928cac0db023d464e0928f550a522402860d19121820a3288dc36f22354646146858d05211fb60a7814b069e05141b587eca31f06ac86e518d8e561c5408b513d8276400480a511f9c52072470850eb8c02447a7efca6121d63f7c89e51898af20cb28c3d0d1018546163a781cca2fb16247b2517785e6047a8bac2e3022d45c634482d0a2a711ac065515185e604728a3c3450fdb094c1c145138682144c3f685e6a1bb181468f47538bbe03e20d2c3651e761d4c0a182090a5a069283ec1a11da1383e3928e0ea0db0dac1c14205a2320812835cd891aee06846c64ad595aa08cc11b8a6a95ab29dc11f8ad4828b05140a7500788aa02ac0634fe18cf23ebe23b864d8a6e193279acf3501953e6e86e811e9e8b14447a24f97a12200bc8a94e239c4636727cac3630b813dee28883351e8b03840984e17809e014c1124d43a0b208920a2ce171a8605148b3814b1e830d3429587d522220a2413d8f7b027539b6144813a9c0b0d3413c8e049c4735e40ca8d869c3303848994e1786f2350a6a6c369049e0e0a691c34d088a348a6a1c34d06d60e0c0a2834d088a0dec0a58d23824a14ac3ea91110bd6079c365827f027533ee2d485c88aef119c2bb412f810a04ba651c343084905160a281a986d6053a0aac3431e89000e0aa800282ef14fc8324145828a053a0b3c0a91c3105160b381b1028a093c0d48177029604948a38ca30b6616bc36d4ca385ea0bec12781b1069a4164683801500a611cc6518d2302d607c46be9013009607fc6e0819f1b35328e2e98ce498df0b8c6d441a982ce093c0bb82fb02ce06c40a59147024a08942e881450c0e06a46728473009e016c6be85f70b0e10048098cfb16c737046db888b87a636f20d4c1b1069a02c47b49009003607bc0b5907082fb097c166417782ce093c63741679946059c0a782f520d643f436d4167829e328c0bb8145069a0bd40b3814b024a222c0be8b63167a286c11b80a706ca02d45ec832d1a8614e40d480550b82347c21e8e2296c70b643f389f501fa0d8c5ae873902791f9e11b81791c2e013c5ae8e1a82fb0bec17a888b069a0c9c13c81ef00fa05f459e8a1b046e029c1b287e7018522e6233841a82fb1b8c0be41af846e05e470b8ed30d4e40b4768417d96da340411b81791c2e013c70d4167828a05dc65188b9069a0bd40a5812502ce0bec0d78b63065a3f8469f8b5d02f934fe5ae8d4296c70d348499091052a07cc09d8cd10b0a13b433586390db922e617a888b85b229dc54789cf06c203f465a87398e56098638a811c835f04941a68169050e01940d78d3f046e2db41968fe103ae33445b186451a9a02ec69c41af850a05a4092834d10ae)))) (q (q (q (ReplayFast.packedGroup 6 0x52c1a48b19024a3d8437c88e91c0200540278b0722fa319a700c14b06920dac37c88e90e922c640928f6101624024003801b0276019407b8b0718ce1f542f48fd098cf2c640ff85bb1b552c1e52f8c6501fe35a22eecb190296444426a85dd160e31843f6c6e30fd91356809847309a92c1e71a860f1c6517760a5911103fe13dc2768b19041e0cf42ee804f20020e842dd8dab15ab173c2c083f908612afe3a88db0874331ac58f85e31b5907fe0ff8acc867b1be427b84ed0162402400383a1027505fe16182128087052c1a4836b0706035412782d5024a3d84344911b204a40a406784f70c0e18248bd8217065a0b4c8d6826502160054002804300a240040b6856f222205fc633833d0b8a474c23a8ad5160e38fa19ec6c1195219445628acd150229ac55f85e30679319e80d82eb1a4915be2be85850d8105fe2b7911b09ee1a24814814b222205fc2e291d308ea2b5426acb071e2105fe81286890d320b5414c86c10ca213541e78c671a5605fc2f187ec82ff3b6c78a8eb3032a05fa633ce1d195205fc71840d582960d241b5838305aa02d45ae825301aa2c648e78ae9088a347437180db14c22dbc633836501fe471a06ac14b06920b541b5838304a62d7405a86892236409481484f71c1e380416982cf01aa042c00280511e963f6c2e9906702761f8c3604f4b82963d2c80984731a8d3d2e04a8d1d07430e8407b4e0184a61fa468885af000a017430585530bb605cc0fb8095026a404c2398e01022a382a707d11b09ee1a24814902502960d241b5838304a62d7405a82d5239e025468e8e0f05a63f3c6a24e0f8fd2344400883a11f4210e2680d12106592fb63718a6117da1a0c5b74c439c1e3d2a5b6c12521012c668788a8105da2b2a574cd0114ee297c5b68c6506ca14dc07f91c70b82036c68e8c4295bb03fc39c46718dc619c24f1c67706d61be4769832d043e06c47e48ae915ba278c29f825d1d4e2c62338ca6117da2eac62b83630ce233aa31dd1ab0c7547a605a8e24a3cf11cc71250818a563ffa5f5cba914be2fac84091e586c619c28f1c2e70239478658f8a5f18aa463c5b651df9eaa0eea8aacb2114c22dbc8c78c56a037406c5044c61a2aa297a3a8c75118c22eaa3a8c6470ea147761b8812506ae1f5432d864f1ec20cb48d580c2a3830d4c29591c122213c0e2fe8b0708e6404c77b42c5858a3c0a8edcdab0c4236b27adc04f1eb5475e8eb8f5f0b1205cc8ecc007000a02c28ebc039201205cc008855504d133de7aa8cf70a0115de1b280a70aed384e70e8e13032a38c28eac15d003a004c08582d6a3a717142c08475086147462f8865b0d9d473e5ae8473202638ba8e6c08306be40c2172c36b06960b942bf857d0d9d45f62f480f49e070354769c63f04d13a9e1b18ea69d5b3c0c77f8ed322fa065475651cb8c421b1c77f479d99121e748d251c986a634728e3c117206e04f20e5c16104960bac0e551438276422c0f7513d832a370286fc0a70b812e7e7c591a48ea319145cf474da1be44743674743a12600c400880f68e0346340a0468b8d16042a0e5d13d03961d343a887430e02069c3169142a27b188431381a7227a450a8e2c34b234f0d9c8d351c3869622428e0c1e7027509d61988274a37f00f40f751bd83ce09528d7c13b0eb646ba338c72b0ec619c289ac1ab06720c5a338c25d05ba44d22bcc585024a19c42b182670af20cb28ddc2dd04e915e62bc81bb027613c600384f0988b023c09d4b07960e31142f28b20960f1784583463b8c76030a801d00319d5420e1aa908297a300640098bd095371bac54d51b9880e431a1d0c52108720e8421b51b783de174c2c485f6a36b006400980aea36717ac2f88cc287430e8423a508194be2fac1b19080a3630b741544f6b8a421404210849c98c319246304661867640f47b58660a35f036c13951ad84ce0b3a8d5c569003e09a28d4c017013111161aa8444a34f0be41c148918a4622428d2c40508aa11328d1c26505a1465679d9194a3431dbc16d914aa33f00640058096a333149c8cc519d8a2a32228cdc34b0da146662f7865b0d99425e1b790969bd3149c07c86d10bd217bc6f451138cba1b323e8d1130e9e1f428cac76f048545d60548a94a2970d6c1214f7d8b0a3df2894c589225108360d88f5f03e200e441540cf841a033a89ec7430e1144a6019817284170584695420784160c4410350ff8b0607ca878c2eb05e62ea2860c4750095198607291288ca3198432880c2a143145c4f7503d867614440728130994f0d8c653501b81522e5a7a5ca8105ba2a3a797c0411e5d3a9e0818537055243fc0a04e0f85c60bac5bc4d3f801200440324cc78a2e0d0c70783e4982300e480d4a77847a092c53b4bb98032002c04c427f89ee10ca0a2c039006e0a32061c607198d008e0a780c306a2008c0a2836904fe0e0417d91670c063d840a5852b22221f54333828904f604ec83085fb01d210a421782e517722f666cd862d1b392ee60359091009e3a9c0298609045109fe011836901860d440a29167070609fc12f82d517724184109814b0da205f41678c110cae199c349913c84ff008c1b480c306a219a48b38f61028a052c295905522221f5432b866705ca2f642fd80e91e960c9c13f813b085210bc26e8fdf1d4e182469f822e9d4f199c32b91452002) (ReplayFast.packedGroup 6 0x1e961a787a496bb0cec8a44b21865600942ef831f03e9126e609849a8f970cfc3e54b1f833e06447714b19851e3e241464b07802e03ca099c33f02652ba60d1819d1afd2b5618c82d0958b0d7c2cd4abf80ba405255cc0a71ee902ee39780bb017e34ca557c0c11a591be60078005012d10be21786f89557141c2828aaa951f36746cb83d31b311f5e3eb849c94ef0d4436a4a6b86420c64147409b802e002404d40d381a603ca530c52b0da9297e1a78cd09413142c3e64877a112077c21a44a390ee128a4f1c5df0049273e2bf8583051d252e2c083b091d334c46ca80c11b5122861a891450da921de43b81990346362243bcd8d032e36aa42bc0f316791fb629484308faf07e414947d1810a250a3c2c25f06de0b323b4c58920751d36284850b0a0e26ba3a4c58707551be62c38cf88d8f0c8418c82948d3700c414a467186de1a3c8d6460380aa3fda2eec727028115e6043808312950a061408ce089ab13542bc8d7b032a41aa2bcc4d5033641aa26acd7f1b56064c83544a39b0e36740cd8d948743160c3c2405780ae01640be433d810a259a162cf3b1fb10a9e1a7812504833d84693832c844715742a8866a843f0a4431c820fa3223d32100c52f094502361b28123011907fe2919112838302242f287d0835f1f548859110831b201c88e90230869039e2918fd10da1035607f918d0b35023679d87610ed204f410082a48087053c011836b02960d240928043011a0b6406a8303045a04346a080e7035e092c0e08e0716ba06c47e58225031a359a0e0c14b0692010c04680d506d60c0c11680e7037a0b6409280b50df206c44f1832d0db6475c8ee81ef03e2025486d41af9a820dac1a489cf158a2a045478ab91a4a0d8c153853704ba1cb43958ea70dfe1c5433b86db0c0246945578f431a39039e6a0810d0296180c07381af03820584731885f223a408c86c874d1cf239d46ef86c720a507065bc8a09232e2e5a073ccd3199e273c5408a6b151e2ae41b182a704ba0ce44fa8729062e07040df8e75223a398a06ac381011b010c1b5814b069204941c182311886023406a822d0a7e3f2436e86010cee2fac0738b5d239e094c2228bec81cf0dac1a48383024a023406a822d0a7e1b7433b8beb1f9216ac7b0860716da19c206acc43021a35047048b5d203634941278d2b02c2399488e90d502da00cc8ed408d816a45ec10786f9201e1b6a021c36b02960d240928043011a039c0ff80d50362082e19682b10449035616a804305f20dac073820b03fe03543a4911d043e406c69582411a49087e1b5804305f20b54073814b069207fc10580d50e92180c04687d70c12181c0928f611c4e16ec3508857058a38b429580f481ab180c0a59111058a16ec3f68e270dc6035486a911f1641082e630821e83ff052c1a4836b01ce0b5402182f9011a04947b080a304161d240ff81b1065a0ac413382b5044e40a436e86010c0e1824296821f0446092c2dd8f010d363bfc2c28c212285088e4e78857158a2ae42b68a950be61cb455786ff2349087e565824b067907fe1b5804305f2082c3a480a302960d2407382d5011a04947b08603223a07fc30386090446087c1968267056a0cf41d087d50b0a030c43b8857048222821d0c6030bbe3df41628ead0b761a6c780433d94be3154632918902cd07fe105911d0c060dac02182f90e92052c1a480e7011a04947b08fb31f921a4c15e82b509da089c83081b70162005402780f51c4607fa105c14b0692039c16a804305f2023410581b1041a3d7c0f88cb7011e05cc2c784731fbe136a105c14b22220d241b580e700860be404681250c063c0c29483a10c0e1824111821f065a099c15a86dd09ee082c19e43a18296039c301911100860be4781852906920dac04681251f663f24349868f057a0ad427b833d20c2082e002804f200205b410582c51c4603542c0807d08710b163718acc841731ac58f85e31b3d039e1c0804281ab1b8c5668bab03962c82046c04305f20b6416a836b02960d2453b80b516ba0e040468ae90dc603543a48e270d42185471690b71c5503565ae80b5222238a45308c5716de189c048c365221d023602182f902960d241b5838114ee2d7405a81251ec24784371915505ca14ac3ea91111c4e15e42c286a10c2a19547168e2b0dae477a021c2d506d6052c1a48125070603541278043163202347d99029019e1b74303860922f6085c19684f705a646b4132810b000a0144800816d012235f42c287d503fe319c6308e1281232c640a5911109aa039c56a8c66811b052c1a4836b00862c641c180d5049e04947b0869302fe1774303917b04221b5c1968b6d04ca0b140ff808d1afa4474709820b0b763182046c14b06920dac1c1824f163207fc8bd84d5081a02348c98091000a05b407385bb041640b42e783e900c5082e7098eb10416406a073cc6118d62c7c2f18e328123052c58c84d50a520d241b581251ec20084048813b2126039c1d085ff157d1776347869305aa052c1a4836b00862c641c180d5049e3f2427685dd0e922c1c474901308e63c3c30a8f12960f0dac021814b06920e0c06a824f05aa1a4c3478fc90bba1d2488e84ed024a05fc7b0822f064e06e480b8ca9021600540288b069953052c1b5812506923d8400f8d3f160f03d40ff8c6718c232a2474c36b0e92)) (q (ReplayFast.packedGroup 6 0x1f92105cb9f19d505362b4814d001a006c1058e350f7a025c36b47bd8a3a323c18f86d28417082c6374569829a15942ab85f909b615a41de8de70a7a010a2b4c20b0ad238d443280428ad305342b285570bf61ef42b480428f7b082c43244db8aca155c44a85fa8417082c0a685650aae1ef426d87dd0ad217ea429c5310a891ef6587893f0daf14f42a485650aae17e41c8838d1eaa10e4642886d10fe179448345698a9622ba26dc14b041738d402183bd0416137471a8043077a04942928f550a7e136a105c20b1c6a010c1de8410841738d410587bd08e5082e2b2855f0c1638d402183bd069204941b5853f0dae082c10b8211065a135c00f80150ad2042c1c082d310a609a2105c6d70a7e15942af860b1c6a010c1de8349024a0dac00f801500360e0c05884d70216082c196821d05ae0c0c429c6691235082e1a481250abe0054193820b1a8505362b2855f002a006c0a6812506a6214c1b5860b0362093c1c180b10416179a429c14d1c6a31ba423c5330a8910462af8557071e0054006838d082105362b2855f0c16003400d89110132242c429814d108e010a0a6ce01122215942ab88530bee157c305801b001a026448580151ed232140a6890100ca21662a5916c90a715942af860b1222006c006809912160d5470e853d0a3a323c6f386d31cca427c42c86f110a538762b2855f0c16244400d800d0132242c6374c8f8a3a121a485c1b106e215942ab800d068e093c0fa81ef0bbe17dc4858cf102e531be0218c6d877a2192488c4450aca157c3058149049e244449fc043125f0ef448dc6e90dde24fa488c391071a146c24380250a963b12208c5c90821070619f81c092170d2c1c148e18152469246dcf57028523262f28c6c916b093c71648af8aca155c1c8838d161e10cc21a88958a4e17e2432c6f50dde236a427c24d0191212e285884a908f1ba44704451868a114240bc2e31cf90ef61de846d214e205c299801f002a23241b5822d0216244442788af194e3cec3e185450dd2141448d91c312150ef62a088170152053c2a083bd08ea006c00a80b108da205c00f836b045a042c427886501fe211a432c8b501fa211a427c36b0d120be4168831b1e25211e299813f0e5a3cec37f87c30a8a0fe42718e0d0c2a11321dec81708da006c00a80b10a820ef442380a91c39211e23688170a82007c00a86e9029e0dac116810b125e209607f8e0a877b052c00f8015001a15a409283571d5a14ac82a9111029e224429f80f706d602bc085813b1e2642441de826900960cb40d8882501fa35ba412c895109e058443248178a82053c2a0814b108e205c35e8824908f0dac36d86af104b1f543748846902f0d241b58383045a007c00a810b1e26209423685650abe182c2af8557002a0034127821700ca205c0b884d5191e31ba789c5650abe1a2481282f9234e0b4c10b860a9e23177c31a48e18dea23826f3cf55064a0c7c36e86af0da137761c68ddd1b820f4c6db4ddd871e0e3478e888b1e4531967a280e11f3530461aa86d296bb1e6c49cc601089907b611b81ec90ab038c608484b8a8a1e7c5ae47e38e4e15123dec1250a523d52290c5210939114617d838285630bd449c411b81be046a13dc7e5080a02b422890ee8317125c09d40af8086062c05741ed86ca437a0c5c01b0aca11140dd855f0aae0054006817104a6062c03281ed04f61ef48e285c91a461bbc42c427b8faa0d5c092827b05611ef61ab8125003e15a413482b186f20cb20f6c44504a60d5c83640afa22214ac1ab81250aca155c00f85690bf61f8c3de813b1bce07b463280af234e09a41b5832c815f41b400a801b015e010c2af8557003e00342b48379065a09a415880650b92348c4258855102e118c11e80a723cd348e1258e2298cb44441ab852b027607b40928c6506f23d02632cfc507051ef688885650aae17ec3f187d506ae04d42ab801f0ad2125c3de8f8f18c91f8e3ea801f001a47041bd8d230fc5123687c848c9bb72b1407f918c9a3f02b468f4dd9869641b2364cddd1bb6376413781c50d913c0e1b5822c9dff0d5c09d4ea7868a3a9a760c5270a253ac612f836f22e13ab6092852b1ea93a9e12f82f5052139e612f82f506ce0b3273ad1a50f361c720eac36f03a9399600a800d2016070a632cc6503dd38d6092851f090d38ce1278f6c90db17842f1886c9c5b0da47fa4e2b8a7e1402714c4ed1f9124e61a2906c920324042f089389c3b1ba448d4e138f2e105a707c7210f4e122a700c549090f14f47aa42b7856e121a6efc5510ab617ea4adc0e301be256a4a9ca7f01c2254a6c6c42f03fa04ea6bfc3f722bd350628e919a9a5b011c21f8ec09a573dc42a246a5809a1a92693c03d20f134965e482e117f1347625b90d29a1b422423790b084fb09f4866408d86be0cc412e8377011a1dba67cc0e121c63d12674c0ad231d33861a8851d2219334e1b586dc982303f47ec82dd23190a1e1438c1099a30d347a38ce8999f077c6854bc58d121a1c5e24cad8326362a654cd811b5a064c6c74c6780223432632c32307051b3e1a586ce98c31414297905b2265315e28f813a98ab0554831814098870dc436d4c218b4e0f12609c5e920b92fb605690ee97d702b486e4bab8992052a5cbc1251c09075617b81d4825f14540974b7986aa47425b7c1b91959) (ReplayFast.packedGroup 6 0xf9428b80df0e4a1fbc1be86c8912f007400580f102b2055c11f87f71a9e06446a8426f8692002c00c8097068a05640ab881f06fa224c6f28ded1bde064c3fa884d10b609bc663489382b2055c44288359b2a35e40c98d86903f002c00980649037002c0098019024a025c0e147fd8322364a3fdc5670ac21b7440d86d88ce7002c00e814701e10de60548fec844304ac0a4406780ce08841bc838117a212062b385610c163f32110c56702b605741b588311f9a431c5e8837f04420cb2033c4c900ce120426788ca80cf019c37588a518da2374421892b06620d7c5628f3b0ede0ddc124885a89031ff4005801d090203dc2ac856b00ce19cc00987fb103e237432580651ac1207e009801d00321bac421892f021222fc07e8917016202a46ff481b86e2182a3fec0e30ff7225c03386eb1149019e2a584d30016004c03387fd0ac213241e584cf0ab20ec400e80f702b2055c40f8899103603843fd87d50d7a1ae426a884c903f152c269800b0026019c2b084c90796133c2ac83b102b2055c0718d591aae353c6a88d5b005a15ec63a481b9ab2355c1e88d5a8ffb133c26484d3106a247400985610796007407f810b11d6156400583b10026019c6b58d6d07a2152c6b7468b80fa40c446243258016006404b844517710a768ca8cea84db0dac7b0422182b2002c009801d024a3244078832502121a2c136881f0ff603f466a8ccd197a0a7c0708cdd18e62274110881b0d66134466b8cd919b60f5444c426d803a004c192810902b2055c1368cf319c6335466282a304e234543578d1284db05640ab87fd04da332c14e8cde8ffb330414e8cbc8d17007400983250212002c0928c9101e220843fe889301be32f407f8bab11610c961928159002600740ae868a9923002c00e815d02ae0a3c146866301e5323e09283571ec131be431864710f91fde43180df0fed1a2e166868b059d31b645282e911b92abe37988dd0dca235a379c6ed0de624ea397c25d236114964578fb284570db40d8822b024a0d4c196826504ce1494045808f004102ee39780bb155e351a609cd6f1ab604546d4409984562254112400f801e001404c4bed8d86143c37d4b9f9cea10920dcc1b918252c3e675845d204d2b463428acd8c12310a3e7c7cf01912a6e49f86dc8d231a44346856c91eb14cc55c48ab8106461489f440fa266103c2cd4525836208947af852503dd20c629e8cd2891b14fc36c4131891a04c23f2c3510da11ab6054844c8bef14f428e86dd127e1b7a218cbed0fc9105607f8fae881f1e9c39541eb83b207ac19642a185420a7476a427f9cf60a7c73541b384fe35fc2d1801902ae057400585591fe23af42fb81b3081e1ab41bf825906aa20c421884350152105448286eb1185105622a8e3f1c6e10546ea4831922e1bac46246ad863e413412c8349012d10c642186eb104d103e0ad815d003208c419684f309f2049427f8c85223610c48bf840f106223d48cb88aa84ff35fc2d1857d1d7a09fa2fbc21906d6095a13fc5d322ba0dc46be857d04fe2a6c2fb86ad0c9e1b7406184f91ec117de36884ed09e61b747b083e684ff17dc2fc81e503ce3fa47b083e70dba13b413f4a9b83ca0d2c12c41b3809e086c8ae825304ae0d1c0d946b5a12a1ad467e49d593aa1bd43748a9e93ab2a6c566495b900e1da421a495386aa420c5bc86d30bd615b249fc5ab0da6174c07a492f8d120cca02dc05b078d246e2e985ad0ad91b5623b852f0949177629985dd0a891a5e1cc86968b1700ec21783b30b161b52450c5d500ea102a006c00d114109060068240854f003415340e7801a039a488c00d2365242e0068de8818700340614651801a1942483c00d20e123c60068d16915f0034661449b801a126a1f3c00d07cd02e600680b8912b003464842ad801a0ab21ddc00d077521b600691448fe3003487d44b1801a12c23dec00d1fa11de6006877881eb003407a456d801a15b2010c00d00411e5629f86870db119c624a907285a300d41d641879cd20b440c345d195a202a44ea45c7864e0c7414645658d66173a2afc55f05da0ba454e455f94fa0bc4541455792b6254a292c00d0b123242243c00d0172070a209c009206505360068671018502be3d38794801b02bc0068042815f15242a380ae801b003463640af829a104c243401b8a7a1b6200ac36f0dbd00364368043001a24bc0a68015003602c47e580af0295136e12580c8803f0d9c00f446985ea3e8a1c6c369049e1742006c86d001a052a0c5c0df0d91007e17a904a801b22bc756852b10da062c1a4838d0aca155c00f800d0da617ec214813b01ee415429f84d6882336046d6819d1b3d062e44a84110a4a0d241c686d30faa10a40c5441190da010c20884d1123510461c6886d08e90ef611f85c087231fc41c8819d033e064476c43918f7a064c83e438f86d61b6a1c6c89509b62254006801b012e0e441c687ed077a15942ab85f9071e10441de438f871e00541c687d521221ae420043bd88d221b402186ef077a23c2234c86d0086157c2ab890708d20ef42e3446988d23772483c89509b6005484644db87220e3421984db086911a64368469008524060ce804a915f21b449f48958aca155c2fd886d029a24fc714912690ff0f546da486d829a3f32432c38109a91ef676581951dd51b5e29c8569973e))) (q (q (ReplayFast.packedGroup 6 0x2e0d4811300d2002a009c197033a35da005c18b00321fd4136800b00260dd4339401991d6006413f818b0026007403382f7114e209c08480fd04da0564005801302ae01946b281911ac500660d9827f11d6019c856800b02b6004c00c8371054d06ce0c5826d0492062c13682371101062e0c5826f03661bca137c37d0367062c29f86870ff5062e0d9818b04de0c1c141830504da044c0ac801302ae235c0e190910d7509be0d982d911d6019c17b826f107224ac48688b1119e0cdc29c836306ee3cf47ec426f836623ac033818b05ee0b6406d826f07fa0afc19b83770ede1dcc79d8715158a392c41042bf9bb6210a137c8c5104e229c29c836302061c020d9c26d022605640ab839106fa23ac2b0855909a6172a0c5c18b04de06cc009801d021109be0c5826d022615842ac815902ae09bc15f85c907210df6136811302b2055c1be8390857f0c1415f8332831709b4089815902ae062c40f8e228317044c0ac81570ace0df435c86b305260b4c0c58067114e120445f45678ac215646e944818dda22da1bec5610ab21722136c1a904d906ce1b781b284db09b4365885084db044c034c15b02ae01a41a381f10bbe0094136437b9b0237240ca8d8e83670b54344881a822706a4089837b022606a41be846d0366093c43e88cb1026245c421850b203d0df63748113836606a42b3855902b2002c00981570086044c1c0837f04da093c03285f922e6321442d85e31091044e0d9912f04360dc40d485590016056c009801d003209fc4978067045a0df415390ad0ffe237446288cf0a2e117c08988270152040c64f8599120e219a0d9c257090206cc0d488eb80860dee37486f511b906ce0d4815902ae0e041bd837f04da010c27c86df11d645cc66481b319d923ae374885a91af0dbc7b0427f84fe237437188d691a70d341cc48cb824a0d24136426f955e09bc46942c7a1fa44ac36c42c1858e0b0419648c38a4615fa45dc35714c115fe2bf857d0d991a2e22e868a8ad70d8c2b5488b87ae222a452c23519d122861a38d4c88d30d9c234489d85ee3ac231dc3d51a59108e21188a08273049409c429b86160a6a0aec15d0c7522661a9914290ef078443b48978c52472a449c2e721c922361738e4a910b04947a048798a7e3ee40dc869090a714fc34886dc8db71ab428181a9085621d442986ad0a0610ac89385ef0bd20d2c22281a90a0a1384377887914ce2b04123836b12160f9c55a86db19d21824539487986961b440d491c30f7a2b1c5368247157602a46748fc714f219dc56648758a7e218e1a5836b107d214e35685070a16255c1ab8aab11221bbc558483f95363f22356c5090d5a1bbc56746ad8a8227542a1850909c2137c27189d306d608b456480ff0d5a2a4c8128601157a02a42268f8b027d1ab61b5822d15920d8c653864d0e5a19dc37f86db0c021ab455e481b82b247523fac7f50016004c428867380ca19ca3fac1590016004c0ab8851032e06740328d768fdf0dc419646cb8dd6216a1bec37d114d19ce0ac815704eb35ec0c88d88838b0b6c12e8274835307140d481c50ce51a2e11980ab141119ce647814a864b14cc63e41c5838a323c1b8801d00260714647836f02120c943fa8673222246d4345837306ae147412686f1117620fc44680fd014e38247038301237a39b2345c7d503890c960e28c8f06e20c9434588270fea235c0e291110faa0d5c647851d0026220412a91b5014e079c09d836f114e3e0417380fd1c120a24180468b828e0712192c1c5028e07143ea8325191e0d64345823d06e22202345c68b104d0c960e283570fea1474005815b0026055c09d814703de235c433806510a20bcc11f90871b29071619290ad038a1fbc3ff881b0a961b2c6f9845f118921366f986271bed206e041808510ce111446146cba15a1fbc192851d0ace056c0ae815704ae214412c8355088a07dc36885df18f60dc436547ef8a96056c1a5815d064a1fbc1bd832d0016004c0328f6922d91ff605384671e6e3f8a3fbc36d05ad1fd66708066838b056c0ab82310fde07141aa81ee8fdf056c0ab834b03de01a20bdc8f5014e3d5a001c17902f6000a379c2d5060919ce17882e1117519b62998fd88ad7040c7f043fd86be0d6c410437d8dd622fa150c083025909fe37586f1127509be37989310dce24d20e4c45d10a5071e2958efe838b093412388668317062c0e2827f1cdd071615182a11d95062e77782a11cf501a61b58068813f123c21640698016056c009815d003201a41a58c8f065a00940e185df01f2027a034c06902b6004c0ae837d038d01a63fe806910fa0d140c5887900ce1ba443a418b90fa0d142ac856b0d3231bc336834510c60d2437288750ce61fdc1768e5280d307143fe826f02b2055c0c583910692177c8cf806907ee0ff421a85e30bca2412034c00b002601a20e3c32d024a467c0e141c584de1ff41be8349068a002c00c81c51092025c44b88931a5d07161a4800b0032062c0e380970389071e0ab81c9038e35e20e2c15902ae34bc0e28d7b032e378a0c5c349068a0cbc00580190fea216c28b80972276221439287ef0fea145c426800b003a055c078818a8ffb056c0ae881b06591b266c287fd1b4509be0128f6106920d14197800b003a055c00c809704de207c0788897110a1fd4426885b1092) (ReplayFast.packedGroup 6 0xa6e14d82a882830e1c1c5852f094a1ed439881230f7a050465383131046140c28385090832202c40088152386112e3778810883304fc20c80a9121110660a08365027e1064054891906921f5436986650caa22b447b8887018617a41fe441991be0d5c44886ef11b10f6e22d88c687b3050c41e81430a6e1de43da8731152a02a448941fd86ae14ac2c581c7007e07f41d9858711750c2e18583d906161fca1ecc3d9108a050c374883c87b30f64282852f070a0e2c3ea864309121c7c3e2854508b620ca1ecc14310790c2e0a1838b0712048c29b80ff0ef21ed437e873102820c4c3db8505008502be1c2838b071202ba0a1c44b07b620a40a1844b07b6234429b830b11821de43d987b50f1a1cc47ec88a9125e23641ec88c687b7051c418867700d2050c1ed883b1042211409085170d86106429a883288330e2c1c3885087b720c433b806902860e2c1ed892d0fe23f1a1edc1430d860f6c40685171036048c1c5838909d61cc43928fd9157227bc89d88b31112227c4398417849e0ac21edc8310cee14dc361812307160e1c1c480ff09561ebc3da86fb0e62145c3ff8a94815f143420c80af0915050e0a184c308ae114c3d5841711f20f6c3c4871f103e1c6a20bc7ab08a6050c261841707b61e243c98813070a0e2404285150831105e22981430992105c40187a9028e207c40a850f1021200e3d5845310d91eae22984570286130c18588e311da105c3d588f2882f14340a1838507160e243ee8d410bbe190c20b445388ae0c2c235845311c51eae41f814710051c6e0a3880488af130c22b81430e3601a4492471b8986115c264884e88af202441f880909920c2c40f87a90f561e34392871b127a23bc1ed84450e66115a38dc809103e1eac38d886901c245dc42e48698f561c943d4878d10120c2c222873310d2115c1ed481f8a22207a404c875028613241858811100620241ed87890e3e143c03488148a1f0e141c5850e90130c2c43a880308b2202243ac1470285115e23588688287112c18588c108ae050a433c3650ecd216e1b080fd014e219a0a1c44b1052231c0a1836305aa22a222bc457118d213e3718922909318846414839880e0122416c07d1c65208e1c58387109120761a887f488971bc422543d9870a0e1c2dc845707b1112e185887510f224bc411830b10ea20b41c3838905c221f441c885b107608b43ca83710c022074055884f190e112a41cc35b1066243c07e822d06e220e4443487d82020f6c08e871b0f1d21e643c88409047208c42d88ac90f3216c48a482d905a216c473487588d6117c473486d8f1a0f6a433d16f0191218e3c090b518ad216e1af814287570eb41d580052009050e054814290a702ac3ac48518d2242f21edc385070e0f6a41cc0a722de213a20bc417015e12223dec5370ef23f0c5624499866a0ba424c89ee8ecf02b40a1445388a6239a381c371057d19e61b982208617133418588390f7a20dc1c2838b095314440708e0f1ef50c2e42884c709a620e43de838b070e21043f9883b108a0bc41ab87f5057e208c1ac8371020219e440e84a904721ed4381876706ee0c2c449485189a620e43de86e71081212634887af094920e63de8839105120fe28b838507160384707873e90731ef441088390f7a0d0c2668837107e210e87c8f44907f145c40fc3850716207a41cc0690f7a2112413c6e3108120860a387f288930d5c15f4143870e0e2429c84490285206e29c890e80ab015484847ff815220223fdc38b070e040c25287b50e62329a3f8c0a912311ef626684c709a60e141c587bd0e3e1fc429b87790f6a1cc456287fb0ffe01a440d88010a22207e070848a903714dc3bc87b50e620d5c15f83590b351ffe3fd84d3098e13343de871f0fe214dc3bc87b50e622b1403488cc8ff7134c26384cd0f7a1c7c3f885370ef21ed43988ac50ff61ffc49288cd0a2e204e0a3880a8fff048c1c5838917da144446f814710291fee29b87790f6a1cc409186910626166a3f8c3850716247c49487f1125a143e322850f09111fc63f88511101a051c37888d08f7b133426387290f5e1ef426f8779123e143c28887fb12591ef626684c709a61ef429c8537121d1ef63d7872902461de448f89290f7a24b43f887ab0e4a01a44688f7b0ff73f6440688b306ae1fd61b782be8fe30e141c584890916190c07087d510191ef61c2838b07121b0c32290e70f6d1de61c5838701fe12923b2c3451ff91d4609a91bf01ed0a060eb82808e5f030c11442ab823a0aac06546f3810a2ae4053823d1ead1b2e4f787650e5d1a461c4838b0df519ce28e86bd0d6e1b4418c90ca8ca30b741708b828bf31d445d48c5f0c9631aa2fbc037235203ca005c36b0696149c005456d807a20aa2b3c56701be038c4cf456792fa03845c3400b801620fa2b0c00b10c5156600588748a4b002c4294481801621e21fec00b0a490f9e005891a8777002c348437d801624fa19bc00b12a50afe00585f68457002c115414d80160532006c00b00190a9e0058cf681cf002c073427f80162db2137c00b122109b6005890a8187002c06141b3801619420d4c00b115d062e0058ffe82b7002c1f3415980160eea0abc00b10d9044e00587f081eb002c3de406980161de2033c00b01e90126005856c8043002c010401d8092417a00cd0750da1)) (q (ReplayFast.packedGroup 6 0x2732020c0030a1e0e1c02080630dc6314422f848916d2314411e809080f72da40408be680c71b8c52d40418a3614f47e688312236134c14b85ab218e43b483485db0bb201041f2871d0e463cec385807f035901062a980b5223601f4041807b0872081c0208ad315ce11ec57f4041a2360dac1a381f7058e01ac797804100c633bc1204207816a27cc51a8a49015627342e5806b0b7a35220d6c9f3146a08f48a940dd8a722e7a040c363196901fe244854f0a722d6c5eb83651961000e2878517000601fc65180850e461e5c2f086e319123142001c0030a1e145c1c38081147e14f4418911b0cee2f3c61a836301fa117c05486cb0b321532040cca30e461e5c38e8f3b010a145c29e911b0bc215a464484e514923f645eb40038a1e000c03f8ca30e461e5c042851708ce1b8c2b48b6914b61394379407f8dc630fa001c50f070e000429e8fcd223618042c588fb16aa28fc5e7823d06ca029c07e813d0e521cb4386875519320f940aa8207041206b403f808101ba000c556458b8a7a446c28b8ca3010a1c743918f3b0e161e5c2c989f3047a162a2c9c54f09ca15a22c5c9f3200e29222b4c5e11171153e55c8fd91675153658280af1719148e29c80a9173d144e06f80e11739143e1c386e3137a14f4418911b0cee26244a6850f12ee26c429c91970a26091c4b74513a23602bc4c480e51301143e88d84d3131211ec4d044f586c603f4275c0e118a912ae64c8083048e1c8c3859152894b0e1c0a3847c8913029c0548b5a88fb28a41c386e3181a24bc6028bb70a723f64396870b02ce092c54c447b847a11ac42d44798402301222bc0a7018e1c143838f3b0f2643a455c445386b62cea225d077041102be12780ae8833340c34b4387870e053a1edc35b14310e1e021814b070e1ba452e853307b608c41c08c5302ce02a48cb870517d23cec09f86ef01f631a48128689042e0b4a1edc3491592092c1ed91a717d2465c62943db8dde31a21c3c6e914ba2dac299846d070d0f6607e85dc87172f9c0728ba4871308dc690438783da2b221c2c0fd17cd0a7e00f8abf08d1080629c820084cf0d5415f42018c0a02b42b440e5a3ca3f62057c2fb0ce9000620c836b070e00041c480af04020a7c420853308a615742b182670a4a248c49480e50ff6466c45e81a920510006057841904020a7c000836b071e14941fe86770dde21044948385117900061c4841904020a7c0008fc9071e13b429f907f224e09bc2f486ef12062454464887a84cf0d2c07340af8aa6154420c820107120d2c0738387124602bc36780e582ae039445140af8aa60e242a884190696039c10083871246099c00085f10bde21ec481808901c202ba1c4c389053d099e14f826707131bbc100829f0dd224f2133c41904020a7c1a5838708c6099c48143878dde0a7a133c5270bde1b4a07ac52301ea1b32116c6631d4d080622b82011e0608b423e835906e20f6c4418767118d080614f86e908ae000420c836b04020e248e1891f0896144c2c982fb0cbe194c276852702b2162447e8b790526118c43980db011202ba100c457053e1ba420c829f0402118c22d8919238623dc484852701ca144c44d4201883211ec000829f0a160e2c1c382010a8a19dc3e1838f19a61e6c3d6860109ea13b41ec84a508f2246407d88ad04ce449c8cd82f9055a0b4a1edc3db053d0806000829f0a160e2c1c38d2b040111ee23d829e88fb3c0c414447b8a5e14cc4148f03107511e648787fb10650e1614f852f07160e1c1c2426784ce456222bc6f5053d112e48f80e5113d0c2e0ad86dc81cb0a7c000903d01ca1c843d3830a888f148c36886cd063617bc2f481a907fa11e4061442f88f619020c5c6df0ff20c640c585010baa1b4a14ec2e906be0a721c2c103194e3f0c2554143877614942468371197d05061ab81430e6e05040e3430b870a0e2c282848a828700fc7c491071175050621788ba8003111c0a0814300020c2c2258937124e050c295855911aa1bc4499444b8282111c000830b08961bbc49e852b0ab21bd446c44538186223c48a845b10cd112e0a080010dde24a2185c30b1252050c372892686170c2c41385330d86142409186910e521b9416a8fd911790c2e0a186e31265000622381410286000418583890dd2249c78188d4871324b478188de86170c2c0a186f5126d0c2e376829f8286010a000c143053e000437a892680031f548888357112214ac2898125000214fc0fe842f0752071c23e8fa0853f0d5c448829f0286115c1c485050616249c22988d487130d5c44884570faa190c0a18385071612243d1879b07121e54781844b0c02235429883d887131f54321838b070a0d5c448845709121c7c3e28143124e11b41c4445791f2247c46684538a7e002a225cf03118d0e26423883a853f0d5c2958143070a0e2c1c4840d22221f5444885df0c8636341858001124e247c24484631c261ea2000c64f0b0a1a642a78385000215341c38687045a1e541b883e7055a45747908edf1e3e19ec8b487e11e0a19f414f819b2171111e0a1880f088e1bd440044478286203c0a0880d1e06112a1ecc3870712116c223430b82860c2c490850d11fd0c2e282850711f1050618583d90282106407f845282830f6418581410832114e41b84530dd22112229d1c30dde210220cc143029d) (ReplayFast.packedGroup 6 0x26c7d840d18a56466c12781b10309026e295809a802f01ec1b580d1002e01ec0a38003088a010c37780dc802f000c295812500f60d2c8e19055224e11143ea85e9002e03dc00381bb065a42fc0d6c2532389034605a848300f6051c001847301a2010c3778c3f14b62da41008c5081a3051c04091c303fa38dc3ea865b0a56449c82a8125069603446ef85fb20d2175c1c790251a01034689383370ad2422c3428e2500960e3c72083810af634448ab915d1c5e387c71d8e3d07a61a9200bc01701a242aa0c2c52b11310206236866080ff06143fb407b810201fc03d814f000611140d6844b0de209346288a5b239a2c6a0e2c083206106b6222853d049a33848cc84d3125e09a41038209035a09f41bb81c5112207fc18c85e9061509f6104824d04fa020c14d9031140e0b6c50c429b972a0b6c5eb427d95b60b6c57341c58ede1dc43ba8f3b0e1a1c2c0e280830e66031c22b8c48838b0f6c4f041ad841225bc13e898113123cec8d0408180fe0934001835700f6053c38184450de2020406ecc5114b62c6c4528b6881031f5432183570e06338489b808080ff01fc4cb807b029e000c29e84450a9a2bd40418c0508be28a4818853901520de41ac85990e0a1b7c2718b5c80ff000c1ab807b029e1c0c2228a29168e19ec57a407b81ba01fc0e28003029e01ec06e807f035a1c0c197835106aa114c1c5824d06ee0c4437889bd05362c6a229c7710e1a3f8c225c6f1137907163788c3e80f7000c1ab80dd049a01fc0a7853d0e061bc403d407f8006053c06e81c5049a24bc03f8bcf06b611e203fc14f000603740e2807f0a3a1a1c4978ce104d2114c4978269049a112c1bb876f0ee23cec3868fe304f9114e126831106b62624573829b9fc61d3c2ea407f849a24bc2298479125e0934670845304d2112c1bb876f0ee23cec386807f1fc625320e2c003029e0d5c3818003029e44dc3ea864301ba338412680818102120c29e892f08960a6c19883770ede1dc479d875b00fe294450c80e303890a6e2258b2d140e0a6c5bb444b85c20ba45bb435d86aa224214dc35d01fa0a6c225813c88f333845c689ab066a126406f82e90a220ddc61e87710cba1c34882847d025906b628780dd0de226f45b487fd14b501ee04083570fea296c5b480a717ce01ec0d6829b08971cb479d86770eaa1dbc22586d881bb053c0018bff08f228a460280a90a7a1c0c832832f06ae180406e899688f32d1c5ff847914511ac6298840510a51a465bc815a8d03056c6214329811e0082134c3350662260204dc68706e20d5c09290550d021f54888864f0cb6377c06188f1204a0ca4134809b038d1a061ab87d5233209b432786808d0f2de419b90830d03030c3428c428cf72294602466188be313a329c681018519061ab9055112203da2eac0870bca07322e5c60520391706175811c8b6717c42f580488b2714c4055860523491536123854c8b17092c1238a688ad308f41258a748a9f0b2431f85b28a9b093457a450f847a09345a344f58aaa399a275c00f20111396275864709c913ae5ce86451749114e1ae845289cb192c62d44ab8a6614c452444898cee0e3a241c48922c107760e881dd065911f623e8087010a25ba23ecb05010626aa1c3c6e90085000e001820b04962b22105c00314ba082c607838708fa1bc4634447d89a6314c10380a90a72120a105c387000611f41058a5d06d2146c7e68831028e180430489bf18a602a429c845f090631a42558c2d08de133462e851101c21f3458e83470362093c6828e4f083201b2255c45f0a7202a489685b90b821c1438387090e1e0c243cd870d0f161f6422683dd0c6a100c27183950bbe3fca241c92f1f2a2fa223ec00314ba2dac053836518a614e422f85c08417000c23e8c0f04160924564420b800611f46078c41070e29741af848316d614f48328c530c0202a429c820a8907000c52e847d181e31041c380a706be120c1b78be905c203f4252c29b027a19dc3968f3b00361d543b7844b8c02112a241c53d014e1b7c30086d718a50a6e1af82e101fa04f4396872b1e761d543b1876f053511f60018c41070e11f452e8483137e021428a8fcd0c02314c31480a90a721e7223ec00318820e1c23e8a5c8907051c1c3447d9f9a051c30089bf010a314c05480dd061240c223dc06b09a9115e0548a5087b733ac586438b85e20ba45d2427d929a33ac4d8424186e206c48e4809506a6049412081f70aaa340c01e8172848304941a9809523920cb413e81f684130d7c1ed420788d6117c60f400180021bda0d6c2f105c22f9a001c6eb000502061af835d13e5018e042845680071294001847c8083120c0854003870e000c287804101023f3441886090c0e06b426680630a2e1b8c6288c5b0152117c39f85990e3a2c6c79d88a1049e3afc67582d917ce0c3c1588661174906b6876867706d20d0c28b86e318a230ac52d85390152117c2cc8b1b068e228412781b105b2319462d81ad071640640d490d700d60e9c86241ad88320ac4012902f0b9e225a040c4d3010102461259196810314f47ea8fcd018620c488d83430102133c14b80911f6e307c5e28c270a720d8c2754091812212ac5868b1515ce14e427a40918d660d0c450824f0be60b64358889700d631946b980fd17bd020650c808118ca133c528408185c6))))) (q (q (q (ReplayFast.packedGroup 6 0x40407f8a0e903341fc6214815848e2bda409d0c70c1616bc234481185ea3a6a407c9f90b26293a406d17516c1202e4e487f31429170e65c91750b85202618484248a27144c4c080e3136d05e61b081788b8f07442e344198b561062402d011234603da401c66101ed05e617181788fe704043de479593d227c43a6c0e318c109ee3a687f304f644c43ca44338a6210ca3cac6f50f291fc63748c028f7b0b8c08e474d9e061fcc3ff87bd0a663f64394870d0e9a1bbc401474d89321d343f886ef22762c22401c6e90fa2311a3ffc6ef14851fce13d85410fe614fc1b8913102ee1b740e686070c1209fc0a547f3893209ec2a0853f06e244c40bb86dd0c0e18243ff834104fe1fca3ffc27b0a8211b489888030ffe201463f8788900b14cc283870b0f921512401c27b0a8244c424c87ff0fc520067d691a68fff1f440a547fd86da3ff23fdc2e11439055e29591111bbe055a3f9c6f50dde301c57b88c91331157e2af82eb13851f864f28a4d0bca2be2281c53310a909ee215827b1e06140c3e6c6ef16ad1e5e37789788a871bbc4fb45038a060c942154503885614fc7e4860105aa3c0c13d850308ca141c3cb450393f21b944fb427b885609ec271850309be141c28485430a7e3f242ac8601148a1a2e2188c3a84f710ac24c8f030a7e3f24300827b0fc2156429587f30fe21a2c3e647f78dde2e3a3f9c6ef16111f863f0823303561fcc68f8a450dca290a3f9cc3b0dca30e23f0c819161509ee215832504f51ebe37789b28d631bbc4f243258ab214ac7ee427b885614fc7e486011e06126413d8233064a06ac232853f1f92180416a8f030fc20d843588a4f0dca293213dc7af162209ec4f247af88ca1b9458985310f5d1fc637789ac8f7b1bbc3de470181fa0b9c38047ef8dd21bbc62347e38dd21bbc59147e1943a1b9450f427b8a6609ea3e8c52b0ab11ede3db8c3a8e9b140c2ac874c8f9b1bbc61c47bd85aa2f4a3dbd1c318651d9604387d08c5717842f289e682370bb408d45d786a6175a2eac2470ba9184e31586128ad30cec2b4450f86ce1d921a0c50f0681061624c818487c70f8c2424675849e19d2046c2db01191b4619f88aa8a17142c2a2427f86ae09fa0abc35102ae1b423d7c5450f861e6c05587ae8f6b1bbc5a447ab81c22e023cac6ef180105d60ba803d0072071a3b8c0250ee22c8238dc79d0095126621587951142093c0d883470a8212640a585d7a39202542eb44998a82052c215879511421c6c3da842b0f2a093c1a38369114217143db871b0ef206c43d58b9702ee126415d8d7d1a461e222e2c1b11c2e17123dbc42b0f2a0da445a8fcb0b5e11b42a08473049e1de438d8347036215040a580190f121a961258d9a8b8b06c42e286a48033444429580188f6b0b5418143a5874a10023cac42b0f2a448a3c6c6ef0f191ece2c58b5f015227da00cc0190b651ebe29890f28f3b2c7c3ce47ab868e33941c147a986d614923cbc5330a8a19743e18f3b0f363f643cb88e116711e8e7088e27032a386a3cececf032a3bd23cbc53311ea3f6459b479588561c6c2a0853f06d61b7485b814b22221e523c5c6ef0f151e563c481cd08da14cc37781ed0f1b1ba45b8478b8dd2318a3c4c6ef0dd22b3a115c24f116a060c1154779804a32343b8c5df23011d9e3248a568d2b1a5423447638afa43fa3a7c4ed20810e2e834838a8e6f14fc84b471f8346366a1c5c38b0c1515362a681c6821340d400781088e373c0c215467b814e19ea32dcda90cb6366a084d1a902111bde02586ed995a36a236bc6e916b11b4e02586cf8d9e06840c98ee28d9f3c3c0ca8ed68d97093c0d8834721ea38ca352c43b03dd18962a88e488c3340343098f250c323ca2309c6130c4a3c9a33dc0a916c119860938f908cbb14cc3f188f48cb7065c6c546519b36362c0cc8dc08baf07bc0fa8d268b8b385c84841f583ea16240f745c39fb22ce22c5c0ab014e29322b4c25d01be46ea1f7c405015a0fba287c6f50a1d15360408f808a1f1bbc3748c1489df2ed45d88397175d115e2778457144913be05480ab13d513061a68f4e893314fc2f585f1120e0eec7dc448d89de3292241c3bb09190036293800c88fb030c24044798d2a0b4a22bc0a71689114e76983288897422488381f6871706d40fa432983621fba083c10706520e2c5dd41db83b629521edd0c70dbd041e19483da820b041c0828020886714cc51d43f996c202a44fc43db85e20ba45bd438b85da2dca197c2e7150d0ca6173865085af097c16b430b8be617b402442a587e60fe421a429b8866130421b427d8b861714024426981160ca2104c5050a0e28f20bcc1790549076e32586451415073637486ef14c506162a0801702950206008800501ed005e03d81470102005a027c8f5014e461a00bc00300f614ac89387d50b0a073400b81c7024a0d2c027858b0ad2076c1b4801906d2030c5f2404f800601ec0e682090a56449c00b81c7028e010c67a81ff030a02a47129009009e366a104c00300f6051c0e68017038e000c03d852b224e026c67a848323d1081e33b80e4839b000c00b81c700f614ac89381e704a6177c0a38043046201f404d8081030a07fc0548b0f018e0c4418487070e96073406ec6ef1635005e03d8017028e03720ffc6ef18a106163778a5a81bb000c295807b2336) (q (ReplayFast.packedGroup 6 0x14cc12585050a8a1f0c3e48f3b0e1619b40b386e481f303e43ea8429088d12ae29784aa894f1f4426b44638e6e085c34a43d986c60f62152c2a50b9d116e2e5850a85831fcc1c38be2846f11d4609422b8d720a4a0e7c1b10bad00ce019869a809f14bc38887150f5a1f1c25384e108da1512005c42b009e091400581cf0cbe05b42a0814b06ca166c395871501fe08dc11591c8846f0dac3ab41cf86d6114432f816d0a82052c11b81cf04a508de16086e9046d0c963748a1e803f0ac417a825f06ce0d1436e801f053e13e42098324809f002c122842b0a82118c22d814b06ca166c395871501fe297c03e804f05b20472027c34520da08c4027446388c6073211bca4f046e274a231c66908b5028e05187fe88b7127c2a084d688871bbc0a841d5868a0752192c28d03ba2cf20ffc6f51f09002e0c2800b01bb1034051400b848a10ac00583250006037432f85fa81bb3b0406e88a503fd0c961a280170006253411e818513c207043408753147d002e005832484671ba436a400b8856002c12241ab84664072005c27b0a7e002c781849906ca14cc3f191231572029c0d5823321d50c962158f03064a10aa11bc2370da10c9619281cc87b314141ec42c18a12141452b41d5913a446c0ea846309f20b02122c24513d2149c3778b2f08862cc42848f03165a07245944443848a1bbc597852713d2470c5958f03165a2ca4189c47701fe1414299812308b615142ee87c30f8a0c4c79d87ad0df6110c54a4527848a1bd459241c9839245d2122c42b048a1ba432f85271e0615045b580ff02963c0c5b5836b08a20bec1a2812508da150c1b18b4108c60e622a1c5dd09c21e54326866314be03b433b86c1199e0a4a293c6e913f10916122852701461f32293c78d0cd2150c2a085270ab2052c00b86ef16ca2d7c2e8850503931c9c0e447958a1214145b34187830e39e23acc5db0961091637a87b483b309144b041d783b2075c21a475785f6451a2e5c79f227d08d611a85ca8e971d2c3778bac8e9715041c347478dd2261237bc64512fd09be1378f4481df03bc74d46d58dde270222ec45d015611321b0c361046606ac29880ab08ba40743ac875709c61ee40e4432f865e2a72221c4430da91b4622e80ab0f9e0722340c1ab0da1197e32f87d51fb915be2b78f648ccf0d9487b4393a0460e4a327c6f70c4e32a227ac4f508fd175621a8fa5074e20e22adc31b1f5113ce279855b0342064c772455b9d8e066c74e44f39e2a3acc0ca8eda890316ac024447d89e613e43a387f888d31d242ea44478512071a217c2f504be273c2e48cfb0b4a11a2098c51104be3a6c14780db0c8604c21ddc0fd05ce33e2008c011000a215a07ac0f5088e17a42f7865501860ff21c9c393223a10e207acb6f088e03d4332860907f9003600685e90bde11f41dd8657085d00362938a7716de003433386090901139e88c901c84db181c30480e683730dc48cc84e704da0c6c2ad80c3037201222adc64f1f75139e2ad86090d010b163b784e705891d1e1be86dc82eb0d5c295911502e91a468a08faa8d0f0dc434384ed20ca1b74303869086ef14d43a342bf86a20afa16fc24905be0dda36bc1a9066515862b083c4811314542f2808910e24384644468b83521b822ead0b103ed170e18387fd0609158602d85ad1f0608a2031c51500c510ce0928353065105b6051827b0a821fbc3a5879502da175408680fd0866158417d847308da205c2e144338f2a19b4395871501fa0b7408e416d81461d2c7ee87ef0f2a0d2413d854105f2469c8128689086608c4300820b08e611b407f868b0dae085c45082d30826339c2e1846902da1bda345c3650bba138c284868a8f2b1ba45224793a06e1fca2e0c5c1206e45d23a5c6f50fe117ee3778c3e8bab1ba45ea45c38dd22aca2b0c6e9172114b608080ff1425118e17a8689234e409406785db1025106e8a787bc84df09bc38e435d85d20cc41bb426f8f5a3d42051cfdd08c610ac13d846d0a56158429691110faa161428385450f8a1e4c051826f0bf6174c1c786af0dde1ac404387e084df005c283852b0ac214b42a287c70e2a1f143c987c30f361f5432191110bd609bc82a835d2106026c3488795071e0ab420d85931015106e82a91c505f23f6c16981c708264042137c6ef2222177c5268af90b2601f40688542814709ec00b85070a561584296846d0a8a1f1c38a87c50f261f0c3d691110faa16142ef80ff0dde028c2fd85d3071e19dc25384e9083601f40e3822b81b60462051c0170a56158429685450f863cec54a80a301fe17741b2836b22221f542c283570bd608ac2e185d104de0ff482a835d2106471417c82ad1fb60b4c0e38413100908ae092822b06523f2c483815c8ba345d45af44639fba10ac283827b0ba2207c29784630dd215143e287930baa18ac4f38a4f010e2be22eac5070a5e118c2a287c70e2a1f2438587c30f36274c26d87f30146287c115880e8ba3141c13d85410a66118c374801701fe15142ee87c30f8a0c44184836506c63cec3a58a95101a20842e885d515d917461a48125234e1a2417c902508e6174406782170a1e0b4c2098ce702da1bdc2ea8a6e8ba317542e848218baa1f8a406c80d22ea2f72406ca95014608ac406481f8dd229722e1c52f0a8a1f0c79d85c28dcb2f743728bda9037) (ReplayFast.packedGroup 6 0x1504063846d070e048c086810b2386026c29587d5222211145bc9083016a190c2f5847302b60e3c1f3813b01ba1d343db80ab16a504ee7208e0b094238ea085c0191e063f740918541070e11b406380170276042c4fc8a1f13a609740bc41238032031c7818fdd002e150417c90250d12200445090c322f6048c2a0838708da04fc4fc89d3149e0bac0558d451e5638ba09fc46d0a5e19ec54a872d1e761c2c3e184db0d5a151209dc8a1049e073c0b641238faa444415680e6818f00647ee8349018e026c295825322d23762063c0c700323c0c7ee8017069209ac2a083870246287c4f389d304ba05b408082dd067207643de81cb0a521c4c03e91ae824711b4085c10b023b040c1b184a70d5a1772085ca9317ba03fc2e040cf91ea029c1b284e6818f3f7400c80c7013606b2063c54100323f744008231223613dc27683490d12409417c8f03002e14bc092836b04d615bc236838704a62b440678607042e3e9c02482d301f6104c0858805027601f408e80c713ce072c4e9411d9626072c55e40c78152031c868813e821715040d986c109a2160423a87ed02d9039e781836b238a0be416781e705a609940e384130c81034688d84f70726134486040a380a2042a00cc42b023a039c222836b04d63f743ea91110be200640518123049e06c421980d102ba2f92091c11d016a039c24c8019021a1504222847308da061437781231049006608e80e71fba44442f585f106d60ff40d381b10c1200620d3c11d01ce3f7417291110bd617c41fe8541088a11cc23687d5069609ac83491410b5e1eec02581a70dde09da0d3c6cf07021e72091c0a9014e2d7a073c11d1fca07fc09181a708fa1ac427c846d0faa1f443218017021a037416e81010e9a1bbc1238a4314aa039c304838f0b4a06fc30a8e7721463a020dfce7f070239ca0d3c12303fe04741a585330dde3f740df8bdb01ca140c33b81a7189506fe23687d1002e14cc1a581bf039203942818677034e2c5a0dfc1bf01ba2f4a0e4c24706721f54321825d194e27d4394807d0eb6071c06d91ba837f02a43ea86430e9a07245f084e101ce3f1c3048488824707fc09186b109f21bbc52689f702eb18141b0412383fe3f9408e826b02461bbc0e681750fa202d400b810d037e2f6c5af8b1104ba0d8c6538103014e106c39441bf88da06fc1198ad6837f02a40918339048e229459f825d06c6329c08189f50e52328470181bf062d07fe103811d04d61bbc2368fdd01ea1f54888858502ea0b541b582370696150423981af1ece377c025838f0caa23c415a81ff05ca1b3c13bc0dd156103d62a082d501ea135a103c2070d6211b43778a4d13ee091c05586050da2138c21787a104db1c3c064420785aa12ac7f2811d0dde07343ea91110b0a005c236820715ae2c44119c6050581081e236820716be03fc0f68365088d081e23688a5015203740e4917516ae138c39685e90dfe24e41fe41cd8f5e13743cb41a784da0e3a08ec1cd023a11b40b68533109608cc3c481ed0f1a228412781ce823b07341b587e30a4a08cc1a481a7002e04743c441a78a660b5429f8207085104760b0823f05d611b40b6852901fe047415587110e261c5c03e8f3b0eb61d1409d859b22ea069c06d830f0a161a9c13b45258a6611b422d450b8dd231620bcc10102f1081e10386dc8837328489a438981560e220bcc41b02f10b0616084e303910cc61988a4a8a131bbc50543138dd228345d1831317351416377898289f31bbc50e44dd914a25ca23ec6ef129d11a63748a8488c71ba4506431b86362b5222ec7ab0887037c071899482ef05dc303852488630d8c1af8bba885f14c422e43d9a16a11a2192c345085d0b0629c843080330d4c00c427b88ce1bca11dc5111c3108de18f847c84171d440364019824a00620ffc3270a9d062e0c586d883b328340b089d281cf0d5c88885e901cd075611d81d882af1d942bc89dc81f3123c1d4401f8e3e3702005c42b003e09ac005854106d219d407c816d110a3f7207cc675049e073c0a540ed86da060c16b404f89c23f1a00fc541029e1ba400f8fdd1e060bec2a0804f01da1e94268810d08da01ac11b404f9fba007c0278f03002e03e40ea846d02ae2f741898be282af1504336872b0e2a0f641608ac281f315040ff82fb03aa3c0c00b810d064a11b408080f90dd2274a07cc2e31f19013e32f801f803e05b400f826b00160d44027825f06e211f483081571fb9013e00f827b04d6002c7ee8157035e206200fc44301f209ac005854106821e241a281cd04620e040a5916701d2118c10580ff094e10a412f801f167a19dc06d804f0231129e3c9866c88c715041a0878906d20d147c3853f08c6084436e8429065a19dc1b182e301fa19b412d9100888f1b6c2ee44438a8219a426b826b001a002a07cc26b0016150407c81cd06820d141b4838305620b6421480fd0e7219b207cc0f90a8219a426e44298dde1ba45f74167867e461409940f984d6002c2a0814f02960d141b4838305620b6407c8669098a297c3f18789000601f42368443047e0aaa07cc5410296053c0b380e904d6002c3df82b119760d141b4838301f210a40e6878908da092c7388e2501fa02a437244298a82129a0b3c34504d6002c1b48383056203e42a084a70f1211b435240f9889e03e40e6878b0f12))) (q (q (ReplayFast.packedGroup 6 0x269c0ec8069029108ce1f789a10dd6263c0ec88310cee252429b80ff04662a5439587150dfa3d444cf8443099e2692221d15112a910de8448b1887df1bac4c78f030dc62692188c2d502e908ce054899c82eb05d45d78233062201a45e5431182ea2ebc1198311028e261a188c175175e0c4459a86e3179208cc4188bc5046620c433b8a1106ca10542678bc2862305d45d786e317920c4457288a1015e0b645ba80df1a363c0c7db43118a2e326404185e3048e1c740b38f3b06222f046758a1082eb05d43758bca82eb05d457286f117920fbc59a81b901362efc4c3808917810fbe0ba8ae5142222945e04175942208cc3788bc9088a05d45bc8bbf08ce14f40ae8685166a0fbc5e0442f8256159c0aa8b8a848b1864122842b8c5a189c77d441b849e0d1c1068d7d0afa106a0c3c25f06ce061a11fc3451021033e16a8bee80172eb4068800b13060d0c5d08f450e3a3cec5cc91751d7e139416a8b7a8017033c0a3800a82c306f411f8161222e3a8220dccfb0719037606e841b159d10a607f810114290c3e187852d179d07fe4e08649137507b6371895c839f07b417582ed039d07b60ff81ec88371b1406e8ac10c962a0a0ffc2f303fd103e0de80870106266a091c0870246020c4c843fd88ba110c4bd43f981be038c4dc43f79fde34921edc3531889021e042808701190e4e10089b2871f1bac62343879b92189c6e041ad8c1a06b478d86231e2d06b630681ad0c2e3c520d6c6110c19031e06381ad159d0d864ac8ab5156e2a5c23b84a8868317cc1a0435d9d32430c8ab85ad107210da1a4c5d9086d0d061d19020867b012c89e8d8a86733a6419bcff109a642ba197c3eb1ec50be617c832e86630a5412f830486570c14469830686470fcc2e7431f86de1a2a18bcedd032a064a160c2c116c6222c43f40ef869a05a4077431385de0bcc1718bba861f14b407e8a3e85f30bc417782e115210b961008bf285bf1bc43758a62858b1b8c60042c196c636e41e88dbe856b1b8c51540ad815a43bc33342ab86b60b7a0dac53d064606c40da83db21950a861e290ed0b5a006a143c677106107c628e87e483b7462c28741d58dd61bc4618410b8b7216ec55141039f9a3dcc418408d9286076c0468967020625cc03486e312e9040e04689671e06040c4b7408d8de225cc0ed853d223607c44b2896f226225840ea808d12c633843758974811b03f408582c5011909de29c885483e3076c29e911b12ca0d8c29b8ac51e761dbc375897519c2258c072835d0cee05b40ea410383b614f488d89650a6e3f6439586fd0206334c33b8f51099e25b20b5cd731b5a04546af40f194c6178452140d182760342049c96b0bc626ba02cc62b13ba178c522402584ee0c7c1b4838304ee00942ef832b024e0c7c1b482a10ee22c840f880931ff20a1c243849b00b203c4057816b1fe221aa078cb21012600942ef832b063e07c4093812509fa3cbc07881990a42155c63842a1825202c413b81250df2323213bd16704363f320ccc6bb0332001424341c38386121c195831f004a177c8bc41998d7620ac6418c77033231e212ec2d500f5091630986190c3e18c4796423987ee00d41d8400b801617e211bc00b143508d60058c368467002c5e342098016294a103c00b17ed07fe0058ba883db002c54041db801625c20ecc00b1345073e0058aca839b002c61741cb867e0a820e4c2e101fa0d7c11c80a70949071e33b816c833706840cd8e9e83273b9c76481931e3106fe89783408367017c0288400819f033c5c141ad8dd62a720d3c1b1236e3d7a0c2cc67202905ee20a840f0d3e03520bcc57d073905760ae816c82eb147419b416d86e2432a0aec653225d056e2c185c8827f10143b591a4827704ec5028645141904ee3238766823b093440a40f5884e42d2073cda9017e351206ec0dd1586191c53f40dd8c8a192454240d183b6298a067c6eb1759031e37186f1153d008e00580228087002c021404f903601ea00cc3f90156029c527400b8856002c00c80c7019e11142368499009e150406891c30d0e082412280b5140612ac2398a05140e280405584050b2611dc6578cb30ed5031e06780d1018e0344067804f003209144eb81ad140605d44fd40d1809e006428440cf809e0064231404f81a20614067804f16f211148e180190a821a1c12280b508da11cc0538fdd0a56444419b90830d0a08f41c78e2507ce34447ed813b01ce1532068c0d1019e031c02740d1819e3f743ea86430032091447a872d0eaa08f40538365009e470c781801708da05ec03e81c701b6318456c82351725013e02780cf1fba1f4400b801901ba1fdc3778a83094e03d45bd404f819e0064122804f088a1fdc23285070cb9013e00c824511ea3cec3e1872d0eaa1ca438680a706ca033c29980d1227e06ac28286010fa2013c00b40d180321bbc56f40cf8a82033c068824f036222840a585d702d9034600c84690a66091423681ec819f00643a58f03000614cc2a0813f02da033c122846d08b61d1c2948469023a056c068831282b700643748b7c81a30be4812880101a2085c268806b08ea1bb2067c0190e963c0c001813f0a6623d4053823d1e76033c3e18601009f0e3c2368677009e151209fc0190dd22b82091c33d15e1042e16d8330818f026c7ee4019885600647818fdd002e) (ReplayFast.packedGroup 6 0x30a4096807d03962c0c1a380d516a20da412781b11c6632340f7815f03d6096c139875f0e32130c08d40d58022026c0ec80db214240f461480e5015a0bb406f81ab027a0d9406a84c31859036e06d8b8b038e039606d8011027a026c0ec80e5099e10ba072c13d03aa026c0ec801113de137c0d5813d050e039206dc13d00d206ac077812f05f604f404d81d90022049c1f2807d02aa036c1a2873f0a7a20c41b58fd50d0a328c64c8451182e2bf42e3830b0982112c2a58434825f026c0ec8011024e055406d8345027a04bc0ba825f05ea087c418412f8136076400881270e7e03f40978fd90e561c543de8aa0825f14e460e4127802204f404d81d918523d140708733061a0c24581812702ea20c433b8415185a3c0c05687010a723092093c41716a20ac41188beb184903be09e84cf02620bd412f834501de08fc24b828e81df04c433480ef05620bd412f83670022026c0ec812f024e036c14581cb1606077403585cf109205ba097c03903be025c09480730a1d049e0988ea70cb20d1417a825f232203bc33482b1027a049c0e68c1a824f0bd4008809b03b221c409780851606036c2e3823f045a143c55381df015a0bcc64a40ef827a04c415882f504be0d9c1a28011013607640aa83e501b601f4753823f23221964103835b01de07740358129024e008402b8858840f026c0ec801107ca01f409e81cd8a7a20c40ac86930373152c2ea41318136076400881b901b605540ba813d0cd204c43958715098630b444684cf015906e609e84cf098620c429e8519068a411432c82630c7a0a54148849d07420e040fc880700d606e4435842c835704f4008809b03b206ac51c873f1466133c0e3c6e3015906e64188fcd0b560dac1a2865904c60a441c08b2119a106ae008809b03b206ac4ff86691466038439989db088a04bc51741ab8022026c0ec833b13de037c28a812d145e111404189da802304f4034801082bb08f42bb4011802202b438e8f3b0dc604c651c8c250a723f648ba815d02e9004609e81ab0e3a3cec0dc823313fe04f438e8f3b037208cc39087a70e2a026c0ec8a390686071c267824105f6271410389c5146611dc04d81d901c20d1403581cd0232097c753813101f6004464b8e790426061a120ca3308ee0bec1a2809b03b22714103806b039a0d9c12f8ea70262325c0ee420785621fcc0ba41cd893e3ed422141c7813607643218663039906e6781800283571c7479d813d0372071c0d58207000608ce65381d4840f071c09e8721037228d404d81d901be1c5449781751f6a0b7408b41d5925e05d20e6c23b1465071e0dc813d0e421c5405686e300d2046e04d81d9185a046c07f8a388373026c0ec87210eba1c7479d82d502ea3c0c0568569027a190c3238d4114723afc61241ab80d204f20aec2d51859052e042919c827b052c04dc1470136081c29e82af0dbe026c510809b055e081c86585ab0cee0574092813d03562bbc1a980950652152c31f830b0baa10d48448c8a8357026c1038bf30a7206e45fd82470dc602b4898892f002e05d41b180e513ea10545bf807d14be2fd209ec09b17e602a429c82af040e432c2d58601037214f40ae8529024a2d0c1b2813d0e5a1d5437f81ab15de0d4c04a91c9038e113c2269069036a100c21c81f7092242220e3c53d23720a6a0a3c147008505760ae80428373026c0dc415d8136051c5f88a2105ca026c0a38bf1144244bc3008bf3015214e48d287a10e623f648ba815c83730abc224409b8136429437880ad0dd60dcc26784c9038e01ea04dd0a50de202b4497817503720dcc264867300f607241708101013628bc086847108ce39f204dd0a50de202b4497817519c219cc17084cf013609341b9844507de095403685671c9906e604d89ed013642941b986eb0de22d4413b80ac82bb09740ba409b81360dc485290ad08920fbc0ea409b866a0dc4852809b14621bc437580ad147206e42248a2f0112076204dc09b06e2073204dc371214a026c13386eb03aa0cd4612892f02ba3f4c0ba85f31e7609043b78f490555026e1af824d15f61bc43759031015a2c0c0dc809b06b5073685289db04ce08ca056c0ad03b2090c60c8a37053a0732056c243146e07340a380ad17f10a760568bf91f9a01a43008c310686148c611424386222fe412186eb1861090e51b8c2306222fe47e98f3b0ede0d7c0e6844516020a741218b89103a0fda188c1cd00d2308c51b83111d7e45d40ba82d500050c46396870b146e308c0548c2308be136c552413d814e0d9465c813d000603f418842e585ca2d0a155c2ab154d110e0ba810d05c635a2207c2e316e510162098fe686b7103c4374335866a1014021835f0dd60d6c0ec8f4908851016021833506e624bc0ba81c904ef0524497817519c244dc04d8b4d164e09dc5a543358de202b61af8c19015a076419a9003184502b62238c19039a0dcc22d8b4f0a7a005416a860100f6308c29b80ff080a1154056445b983207341af853d02da419461186930c0e0754126903104fe044c0434447888e2d3c0e681d506e21122223c17503920732221cc1b1472400c61243ef8dd624bc0ba84c9002e040426782e106e604340e3809b0ce6111412682551cdd0d6e2648017099e1bac0e3c92f02ea0d6c51c8c29039210540e38b5084671bac51c41d98466)) (q (ReplayFast.packedGroup 6 0x157c837823189aa03746d841b986a604941188043028e0a540df836d2196010c04a812503620db41a98fa70b560c2c0dc438f836243d47af4389899a010a14ac147024a0d4c8428231037e010c0a3855f060e0d4c1c48c8b0ada3cbc14a43898086051c2af830702f20e742c38295899a0a521bac4d5018d0a560358471057d09d61a2829482ef0dc40bb4013906a004c13a4373872244a4251411fa2ca047a03cc243019501c603c80711ef10c4e738862d1ce5066e79a83e483270c4c0cd819286bf152c06a435ba16e20c412b433b86c632c219ac2e105e22f6a198c0fd23c50c5e29c80fd0e723f62189c3171d690c4628c84cd092a123c24987d6839b37bc77480bd1c4105d60e68174861b146c2ce4287a0860a1a17fcbad0de22e1217dc0a701a10be65f786eb17750bde60586eb18c50b062cf82c085d712ec87642e598b21bac60342dd86620c1a163cd5d0472356215fcda91b4a09046d5422b8d7e08aa153c53d00361b7c3578a6a853b17bc1d3829d0cca230c2c8428ba1da38548698f3884ef385487686e083ff07fc4c240938de20e3a046c08d0bca024a062c0c50db9097607080e31289037e4dd80df049b2e8c07089848493026c17f42379e1e3c1c1198f0a846b278c68c423183620db41cd880284130fac1f484d4829f0d1c8d340f78632423a066c36d0362385a014c42521c2052a011c0230a96053a011c14f0046134c18280cd0052046c6d440cd809600ac0d8823106e20822014c0290462113c06688e8805309dc01440cd819a008a014c0230052033611b84d3023500a6011802901820ffc06686311bf103361ff80bf1ff218c47184029805218c46d540298462113c47480f70ef2008c0a783e91b4e01c426984c70a8e152403d87c11ad212846d985a519fa41fc20582a6804708c403580cd049a0a2c07b8235004623a46d490b51b4a09041168dab208e369a011c14905fa008c11a806b051603dc126834f10c60afc124825d1b6e1f046b782c7015a00a407e8112858f271c07e8a8884bb0afc124824d04ba096c55442bf80d6093414580f700460bf411a834f10c60afc6db87c104ba35ac5d880fd14450afe035824d051603dc11a84ef057e1f046b780fd144602b408942bf84ba096c5fe4235857e008e11a802305f908d6145824d019a01ac6d4825d04b608d215fc06b0516033426783050523090c6d4428b88e209360a780cd00d608c4015804b0362152c1264277839e00aa126c1490bae025447441cf812a0522066c04b023608dc264807b06ea01ac11880cd0ac2096c093854b1b7905d60ba8a8705ba29f20bac2eb081d054e1718bb281ef08c405d80f702a6052409a816f039e0bf4073811502ea132408641cf809600ac1b882310362054c07b82250fce1f7c0ba80bb22d6052409a816f022a039c67284d30d7e043c06a41538046054a0bac1751add054e11b82fd01cd03de182811b01cd03361258a96814b06dc0d8809680970934145402b8496091c1268a6480532a341248bb480030afc00083fb1af100066bc82bf0002131c7ad811080030afc0008ea507d635e2000c2c71d46012c14883b501aa000408880291ff23792014c2911d5200a415d8dea805300a41488e951d5215cc63a4001857e132c262849f058e0a441da80d51d521654751804b04ee3844023863b0fd61e0c3c38de50cfa00bc3be8e9502a6019469f802300a203dc0e78e631c8e3a8401580cd0606000414c80a484ef0afc24f82911d5216547fc8de51d6e1fac3bd804d1fd63a5413b82bb087a3aaa163c2bf07ea35e215fc2bf1af10b0600e82a30cfd0afe1488ea91e56012c12082391d4612147524291a05a35e2139c0050761099e74786271d2108267ad91628083104c37c804082c3201c7de8c9b1eed044e1398a270522082429e816113be09cc4e5826702260dc41cf8a17058e291c4f882570711058613981490412147c1398a2713960bbc0de82590de20a4452a81d506ae24bc50282fd02c109ce104827300d2295a139c2730dc62952139c9cb041220c4497809b052e285c52884d3020209cc03585651ae10abe31c848085570b54575429d8bde1634366410b821609cc563429b840e09cc4e842918dd6295a062c4190dbd021604280a908aa031438287071e761c34147c80919d50a2e125823d14e106467708ef103223ae2143c3cf0fb509de1e783b880230f7400842738b7a004212ec4610021096e22c8010848711ac008424187ae004211cc3d5002108ce1e98010845b0f4400842138b7e0042103c5b90021036e12f80da830f0bd40c341f181360a820adc5a902b507ae2c0823883bb07c401141d9857e008a0eacce10045073617782e905c229ea0e5c07b00d2000a04dc4c9013507267748eed0c463baa0e3c1c9008506ae1a7814881cf039c6ca4175817e34f2077cda901de35120b7cd531ab602fc69d415f8faa1ae428e857f0a8e3fc42cb86d881cb00442af830700d603920aad141079104be182811b025d04f62da85a901a904c60728010825f04bc317862d1dd104be78786331dd504b65478010824f0edc008411b86260be2077c0bd1a6103966d491391b49036e17b8b1881ab10041608010815b0e5c008409b9e06053a008c01101360522008c13d00d2004409e809b03b2039405680db0676428481e80df05da) (ReplayFast.packedGroup 6 0x6c41278369015e19d46be8ce4854702d48ec86cb049e38cc2ef836919e219d214dc59d20f602ea11cc139013d07e61638237182604546b882391ad9058e0b191d90759058e8ec90090162441c186409f813e0b5404f814d01af023c26c409f821a035c04f84b90136023c1c7805d02920c141908319066610dc338410f883e1d2206bc08f013e00ec1d8855501ae42d421083d3021a12e46848e2a82170f541e4409f9f82347406a408f84160e242e78389027201ac04780d5012a0a82047c38900d604e40b1808f04863702047c389012a01ac24a81f9027203ac0478381013e123c087824319020ea4085410f9d5e042e3108164813f104c1ba408f871201ac09c8163012a082c047803b0826090c14d810b1add023e1c4806b03f203ac0b18147011e043c0b28849091e07bc280809f1f31023e1c4806b027203ac0b18c8d053618840b2808f1d5d0a6e6e08d9d018234d2145cd6f1ae208e470a8d6c83f304e40fc84950926082c0a491c9100e0a2c183834f05b90a2e0fc849502924724403816309260e24035820b012a0a4c2af828a83f312542498389041607e414d830703560b7214dc31102c60e24035820b0abe0254145c2a1046f36a46d382391b55058e1c4820b0b0217340b182de8407080c11b410b821603fc14d4203840608b41208f0c84073c2411c8f0482cb04e41218dc282ab07c42e7401d803a36ec6e4858118423e4c002805b812a0ec200ec01d1b75009e09e841d05d5007602d80950756016c04a90891b0215d425b8d73096a3744256809b0462127c2db8c85085a34dc7c180271b1e0dec00e873d0e6a059413582031b9e41440aa42038d3a0b0202dc7d31b1e04e41398dc30416124c6e7805b1a9634741df8e151ae637446e682a30d3a080c2208bdb05162d7a139c3c7078a154413943d587aa08e41208e5487ab39741168e58858f0b1c6ad4335866a301c1738bb285af0c1c16b830487a707bc09e90b4858318dc16043d18dc629121e7c60f0c52188477e406782be019a1afc01b06be430a1e4c3c91cbd0f2e11c8e888793396c1198e5685bf168c00d4075812e027403a83b6851f117c5124129827a04a47ae414b82961e443cc8f3b0e4a0a3a15ac2df056a28b2038cda31b8e030469c404380e2010a1adc35b00850c361868042854f0a9c02143118622010a0b0c16100850ee67bb8042876f3ef402143b5a206010a1d9c6d70085072e0e5804285430a840214337866e010a19cc339008507c60f8804286830d0402141b5836a010a1d7c4490085040e08180428037006c02143a18fea010a1cec70300850e5e3398042871f20c402143539a82010a1a4cd0d00850cce62b804286530ccc02142fd8fba010a164d04500850a46810804280d301a402142699f9a010a132cf79008508c629d80428417133c02141f7898e010a0f7c519008506fe2698042837311bc02141ad8a92010a0b6c51f0085057e28e8042827b146c02140f9808600542e986d681d7151c02140e5808616bc28d88950692012204ac4c30085023e07c9106811736646c3804d0b420602030c0430a36168c8ae8f310c1501768658042807b010c28f8353007a01740d2806118ae47241ed826901160994219408b808641642a8854b027a0ebc26683b280c3010c02e8353007a06c4092806106da0b243308269011e151c075405d80ba00f40c1806186a60494045405d8086051c01e818302ea0bf4029805d00c20d4c0d891c91b4e152c609809509a606e41168da4812b010c01e805d028e060c17e80532392152c609817500c2369c00280e5012a08e47ce8daa812b010c072803d00a647240a38183099a07f404a40e5808600f402981470306152c03080e501aa057c04a40eb8fd23ee2047c35303620e3c075820a8117010c0b69121065100f6021854b072e023c0458147007a041c1808291012b010c1808107098e01ec0868d69020203fc40d81510dce287a01ec1ad03ee06fc0d88353012a07bc01e838e837f010c0d881f7045e133c04084c9028e134c0d68397011e0d4c11881bf01a908c61e58625210a3d7a0fbc0430116051c26984cf072e0d4c62b91c9216a07dc35b816c83ef010c26981f702ea0afa0d6c043072e022c0a382fd035a1324269810d04620dd61218c128463010c04581ad09a6051c0ba82fd072e06c411781f7057d08be02184d3099e0d4c0dc803f012a112a0fbc043037f1acc0b641ad835a08bc2b68043045e06b42e78147099a023c1a98fbf036207dc6be81be845f010c04581ad0b9e131c086814705fa0e5c04791c9045e304a0d6c043028e022c0ba82fd072e023c0d684cd057e3cbc1ba41ad8086051c045817505fa0e5c0478353036208c40f081df18ae0204278803d004206b410c8660846317fc118439781160d4c0928d3f08a60d7e0b68042852b3a1c74582331d1d09de1af8042811f023c02141398a96010a045c0430116023e1a987028117010c0478147029a0c1c1a98c570116147c1ed8139020a11e209cc04306a6023c62b814d008604941a9832904ca14f40d8836d1f4e051c2a5912f027211fc266848f04ee0392117c46708be30ec3758bfc8373010c26784d307b1023e047814d925e010a047c1b106da0d4c0a383070372001c00280eb011e00f401881f7052a17cc058814d045d0a562ff83070c4a)))) (q (q (q (ReplayFast.packedGroup 6 0x412013c01d02aa0c1430180951f060efc0138139016a03740c487b30426194405f8d9c81bb21dc128401d82aa3e0c0f883bf1a3a017c00e847a80bf0efc1c7402786da0b5a00ec30506de0b5a002c82f07c63e0c002801d0b5a037c013805f09aa03741c0813d1f061354687835d04b20844004832a81bb0f8c7618f831a1e385409e84b280bf163c8448cab0ba9009e70a8027012a0d22013c4270566017c70a83e31f06343c26a802721460e04645834d0ab6092200ec3bf00350016002841f1f0604f406e4005800a0f8c1ca83cf003900167c183e32192062400283a70b1e343c71180f5017e0cf207ac0f5004e07cc02dc38f00550016159800500b6385206fc58707cd03761f18009011e13648448d0f096502ce0598ae9000206846ce40b39af636ac0cf8d9480171a6417f8ba701fe1a6400583890b9e081c1218e8f080a3702053c38f0cee09a4300844f141a029c5d38b9b015f14dc05491751f8e1cb42749108814f28345d682d516fa0d8c5cd8ceb01371cac38a83308017051c03680df001217fc00581391cc2117c5cd400b81be00244c28bad17461444005823d141a0bec1b2817b174e09a41c782d50c0219dc3418b7c80172cc40058b7d028e03440988b9b1746144422f80a90b322b8412781b1068e0da41c788a1057a406406e85c50331002e00580d106c6051c06f8b9b0a721c02049c06d06a61b2412580011aa609c406f86e30015023680480af0df1021e0c28087070202cc04d8185028e04e400480930b9e0ffc053809d0416020c04686271a6d029e043809b0012173c0fb800307fe06141c78269016604e41278ff1040605342c1822b0c9e03fc0538571031e34f20a6cb590dc62d5a046cdc31a66020c04640b3813606140bc826881370024043818504d2026c1278203029a188431685bb16ae0d6c09c8dc3045602cc0538e3e829b021c0c28203027205341c3806b04d201bc1c0822b029e10ec028826701fe07dc001414f89e6189c369414d830a021c04d824f06b609a204dc1850126051c09c85fd013a082c041803b1bf618846fe4093830a051c4d686e3135d021e10681bf030a07fc0498147010e09a47f88f970ec5024e0ff8185029a026c049814e84570f44521414f868e0dac1c782690b563e5c2e2838a813706140a68139029e026c1c7414d830a04e4043838f029a026e04d8297061e06b2043c5fd0272024c105809d048e213479986e3010d083603581fe84172c2c3718b0883ff04e40ff820b1b36186c3138da102f2367a105c6330c5218746e181791b89080e55986e3156107fe09c81eb97b218cc3178dc083ab38f471b82331c7506b618986330c5e3a3a0c2c1490012024e0a38093058a300a0bac585055d058e0b1861b0c5a3bf20b1cef50c2a3be20a9c45f224905462aa8a5882830ce4134413183fe19bc37b8982824f10a47eb4125838e2f6a043c125010e020c4d74125810e2c2a087c0e112a1042e1738bb5141e10545db40e382a20e1452d40b1929e32644f2403b88ce117c51d845f0076090c04089a906ae06fc1d0838903ee30e45e68c330ad630d2040c12b007f01a40a4403b88ce090c22f8c3b037e1b8c61c400980760e5c0df809b054202041208139037e00ec35f80d50416441c01f876d021e026c0758009027206fc01d86bf01aa00fc163820b21121af435b838f01621b1c02e400980120f6c27a8f9e8163037c37583fc8103090401d86bf037e04e40b28621070d00ee09c809b037e0204610803b047201ec1208131029a02c417082ef024e2a2a058c081013605340df803b18420904098823900f602c409381528163049c54b4081807606fc04081f101a90206040803b037e026c197809f01c5020604d832f013606fc01d82390416080c08a810b0102075403d80ff0202053405840e3852a08b41068e84816302c440d40db824a061201dc1bf0416093409c803b05a21cec3c080e303f102c63758a1e807706fc035803a8103020484c403b8076050406d8163049a04e40df8239041607e47df806d09e2020405880bb04aa06d41174163827200ec0df809e81b7093409c803b037e058c06d8141007606fc0d680eb04e6082c844803f1f12034c360850123720a9a0a0c24d027200ec0df8237041608e404d814103aa036c0f58175024e01ea0f5c03f02c505d684483950eee441c1498a6b02ca3fec7b781eb05de0d8206dc24d027200ec0df809b01d6082c844823901d20d3c071807b0eee036c53586df024e10a41454141849a04e401d81bf046e082c11c809b02ea00fc0369107028200f40b2807b04560ba43758127173508ae09381eb9812178c5794175827206fc126803b02c7027c0fc403b837e082c09c803b02c6252a01dc20b03d6038c82b8139037e252c01d908904561acc11c814906660c6c0ba80ee84e708e48b5424d8136082c0df82728473093412082390272026c0df820b028e090c6098c671d7609a2126c24102720a8c12680d4854709340df820b2112090411c813903f23e240a3826b80da3fec1a290ce82c700140b1424d8d660e3a120c1bf00d508b6120822d1d1908e604d814d0219038e04d8413037e082c4a5823881bf093413580e301bd08361e58294824f049c12d81391b7902be05a82a3068e0da4012824f03622f942d180af041a324c0df8d7c815f) (ReplayFast.packedGroup 6 0x6e400080070b4a17248378553007209a40a390c7004e3efc20d80930df201048158c130c4e1042013c0090b9e06e40008007071e16940a0906f04d20e0410b864e800300242c185cf0b921694000838f003d000601585830012173c7f8815b064600bc64d803d037231ec0048007004e011c000804a808f0e3405a80ba807b160c00485c90b4a00bc02d802680730024152402f8bbe00ae2c180090646173c2e4815b0b4a0e3c00e4027811e001c013834921120fcc0f54027800a001c01380d5037204b2013cd9f0012009c83785a50035009e0048d7d1b3d00760dc874f000a001c06a801f003a00040308013002a0c1200ec4ff12d20eda000c1b9003e001c0098307060a0db412f8f47000a035400e84351a1607ec14c840d005600046cb88610ef602dc045401d80260c14003801f0372001406a857d1afa41bc84a801c803f004c182803d060d004e0138007000a0e240dc813d005e157c01c801f03ee011c0098e991fe207aa009c02f0abe06e409e8007000a0e240138039003e07dc023801306da087412f818303864272023c25f04ae096410b821904220d3416782cd0b560df434b80db043d007e2af801f007b095c12c916b0735007e01e80470cb6007c6cd815b1201011e21e861f1b3100f66d0819d0346065c6c18dcb02b6364201cc2ef05e6301a017c0270532001c00281b90072369c6d4802f00260aec073401389464124009402f84ae086c10b81fb005e35146c4843f0b420a1c0c04027804e095c12c803d000e07dc10c8217008e135419b8cfd00b9011e0ef8341018500f608d8007007306e46d4861b1b5d00be02680471b1208546a240278236008c6ca8007a05a008400380490012023c69f847f01d6009c0178235027a092c0b18e99229a0ecc081812e805f009c003802100d640b41fa80eb00120124017813d1d3206d401c810302b23cc41d94039829204bc07c8cb6805f092c0b14027800e01ac81683f501d6012412b82530702009c21a834102b1009e1298027009200bc0f3877d029d00d600480d6804307dc035400780d607dc7ad8007007a008410b8268804300f41b48007049e012403583f5006a0ffc04780091a7e028c0108039086a0ee44ad84f7080e1b4c1348069039608441bf8f7f018a064c06880ff0c5a383405e8de0807b001c029800700d60fd40248435077213dc0a48259000e460c024806b07ea00d40478009004206c418585f503ca00f41118a6b0189014e0e782588043001c1c080208073051c102403589fe427c1db4021800e40e400483070efe0c12003c007006a01ac3be87bf07461cba003c06b0042092c003402d86d20d1c2e2400780d60014024902d03ee34fc00380a3011e00e40298ef11de63bd47138e73087e049c15891290e8604440a38e51005a15ec289811509423bac63a8f010e823b42029c00704d20124003902d00d6023c0fb803911ca34fc23f813d01d60e3c06185010b12108c08881a100a61d040e640538c5a1c6a01cc369009210d401790911c2e051c0524007809240b40048007086a424401c80cd005610ac77a86211ded00e6182811b00460722003c06b004240b4004800700a603dc114805f060a097c01c8065006616140614039809201ac002902d03ee001c004805f060a0db411281b10ed2044438d82290ba6014c20681b301da05d4015803900aa1e8c430877b1fd602f46f8863b1be9017e0038229205a0e442c480c280a70c1c1b940078092002409e80532122001c02f83070abe01fc03a831d013217cc01581cc80eb04f4029807480ff0c6403ac1a50291017e3be80e90291001e3be800720f5015602a8190809306e4035404381d606fc165402180863cfa00ec22906da089c19381b71eb201fa002c00507be00140108049003a06e47f480750b6a00241f5820900be0c1418387b11a4501d600280210522012400e830b01b20fac104805f00e903660fb84be80ab065476640498b4e0f841328291080e09f48374021800a0074010804900aa0fac12c81f7097e348a03ac2590056388a02ac055000a012400e81f7097e135402fc3811a4501261f4800480731be409a813705b9008600283e900aa007400281f7097e135468780091a460e040e981e30b86095a00ec01d07be001200ec00500ea0074024855107820f0c01c8c9b1a4e16c42d681b900be0024010885f01b20d4c52040d98012099427b8551063e0c12010cc9b04ca102427d85df18f60e3c183830502d2381415c8e97004100e669381b905220edc2468039017210240b98171004209e414080d905720432024c0050372017c03a801d0092162414883b703d213fc00483eb03ee0f3485980dd097e037c0eb88b50b85037e2c4829103721be40a3825903d5037600281b900ea007402f80490b120a440fb83cd03d20edc20484ff01ba06ec0c680090df2051c1cc830481bb06e42c4805f004e182c122405f827a017a03ac1b9027a169c1f085830092017e2038f3119360ee200ec01d000a0fac1ef81f7097e128c0138258803b00140dc83eb07be07dc25f84a3004e058427b8147003a16240ac401d83720074148402783c2077c148401d807201d2002c05f003a05540028f830c06009c00483bf1a3a0b4c08d8139057d009e0f88026817f47240a4402781ae08c41828307004e12f4094814901d2)) (q (ReplayFast.packedGroup 6 0x6c003400d825600340a4401b8dc6009a006c007071e1114006868d000a1b8c55e400d80121114047800d071e000c025805d021a019407f81b9049e05440d6400d800e0e3c16a868f000600140238ab4800f006c0348007093e00d40068009005a298c1a18007093e006c1c7867704d20dac014803b0a6a0e240dc81130e7e00e4137871d0e42034407d80e30f4e0bd4158817d1a22010a006c02d001a00244a74029810e00ec016800d0012298c4a780f1068600a201dc02d00122932016c00700360034004853701fe00b462c89b306860e3c33b826f1896001c24f8389006900b6003801b005a0e3c33b845f015d00b600d801d8c0209a200dc149001b051c004800d149a117c003849f00360ad41ab839d074202d408680e300590036003849f006a001c00e803b22ea1cac37e80ff028e14dc004838905ee3d4433b8329001900ee00e845f000e02a424f8357073a0e8405a810d01fe00b609c8e0a80470d5c1ce844504aa04e4712401d8012051c60382e506ae0e741d0812516bd006e00487b301520ad41b883ae800f002400380030036008c5268023028e007401681bd14c6253c05880830e4607dc03c402d8046051c4a78a63005a117c011801d015627dc4f2824f036205dc1a381f500fa066a016c34308be008c00e80c90e0e1c347a280950225008e00e8023005a117c054853900763e54155403b803a00b40a3803b1382014c1b180ce8077117c0a3853901523d4c16a898b06c60ef40f6402d804600745888c59005a051c1c782d5136619dc5ed8517010604cc0b3836301fa1c7418a876105520b8c55d402d9622178c62c4023804607ec2c580b5005a07dc2e7806b02ca18846a4402d804600742ef803b028e00b201dc5f30bda1ea2016c03b010e018c1c94023807e016c0118363003a01d40168153157500b614c8347000a189407e919716be0da4127802d0362051c6838d670212069a03ac299190a465c5af83691142093c0d88ce5060500fe02d8023003a177c01f8005010e17848cb8c5880b715542b187a8807f2aec53c882d13e9008e01f8023071e0b543468bef000a1784043403f8046051c1c782d513161a345ed814b000a021a00ec24b003a008e16a8a90803b092c4e8824b157603f41258ebf0e561c540a3801d00460254048402381c2046200ec24b12b9006e003800305aa003615a82f905ca008c8cb400780d201ec003800d00c20d542f585f1012a0e7424181430f660e748ae80b5076a006c045803e803700ec0fb847103a9003616a800702be003488881af1bbe027c257801a801b047400e800d086240c461c8b11180e2f6c4d981c10f962d7c16d839d06a22e62006ca4d14862794044894e800f11140fb82d5048604740068a2b13ca001c50e914b0eea1c2c06480cb0f66020c1ce8357129d00360fb82d5088a0474218805b1622301c19a8bdb229603f40e3877316be1c541ce8177001a045c1ab807507f22e62021c5170d86048407083770806028402140798e1601e2050c395076d027e075818a813303ac13f409381d63daa048c0091581022e0b68d8c80ff04f41f6401f8012007a03ac1ef0539019600482c880c3057c608405f827a10e2022c84900890176004810280b7096c8924055936a257c048898c80a7091c0e2404d85120772025c00909b101267228e430182375a023c53701fe0384288817b061200e467c869f04dd010e23b848a802b03ac00a4037806e2c1c04b403d95ba2a52015c6f108ad002e00582d505e60b9c0158069007901063718a1e80570b9c178800b05aa1a6408386e3177a07641ac8371141e2ccc11e81530669002e005802b00d20bcc173803d8dc62a4a015c2f100161a64083802b03b20d6433486a3021500ae17882e70dc62ef2005c03d00160dbc01583af029100f634c800b06de076417980c68073210c11d402b85e20bb43718b84801701a417980030d46002c371806913a6113c07580150c0202bc0348abc80170b6435586a905e601a4176800b005600be37189d280571a64034800301fe00d40178325028e00ac2098389014100be12f834500d20ca43478389041d00ae075801506521a3c3c28e93055a099a005c6990dc6029c0058a0c804f1bc4604401f8c720b2200ec1230de23cca009c07b06a6000a003c2f10ff500160038005003a09dc09c801d000e004c00f8027005621944038f2f03a20bd40ed402b8026009c1b3801f00560e8c00e8007005e0b0c15e8269035203941bf85db195633fc196402f871e004a00fc007003a00ac0098005074a007c017808f209e04f4075814701a60ea4216829a805f001c00e8013003e00bc0598027057a0e3a013c009005607dc0138012805f004c004808f005607dc1d188071e5e11143358ea7004d007e003801d005607dc00980091a46128c79782f5004d004e015801d0012001c00f802f0026348c05f8806802700240158013060a42ec1d1916b1f6612c42ed8305060e06ac15b402f801200ac0098305060e001c00e801f0746413c69382831a460adc85d87591f6500ae00e800703d600740038005013e023c0158381028e07e48448f8904d500ae01a800905aa046c1828236803b00242e783230002004c182836f008615f400e82bd0651000600485cf03ee0004192802785920e3a000c38f0012023c34885cf03ee) (ReplayFast.packedGroup 5 0x17dc00880690035007633a818700b9006e001800d02ae01642fe8d36802b0024003800d03ee173c10380148027000c0178006801b01ac1c48011071e000c00381130022006c1a981470042004c00e813b000e000c008801b06a6002c371800d12a10076004801d0042006c00883451d4e019483f8cfd04d2157431f915b006609d43df8171116a431a00ecd3f002200c40a380f28037008403583890022007400f836700360d140118e7905ea09a403783828047004400e801b003e01447e7843b047d006e0049141003500761c78010803700242ff90a90696019a00ac2430031004600a83890006001c0048011003608844a380150cd227f41768207012a0d5c1d085cf0602013c0868e7e8037002400182b4802b002400182b5000600540a481fd00360044511801d000600240038351073a044c01580b503ee173c10380ad1c71007600180070022006c1a8839d13d60e8400a8a230226143403d804f021a11dc512802b016a14d43028ca1193a04fa00dc149001200543ea9111228242a47b385b301320d7a00ac011002a000c2228357073a0ebc4ec8247051e0e7c22b8022802f002c003401580060044110894680231bc4003400d81c2047c11d4003802a00740088007049600a4371800b001a02a418b803d00060b545494011800e009c0148087001a117c0548539003601f401687a10fb21e3c2268403002e081c31a80110bbe0e5402f4017800e003429c80a908be00a40138087005a1e8422684030fb2006c03e801700fe1a84788402d801a02a4136401b801a117c00d80a90a72236c1bc8309207d00a6040801a804f006c042800c803700540a3801504d2001c30086e3001a117c00a8069071e19dc057800305aa015200bc00d03ee02bc00140158292001c37186f1001a117c005801b002a0c5c5de4015801a0b541948015002e19dc30080ae80370d5c1d0800706ae1bc4006801b088a009c571839d114a2cca013c007001a026c75f401b800e0d5c378800b001a0c5c0068bb1073a0804599400d800e1bc4003800d004e051c005801b075e0dbc5d980fd06e2115c39c833a804f001c37886e31326051c03489b4801b00341c48028801b001c0058081005200343718095004e000c38480ff04c100a6003800d010200a419f86e3189a011c1dd802c8053001c3718b12804f2c4c1218083048e032a012c02507e1006609c8dc0801b19e4003800d0256009c043801b0dc60e3c13486770c0200a45b0801904f608f429b8683005b000c16a8bdc805306d4134838f06d60d1c450824f034e1de4275800f2032179a013c0610bbe0d540068069073a2ff40ae8b448037))) (q (q (ReplayFast.packedGroup 4 0x241c485ce8003000c00881130042006c0a3802506fe0e04667802900460384146826300022502012c0070006004400d8147001a05bc0708024804300440a3808c802f023c00b40198012001c00685cf040e006200ec007001623a200bc00700220d9c00d8147001a0074013801705ea08fc02b802b00160082015c1df0df100a6003801b001a002c6aa40178006044c00d800d002e008c6aa802707020042013c0030226009c1588010803b004400e82b10006007408980278046006c0068d53027218cc6ad401d802e004400e83810006044c011801b001a3552012c6e300d22542011c0030022051c12e401d8012005c008801b068a0bd412f801d043e0e3a00ec01100363a9c11f858d05ea097c1a28147001a0bf432b81e1003a008c2878021028a01cc04b4023801a02e4010c13901dd0076004836700ee009484d401b80360074047806c803b051c008401b8022051c00a80350712005400d804d050a004417a8c67071e1ad48158003000e003400883811a4600ba00dc015006a00441c48c67202a006c00e80368037005401a801b037200441a2838918ce40540068021004639e414f82b1030e05fc10a916c804700241a2838f00ca33f400f863f1a5100866339015003a004200dc011002a00d41c48c67202a007400a80350712) (ReplayFast.packedGroup 3 0x4400b800d001e02541c481cb00d20e3c2e78041003e004a007c00300220e04089800f002a00660fb8242802b001c001800d0002001400880170036051c0e58069071e010400f810100e20124322810e801f000c0038011001a001400b801903ee072c0348041020235ba002c017002a0432000c0030002023c08940018022006c0a38001001e402404e801702120034012838103ce304c313816a8003000400281f7000e000c00b8011071e007c0e58069021a003402080138202001c6b886a71ae90016010804b002201a41c7868d000a004a010c0010022005c00d800d012a0e3c00f8065008a18f404940018002)) (q (ReplayFast.packedGroup 1 0x304c00c800700060024047801b001a0014007800b0022000400e837f002e072c034838f0082007c03281011d0618fc10f80d0801f00240018007000a) (ReplayFast.packedGroup 0 0x272006c0068005001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26069 : (runProg 6 (evenMask 217) (s26069,get4 s26069 0) p26069).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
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
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6105 := (m.poolC false [6, 10] [12] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6107 := (m.poolC false [6, 10] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 39] [12] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [60] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6245 := (m.poolC false [10, 23] [12] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6247 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  intro h4 h8 h12 h56 h64 h72 h76 h79 h80 h84 h103 h108 h120 h127
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s26069 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z4147,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1160,(R Z5238 u79 79),Z1160,Z1160⟩,⟨Z1867,Z5722,Z1867,Z1867⟩,⟨Z2787,Z7045,Z2787,Z2787⟩⟩,⟨⟨(R u8 Z258 8),Z4378,(R u8 Z258 8),(R u8 Z258 8)⟩,⟨Z1344,(R Z5347 u84 84),Z1344,Z1344⟩,⟨Z2136,(R Z5998 u4 4),Z2136,Z2136⟩,⟨(R u127 Z3026 127),Z7349,(R u127 Z3026 127),(R u127 Z3026 127)⟩⟩,⟨⟨(R u12 Z522 12),Z4604,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R Z1462 u76 76),Z5470,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R (R u109 Z2328 109) u125 125),Z6454,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,⟨Z3337,Z7676,Z3337,Z3337⟩⟩,⟨⟨Z962,Z5121,Z962,Z962⟩,⟨(R u80 Z1649 80),Z5601,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u113 Z2551 113),(R Z6801 u4 4),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4206 u79 79),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1192,(R Z5258 u79 79),Z1192,Z1192⟩,⟨Z1957,(R Z5763 u103 103),Z1957,Z1957⟩,⟨(R u64 (R u56 Z2851 56) 64),Z7107,(R u64 (R u56 Z2851 56) 64),(R u64 (R u56 Z2851 56) 64)⟩⟩,⟨⟨(R Z299 u72 72),Z4452,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1370,(R Z5375 u84 84),Z1370,Z1370⟩,⟨Z2209,Z6107,Z2209,Z2209⟩,⟨(R u64 Z3057 64),Z7501,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4655,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1489 93),Z5501,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2360 109),Z6578,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3454,Z7739,Z3454,Z3454⟩⟩,⟨⟨Z1004,Z5151,Z1004,Z1004⟩,⟨Z1749,Z5635,Z1749,Z1749⟩,⟨(R u49 Z2591 49),(R Z6825 u4 4),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4243 u79 79),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u56 Z1214 56),(R Z5280 u79 79),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z1987,Z5805,Z1987,Z1987⟩,⟨(R Z2942 u125 125),Z7150,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨(R u8 Z369 8),Z4515,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1400,(R Z5400 u84 84),Z1400,Z1400⟩,⟨Z2241,Z6182,Z2241,Z2241⟩,⟨(R Z3100 u128 128),Z7542,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z5057 u79 79) u84 84),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1509 29),Z5530,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2435,(R Z6735 u4 4),Z2435,Z2435⟩,Z3506⟩,⟨⟨Z1105,Z5190,Z1105,Z1105⟩,⟨Z1799,(R Z5664 u103 103),Z1799,Z1799⟩,⟨Z2652,(R Z6857 u4 4),Z2652,Z2652⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4316,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1286 93),(R Z5305 u79 79),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u8 Z2043 8),Z5845,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2986,Z7269,Z2986,Z2986⟩⟩,⟨⟨(R u12 Z472 12),Z4548,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u12 Z1419 12),Z5441,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u45 Z2298 45),Z6354,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u127 (R Z3263 u125 125) 127),Z7591,(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨Z894,Z5088,Z894,Z894⟩,⟨(R u29 Z1564 29),(R Z5564 u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2514 113),(R Z6761 u4 4),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3572⟩,⟨⟨Z1134,(R Z5216 u79 79),Z1134,Z1134⟩,⟨Z1847,Z5690,Z1847,Z1847⟩,⟨(R u56 Z2748 56),Z6926,(R u56 Z2748 56),(R u56 Z2748 56)⟩,Z3857⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4159 u103 103),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1172,(R Z5242 u79 79),Z1172,Z1172⟩,⟨(R u109 Z1906 109),(R Z5730 u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u127 Z2831 127),Z7057,(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨Z267,Z4399,Z267,Z267⟩,⟨Z1349,(R Z5354 u84 84),Z1349,Z1349⟩,⟨(R Z2157 u44 44),(R Z6018 u4 4),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u127 Z3032 127),Z7356,(R u127 Z3032 127),(R u127 Z3032 127)⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),(R Z4623 u103 103),(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨(R u29 Z1468 29),Z5478,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2332 45),Z6474,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3394,Z7691,Z3394,Z3394⟩⟩,⟨⟨(R Z984 u84 84),Z5132,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5614,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2555 113),(R Z6807 u4 4),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3653⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4211 u79 79),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1197,(R Z5262 u79 79),Z1197,Z1197⟩,⟨Z1966,Z5772,Z1966,Z1966⟩,⟨(R u64 (R u56 Z2855 56) 64),Z7113,(R u64 (R u56 Z2855 56) 64),(R u64 (R u56 Z2855 56) 64)⟩⟩,⟨⟨(R u8 Z309 8),Z4471,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1383,(R (R Z5382 u84 84) u103 103),Z1383,Z1383⟩,⟨(R Z2213 u44 44),Z6126,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u64 Z3065 64),Z7506,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4683,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1494 93),(R Z5513 u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2364 109),Z6610,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3462,Z7808,Z3462,Z3462⟩⟩,⟨⟨Z1042,(R Z5157 u103 103),Z1042,Z1042⟩,⟨Z1756,Z5644,Z1756,Z1756⟩,⟨(R u113 Z2605 113),(R Z6831 u4 4),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3712⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4254 u84 84),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u8 Z1218 8),(R (R Z5286 u79 79) u103 103),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z1999,(R Z5817 u103 103),Z1999,Z1999⟩,⟨Z2962,Z7207,Z2962,Z2962⟩⟩,⟨⟨(R (R u8 (R Z378 u4 4) 8) u16 16),(R Z4524 u103 103),(R (R u8 (R Z378 u4 4) 8) u16 16),(R (R u8 (R Z378 u4 4) 8) u16 16)⟩,⟨Z1404,(R Z5406 u84 84),Z1404,Z1404⟩,⟨(R u108 Z2274 108),Z6210,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3183,Z7554,Z3183,Z3183⟩⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),(R Z5063 u79 79),(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80)⟩,⟨(R u93 Z1529 93),Z5539,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u108 (R u80 Z2474 80) 108),(R Z6742 u4 4),(R u108 (R u80 Z2474 80) 108),(R u108 (R u80 Z2474 80) 108)⟩,Z3527⟩,⟨⟨Z1114,(R (R (R Z5200 u79 79) u84 84) u103 103),Z1114,Z1114⟩,⟨(R Z1814 u103 103),Z5669,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R (R Z2676 u84 84) u120 120),(R Z6869 u4 4),(R (R Z2676 u84 84) u120 120),(R (R Z2676 u84 84) u120 120)⟩,Z3761⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z4331,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1304,(R Z5321 u84 84),Z1304,Z1304⟩,⟨(R u56 Z2047 56),Z5860,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z2991,Z7314,Z2991,Z2991⟩⟩,⟨⟨Z502,(R Z4560 u103 103),Z502,Z502⟩,⟨(R u12 Z1425 12),Z5449,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u45 Z2306 45),Z6370,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u64 (R u56 Z3278 56) 64),Z7635,(R u64 (R u56 Z3278 56) 64),(R u64 (R u56 Z3278 56) 64)⟩⟩,⟨⟨Z926,Z5092,Z926,Z926⟩,⟨(R u93 Z1581 93),Z5574,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2518 113),(R Z6768 u4 4),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3589⟩,⟨⟨Z1138,(R Z5222 u79 79),Z1138,Z1138⟩,⟨(R u108 Z1852 108),Z5696,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2768,Z6953,Z2768,Z2768⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4179,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1178,(R Z5248 u79 79),Z1178,Z1178⟩,⟨Z1937,Z5744,Z1937,Z1937⟩,⟨(R u56 Z2843 56),Z7083,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z291,Z4416,Z291,Z291⟩,⟨Z1356,(R Z5360 u84 84),Z1356,Z1356⟩,⟨Z2171,Z6050,Z2171,Z2171⟩,⟨(R u127 Z3042 127),Z7383,(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),(R Z4628 u103 103),(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨(R u29 Z1474 29),(R Z5485 u103 103),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2336 45),Z6510,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3432,Z7707,Z3432,Z3432⟩⟩,⟨⟨Z990,Z5139,Z990,Z990⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5623,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2574,(R Z6814 u4 4),Z2574,Z2574⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4218 u79 79),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1201,(R (R Z5269 u79 79) u103 103),Z1201,Z1201⟩,⟨Z1971,Z5786,Z1971,Z1971⟩,⟨(R u56 Z2859 56),Z7122,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),Z4490,(R (R (R Z348 u72 72) u79 79) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨Z1388,(R Z5387 u84 84),Z1388,Z1388⟩,⟨(R u108 Z2219 108),Z6138,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3082,Z7516,Z3082,Z3082⟩⟩,⟨⟨(R Z694 u16 16),Z4698,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1501 29),Z5519,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2384 45),(R Z6720 u4 4),(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3467⟩,⟨⟨(R u93 Z1070 93),(R Z5166 u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1762,Z5654,Z1762,Z1762⟩,⟨(R u113 Z2615 113),(R Z6836 u4 4),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4270 u84 84),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1248 u72 72) u84 84),(R Z5292 u79 79),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨Z2032,(R Z5825 u103 103),Z2032,Z2032⟩,⟨Z2975,Z7232,Z2975,Z2975⟩⟩,⟨⟨(R u65 Z440 65),Z4531,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1409,(R Z5423 u103 103),Z1409,Z1409⟩,⟨(R u108 Z2282 108),Z6246,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨(R (R Z3207 u125 125) u128 128),Z7572,(R (R Z3207 u125 125) u128 128),(R (R Z3207 u125 125) u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5071 u79 79),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1533 93),Z5549,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2506 113),(R Z6751 u4 4),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3533⟩,⟨⟨Z1122,(R (R Z5205 u79 79) u84 84),Z1122,Z1122⟩,⟨Z1819,Z5675,Z1819,Z1819⟩,⟨(R (R Z2680 u84 84) u120 120),(R Z6876 u4 4),(R (R Z2680 u84 84) u120 120),(R (R Z2680 u84 84) u120 120)⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4340 u103 103),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1327,(R Z5329 u84 84),Z1327,Z1327⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),(R Z5962 u4 4),(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨Z2996,Z7335,Z2996,Z2996⟩⟩,⟨⟨(R Z506 u76 76),Z4580,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u12 Z1432 12),Z5455,(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R u109 Z2315 109),Z6402,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u64 (R u56 Z3282 56) 64),Z7646,(R u64 (R u56 Z3282 56) 64),(R u64 (R u56 Z3282 56) 64)⟩⟩,⟨⟨(R Z932 u84 84),Z5097,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u127 (R u93 Z1594 93) 127),Z5584,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u49 Z2524 49),(R Z6773 u4 4),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3615⟩,⟨⟨Z1143,(R Z5228 u79 79),Z1143,Z1143⟩,⟨Z1857,Z5708,Z1857,Z1857⟩,⟨Z2778,Z6973,Z2778,Z2778⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4194 u79 79),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1183,(R Z5252 u79 79),Z1183,Z1183⟩,⟨Z1946,Z5758,Z1946,Z1946⟩,⟨(R u56 Z2847 56),Z7091,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R Z295 u72 72),Z4430,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1360,(R Z5367 u84 84),Z1360,Z1360⟩,⟨Z2180,Z6070,Z2180,Z2180⟩,⟨Z3052,Z7493,Z3052,Z3052⟩⟩,⟨⟨(R (R (R u12 (R Z587 u4 4) 12) u16 16) u44 44),(R Z4643 u103 103),(R (R (R u12 (R Z587 u4 4) 12) u16 16) u44 44),(R (R (R u12 (R Z587 u4 4) 12) u16 16) u44 44)⟩,⟨(R u93 Z1484 93),Z5494,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2356 109),Z6538,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3437,Z7720,Z3437,Z3437⟩⟩,⟨⟨Z996,Z5145,Z996,Z996⟩,⟨Z1733,(R Z5629 u103 103),Z1733,Z1733⟩,⟨(R u49 Z2587 49),(R Z6820 u4 4),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3679⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4230 u79 79),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u8 Z1209 8),(R Z5275 u79 79),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z1975,(R Z5793 u103 103),Z1975,Z1975⟩,⟨(R u113 Z2921 113),Z7131,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4496,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨Z1392,(R (R Z5392 u84 84) u103 103),Z1392,Z1392⟩,⟨(R u108 Z2225 108),Z6154,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u108 Z3092 108),Z7525,(R u108 Z3092 108),(R u108 Z3092 108)⟩⟩,⟨⟨(R u80 Z712 80),Z4704,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u29 Z1505 29),(R Z5524 u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2397 45),(R Z6728 u4 4),(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3495⟩,⟨⟨(R u93 Z1083 93),Z5175,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1786,Z5658,Z1786,Z1786⟩,⟨(R u56 Z2645 56),(R Z6842 u4 4),(R u56 Z2645 56),(R u56 Z2645 56)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4304 u84 84),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R (R Z1253 u72 72) u84 84) u120 120),(R Z5298 u79 79),(R (R (R Z1253 u72 72) u84 84) u120 120),(R (R (R Z1253 u72 72) u84 84) u120 120)⟩,⟨(R u8 Z2037 8),(R Z5835 u103 103),(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨Z2982,Z7251,Z2982,Z2982⟩⟩,⟨⟨Z455,Z4543,Z455,Z455⟩,⟨Z1413,Z5436,Z1413,Z1413⟩,⟨(R u108 (R Z2292 u76 76) 108),Z6262,(R u108 (R Z2292 u76 76) 108),(R u108 (R Z2292 u76 76) 108)⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),Z7582,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5080 u84 84) u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1553,Z5557,Z1553,Z1553⟩,⟨(R u113 Z2510 113),(R Z6755 u4 4),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3543⟩,⟨⟨Z1128,(R Z5211 u79 79),Z1128,Z1128⟩,⟨(R Z1839 u44 44),(R Z5682 u103 103),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u113 Z2719 113),Z6903,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3832⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4358,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1335,(R Z5337 u84 84),Z1335,Z1335⟩,⟨(R u109 Z2115 109),(R Z5982 u4 4),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z3009,Z7340,Z3009,Z3009⟩⟩,⟨⟨(R Z511 u76 76),Z4595,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1446,Z5464,Z1446,Z1446⟩,⟨(R u109 Z2321 109),Z6426,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3320,Z7663,Z3320,Z3320⟩⟩,⟨⟨Z941,Z5112,Z941,Z941⟩,⟨(R u80 Z1638 80),Z5593,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u49 Z2530 49),(R Z6794 u4 4),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3620⟩,⟨⟨Z1147,(R Z5233 u79 79),Z1147,Z1147⟩,⟨(R u108 Z1861 108),Z5714,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R Z2782 u120 120),Z6986,(R Z2782 u120 120),(R Z2782 u120 120)⟩,Z4132⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4151,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1167,(R (R Z5239 u79 79) u103 103),Z1167,Z1167⟩,⟨Z1871,Z5723,Z1871,Z1871⟩,⟨(R u56 Z2791 56),Z7054,(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨(R u8 Z261 8),Z4379,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1345,(R Z5349 u84 84),Z1345,Z1345⟩,⟨Z2145,(R Z6006 u4 4),Z2145,Z2145⟩,⟨Z3029,Z7350,Z3029,Z3029⟩⟩,⟨⟨Z531,Z4611,Z531,Z531⟩,⟨(R (R Z1463 u76 76) u84 84),Z5471,(R (R Z1463 u76 76) u84 84),(R (R Z1463 u76 76) u84 84)⟩,⟨Z2329,Z6458,Z2329,Z2329⟩,⟨Z3339,Z7679,Z3339,Z3339⟩⟩,⟨⟨Z979,Z5124,Z979,Z979⟩,⟨(R Z1654 u128 128),Z5605,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u113 Z2552 113),(R Z6802 u4 4),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3644⟩⟩,⟨⟨⟨Z35,(R Z4207 u79 79),Z35,Z35⟩,⟨Z1193,(R Z5259 u79 79),Z1193,Z1193⟩,⟨Z1960,(R Z5765 u103 103),Z1960,Z1960⟩,⟨(R u56 Z2852 56),Z7109,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z300,Z4459,Z300,Z300⟩,⟨Z1380,(R Z5376 u84 84),Z1380,Z1380⟩,⟨(R Z2210 u44 44),Z6114,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u64 Z3059 64),Z7502,(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4663,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1490 93),Z5506,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2361 109),Z6582,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3455,Z7770,Z3455,Z3455⟩⟩,⟨⟨Z1007,Z5152,Z1007,Z1007⟩,⟨Z1750,Z5636,Z1750,Z1750⟩,⟨(R u113 Z2602 113),(R Z6826 u4 4),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3707⟩⟩,⟨⟨⟨Z88,(R Z4246 u79 79),Z88,Z88⟩,⟨(R u8 Z1215 8),(R Z5282 u79 79),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z1990,Z5808,Z1990,Z1990⟩,⟨Z2946,Z7176,Z2946,Z2946⟩⟩,⟨⟨(R (R u8 (R Z374 u4 4) 8) u16 16),Z4518,(R (R u8 (R Z374 u4 4) 8) u16 16),(R (R u8 (R Z374 u4 4) 8) u16 16)⟩,⟨Z1401,(R Z5401 u84 84),Z1401,Z1401⟩,⟨(R u108 Z2269 108),Z6186,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7543,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z748 u16 16),(R Z5058 u79 79),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1510 29),Z5532,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u64 Z2449 64),(R Z6736 u4 4),(R u64 Z2449 64),(R u64 Z2449 64)⟩,Z3510⟩,⟨⟨Z1107,(R (R Z5194 u79 79) u84 84),Z1107,Z1107⟩,⟨Z1801,Z5665,Z1801,Z1801⟩,⟨Z2662,(R Z6858 u4 4),Z2662,Z2662⟩,Z3758⟩⟩,⟨⟨⟨Z139,Z4318,Z139,Z139⟩,⟨(R u93 Z1287 93),(R Z5310 u79 79),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u56 Z2044 56),Z5850,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z2988,Z7308,Z2988,Z2988⟩⟩,⟨⟨(R u12 Z475 12),Z4555,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u12 Z1421 12),Z5443,(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u45 Z2299 45),Z6358,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u64 (R u56 Z3275 56) 64),Z7606,(R u64 (R u56 Z3275 56) 64),(R u64 (R u56 Z3275 56) 64)⟩⟩,⟨⟨Z906,Z5089,Z906,Z906⟩,⟨(R u29 Z1565 29),Z5567,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2515 113),(R Z6765 u4 4),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3575⟩,⟨⟨Z1135,(R Z5217 u79 79),Z1135,Z1135⟩,⟨Z1848,Z5691,Z1848,Z1848⟩,⟨(R u56 Z2749 56),Z6946,(R u56 Z2749 56),(R u56 Z2749 56)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4163,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1173,(R Z5244 u79 79),Z1173,Z1173⟩,⟨(R Z1920 u103 103),Z5735,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R (R Z2836 u103 103) u120 120),Z7060,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z281,Z4404,Z281,Z281⟩,⟨Z1353,(R (R Z5355 u84 84) u103 103),Z1353,Z1353⟩,⟨(R Z2158 u44 44),(R Z6022 u4 4),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z3035,Z7362,Z3035,Z3035⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),(R Z4624 u103 103),(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨(R u29 Z1469 29),Z5479,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2333 45),Z6478,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3395,Z7697,Z3395,Z3395⟩⟩,⟨⟨(R Z985 u84 84),Z5135,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5615,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2556 113),(R Z6810 u4 4),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3654⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4214 u79 79),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1198,(R Z5265 u79 79),Z1198,Z1198⟩,⟨Z1967,Z5776,Z1967,Z1967⟩,⟨(R u56 Z2856 56),Z7114,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R u8 Z310 8),Z4478,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1384,(R Z5383 u84 84),Z1384,Z1384⟩,⟨Z2215,Z6130,Z2215,Z2215⟩,⟨(R u64 Z3070 64),Z7508,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨Z671,Z4686,Z671,Z671⟩,⟨(R u93 Z1496 93),Z5514,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2365 109),Z6614,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3463,Z7810,Z3463,Z3463⟩⟩,⟨⟨(R u29 Z1044 29),Z5159,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1759,Z5645,Z1759,Z1759⟩,⟨(R u113 Z2612 113),(R Z6833 u4 4),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3715⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4260 u84 84),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u56 (R u8 Z1220 8) 56),(R (R Z5287 u79 79) u103 103),(R u56 (R u8 Z1220 8) 56),(R u56 (R u8 Z1220 8) 56)⟩,⟨Z2000,(R Z5820 u103 103),Z2000,Z2000⟩,⟨Z2965,Z7209,Z2965,Z2965⟩⟩,⟨⟨(R (R u8 (R Z379 u4 4) 8) u16 16),Z4526,(R (R u8 (R Z379 u4 4) 8) u16 16),(R (R u8 (R Z379 u4 4) 8) u16 16)⟩,⟨Z1406,(R Z5409 u84 84),Z1406,Z1406⟩,⟨(R u108 Z2276 108),Z6238,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3202,Z7567,Z3202,Z3202⟩⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),(R Z5064 u79 79),(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80)⟩,⟨(R u93 Z1530 93),(R Z5543 u103 103),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u108 (R u80 Z2479 80) 108),(R Z6743 u4 4),(R u108 (R u80 Z2479 80) 108),(R u108 (R u80 Z2479 80) 108)⟩,Z3528⟩,⟨⟨Z1118,(R (R Z5201 u79 79) u84 84),Z1118,Z1118⟩,⟨Z1815,Z5670,Z1815,Z1815⟩,⟨(R (R Z2677 u84 84) u120 120),(R Z6870 u4 4),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩,Z3762⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z4334,(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1307,(R Z5322 u84 84),Z1307,Z1307⟩,⟨(R u56 (R u8 Z2049 8) 56),Z5866,(R u56 (R u8 Z2049 8) 56),(R u56 (R u8 Z2049 8) 56)⟩,⟨Z2993,Z7320,Z2993,Z2993⟩⟩,⟨⟨Z503,Z4562,Z503,Z503⟩,⟨(R u12 Z1427 12),Z5451,(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u45 Z2312 45),Z6371,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u64 (R u56 Z3279 56) 64),Z7637,(R u64 (R u56 Z3279 56) 64),(R u64 (R u56 Z3279 56) 64)⟩⟩,⟨⟨Z927,Z5093,Z927,Z927⟩,⟨(R u127 (R u93 Z1583 93) 127),Z5575,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u113 Z2519 113),(R Z6769 u4 4),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3591⟩,⟨⟨Z1139,(R Z5224 u79 79),Z1139,Z1139⟩,⟨(R u108 Z1853 108),Z5699,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2769,Z6955,Z2769,Z2769⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4182,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1179,(R Z5249 u79 79),Z1179,Z1179⟩,⟨Z1940,Z5745,Z1940,Z1940⟩,⟨(R u56 Z2844 56),Z7084,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z292,Z4422,Z292,Z292⟩,⟨Z1357,(R Z5361 u84 84),Z1357,Z1357⟩,⟨(R u108 Z2176 108),Z6054,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u127 Z3043 127),Z7385,(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩,⟨⟨(R Z564 u79 79),(R Z4631 u103 103),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u29 Z1476 29),(R Z5486 u103 103),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2337 45),Z6522,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3433,Z7708,Z3433,Z3433⟩⟩,⟨⟨Z991,(R Z5140 u103 103),Z991,Z991⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5625 u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2575,(R Z6815 u4 4),Z2575,Z2575⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4223 u79 79) u103 103),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u8 Z1204 8),(R Z5270 u79 79),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z1972,(R Z5789 u103 103),Z1972,Z1972⟩,⟨(R u64 (R u56 Z2860 56) 64),Z7123,(R u64 (R u56 Z2860 56) 64),(R u64 (R u56 Z2860 56) 64)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4491,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1389,(R Z5388 u84 84),Z1389,Z1389⟩,⟨(R u108 Z2220 108),Z6139,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R u108 Z3086 108),Z7517,(R u108 Z3086 108),(R u108 Z3086 108)⟩⟩,⟨⟨(R Z695 u16 16),Z4699,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1502 29),Z5521,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2386 45),(R Z6723 u4 4),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3488⟩,⟨⟨(R u93 Z1076 93),(R Z5169 u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1763,(R Z5655 u103 103),Z1763,Z1763⟩,⟨(R u113 Z2616 113),(R Z6837 u4 4),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3721⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4272 u84 84),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R (R Z1250 u72 72) u84 84) u120 120),(R Z5293 u79 79),(R (R (R Z1250 u72 72) u84 84) u120 120),(R (R (R Z1250 u72 72) u84 84) u120 120)⟩,⟨(R u56 Z2033 56),(R Z5826 u103 103),(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨Z2976,Z7245,Z2976,Z2976⟩⟩,⟨⟨(R u65 Z441 65),Z4534,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1410,Z5425,Z1410,Z1410⟩,⟨(R u108 Z2285 108),Z6247,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨(R (R Z3208 u125 125) u128 128),Z7575,(R (R Z3208 u125 125) u128 128),(R (R Z3208 u125 125) u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5075 u84 84),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1534 93),Z5552,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2507 113),(R Z6752 u4 4),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3536⟩,⟨⟨Z1124,(R (R Z5206 u79 79) u84 84),Z1124,Z1124⟩,⟨Z1821,Z5677,Z1821,Z1821⟩,⟨(R u113 Z2708 113),Z6887,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4347,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1328,(R Z5333 u84 84),Z1328,Z1328⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),(R Z5966 u4 4),(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨Z2997,Z7337,Z2997,Z2997⟩⟩,⟨⟨(R Z507 u76 76),Z4583,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u12 Z1433 12),(R Z5456 u103 103),(R u12 Z1433 12),(R u12 Z1433 12)⟩,⟨(R u109 Z2317 109),Z6406,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u64 Z3283 64),Z7654,(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩,⟨⟨(R Z933 u84 84),Z5099,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1606,Z5587,Z1606,Z1606⟩,⟨(R u49 Z2525 49),(R Z6774 u4 4),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3616⟩,⟨⟨Z1144,(R Z5229 u79 79),Z1144,Z1144⟩,⟨(R u108 Z1858 108),(R Z5709 u103 103),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2779,Z6974,Z2779,Z2779⟩,(R Z4123 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4196 u79 79),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1184,(R Z5253 u79 79),Z1184,Z1184⟩,⟨Z1948,Z5759,Z1948,Z1948⟩,⟨(R u64 (R u56 Z2848 56) 64),Z7095,(R u64 (R u56 Z2848 56) 64),(R u64 (R u56 Z2848 56) 64)⟩⟩,⟨⟨(R Z296 u72 72),(R Z4439 u103 103),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1362,(R Z5368 u84 84),Z1362,Z1362⟩,⟨Z2182,Z6082,Z2182,Z2182⟩,⟨(R u64 Z3053 64),Z7495,(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),(R Z4644 u103 103),(R (R (R u12 Z588 12) u16 16) u44 44),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨(R u93 Z1485 93),Z5496,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2357 109),Z6550,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3439,Z7723,Z3439,Z3439⟩⟩,⟨⟨Z998,Z5148,Z998,Z998⟩,⟨Z1735,(R Z5630 u103 103),Z1735,Z1735⟩,⟨(R u49 Z2588 49),(R Z6821 u4 4),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4231 u79 79),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u56 Z1210 56),(R (R Z5277 u79 79) u103 103),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z1976,(R Z5794 u103 103),Z1976,Z1976⟩,⟨(R u113 Z2928 113),Z7137,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u8 Z356 8),Z4502,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1393,(R (R Z5394 u84 84) u103 103),Z1393,Z1393⟩,⟨Z2229,Z6162,Z2229,Z2229⟩,⟨Z3093,Z7531,Z3093,Z3093⟩⟩,⟨⟨Z722,Z4722,Z722,Z722⟩,⟨(R u29 Z1506 29),Z5526,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2409 109),(R Z6731 u4 4),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3498⟩,⟨⟨Z1091,Z5176,Z1091,Z1091⟩,⟨Z1788,Z5660,Z1788,Z1788⟩,⟨(R u56 Z2646 56),(R Z6843 u4 4),(R u56 Z2646 56),(R u56 Z2646 56)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4306 u84 84),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1254,(R Z5300 u79 79),Z1254,Z1254⟩,⟨(R u56 Z2038 56),Z5840,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨Z2983,Z7257,Z2983,Z2983⟩⟩,⟨⟨Z459,Z4544,Z459,Z459⟩,⟨Z1414,Z5437,Z1414,Z1414⟩,⟨(R u108 (R Z2293 u76 76) 108),Z6270,(R u108 (R Z2293 u76 76) 108),(R u108 (R Z2293 u76 76) 108)⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),Z7583,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5081 u84 84),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1554 29),(R Z5560 u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2511 113),(R Z6756 u4 4),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3564⟩,⟨⟨Z1131,(R Z5212 u79 79),Z1131,Z1131⟩,⟨(R (R Z1840 u4 4) u44 44),(R Z5684 u103 103),(R (R Z1840 u4 4) u44 44),(R (R Z1840 u4 4) u44 44)⟩,⟨(R u113 Z2720 113),Z6905,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3847⟩⟩,⟨⟨⟨Z244,Z4359,Z244,Z244⟩,⟨Z1337,(R Z5340 u84 84),Z1337,Z1337⟩,⟨(R u109 Z2121 109),(R Z5986 u4 4),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z3020 u63 63),Z7341,(R Z3020 u63 63),(R Z3020 u63 63)⟩⟩,⟨⟨Z512,Z4597,Z512,Z512⟩,⟨Z1452,(R Z5465 u103 103),Z1452,Z1452⟩,⟨(R u109 Z2322 109),Z6430,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3321,Z7673,Z3321,Z3321⟩⟩,⟨⟨Z944,Z5116,Z944,Z944⟩,⟨(R u80 Z1640 80),Z5595,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u49 Z2532 49),(R Z6795 u4 4),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3632⟩,⟨⟨Z1148,(R Z5235 u79 79),Z1148,Z1148⟩,⟨(R u108 Z1862 108),Z5715,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R Z2783 u120 120),Z7010,(R Z2783 u120 120),(R Z2783 u120 120)⟩,Z4138⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4155,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1169,(R Z5240 u79 79),Z1169,Z1169⟩,⟨(R u45 Z1873 45),(R Z5726 u103 103),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u56 Z2797 56),Z7055,(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R u8 Z262 8),Z4388,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1347,(R Z5350 u84 84),Z1347,Z1347⟩,⟨Z2154,(R Z6010 u4 4),Z2154,Z2154⟩,⟨(R u127 Z3030 127),Z7353,(R u127 Z3030 127),(R u127 Z3030 127)⟩⟩,⟨⟨Z554,Z4614,Z554,Z554⟩,⟨(R (R Z1464 u76 76) u84 84),Z5475,(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨(R u45 Z2330 45),Z6462,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3392,Z7688,Z3392,Z3392⟩⟩,⟨⟨Z980,Z5125,Z980,Z980⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5606,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2553 113),(R Z6803 u4 4),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4208 u79 79),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1195,(R (R Z5260 u79 79) u103 103),Z1195,Z1195⟩,⟨Z1962,(R Z5766 u103 103),Z1962,Z1962⟩,⟨(R u56 Z2853 56),Z7110,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R u8 Z303 8),Z4462,(R u8 Z303 8),(R u8 Z303 8)⟩,⟨Z1381,(R Z5379 u84 84),Z1381,Z1381⟩,⟨(R Z2211 u44 44),Z6118,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3061,Z7503,Z3061,Z3061⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4667,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1491 93),Z5510,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2362 109),Z6586,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3458,Z7803,Z3458,Z3458⟩⟩,⟨⟨(R Z1014 u4 4),Z5154,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨Z1751,Z5640,Z1751,Z1751⟩,⟨(R u113 Z2603 113),(R Z6829 u4 4),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4247 u79 79),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u56 Z1216 56),(R Z5283 u79 79),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z1996,Z5809,Z1996,Z1996⟩,⟨Z2958,Z7180,Z2958,Z2958⟩⟩,⟨⟨(R (R u8 (R Z375 u4 4) 8) u16 16),(R Z4522 u103 103),(R (R u8 (R Z375 u4 4) 8) u16 16),(R (R u8 (R Z375 u4 4) 8) u16 16)⟩,⟨Z1402,(R Z5403 u84 84),Z1402,Z1402⟩,⟨(R u108 Z2270 108),Z6190,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3158,Z7544,Z3158,Z3158⟩⟩,⟨⟨Z750,(R Z5060 u79 79),Z750,Z750⟩,⟨(R u93 Z1527 93),(R Z5534 u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2457 u16 16) u44 44),(R Z6737 u4 4),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,Z3512⟩,⟨⟨Z1108,(R (R Z5198 u79 79) u84 84),Z1108,Z1108⟩,⟨(R Z1812 u103 103),Z5666,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2668,(R Z6859 u4 4),Z2668,Z2668⟩,Z3759⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z4324,(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R u93 Z1292 93),(R Z5316 u84 84),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u8 Z2045 8),Z5854,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2989,Z7309,Z2989,Z2989⟩⟩,⟨⟨Z478,Z4556,Z478,Z478⟩,⟨Z1422,Z5444,Z1422,Z1422⟩,⟨(R u45 Z2303 45),Z6362,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u64 Z3276 64),Z7618,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩,⟨⟨Z907,Z5090,Z907,Z907⟩,⟨(R u29 Z1567 29),Z5569,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2516 113),(R Z6766 u4 4),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3577⟩,⟨⟨Z1136,(R Z5219 u79 79),Z1136,Z1136⟩,⟨(R u108 Z1849 108),Z5693,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u56 Z2750 56),Z6947,(R u56 Z2750 56),(R u56 Z2750 56)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4167,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1175,(R Z5245 u79 79),Z1175,Z1175⟩,⟨Z1924,Z5740,Z1924,Z1924⟩,⟨(R u56 Z2841 56),Z7062,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z282,Z4410,Z282,Z282⟩,⟨Z1354,(R Z5356 u84 84),Z1354,Z1354⟩,⟨(R Z2159 u44 44),Z6030,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u127 Z3037 127),Z7364,(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),(R Z4626 u103 103),(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨(R u29 Z1470 29),(R Z5482 u103 103),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2334 45),Z6482,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3397,Z7699,Z3397,Z3397⟩⟩,⟨⟨(R Z986 u84 84),Z5136,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5619,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2557 113),(R Z6812 u4 4),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3656⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4215 u79 79),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1199,(R Z5266 u79 79),Z1199,Z1199⟩,⟨Z1968,Z5777,Z1968,Z1968⟩,⟨(R u64 (R u56 Z2857 56) 64),Z7116,(R u64 (R u56 Z2857 56) 64),(R u64 (R u56 Z2857 56) 64)⟩⟩,⟨⟨Z320,(R Z4483 u103 103),Z320,Z320⟩,⟨Z1385,(R Z5384 u84 84),Z1385,Z1385⟩,⟨(R u108 Z2217 108),Z6134,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3080,Z7509,Z3080,Z3080⟩⟩,⟨⟨(R Z692 u16 16),Z4687,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5515,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2382,(R Z6713 u4 4),Z2382,Z2382⟩,⟨Z3464,Z7833,Z3464,Z3464⟩⟩,⟨⟨(R u29 Z1057 29),Z5162,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1760,Z5650,Z1760,Z1760⟩,⟨(R u113 Z2613 113),(R Z6834 u4 4),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4262 u84 84),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u56 (R u8 Z1221 8) 56),(R (R Z5289 u79 79) u103 103),(R u56 (R u8 Z1221 8) 56),(R u56 (R u8 Z1221 8) 56)⟩,⟨Z2001,(R Z5821 u103 103),Z2001,Z2001⟩,⟨Z2972,Z7227,Z2972,Z2972⟩⟩,⟨⟨(R u1 Z408 1),Z4527,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1407,(R Z5410 u84 84),Z1407,Z1407⟩,⟨(R u108 Z2279 108),Z6242,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨(R (R Z3205 u125 125) u128 128),Z7568,(R (R Z3205 u125 125) u128 128),(R (R Z3205 u125 125) u128 128)⟩⟩,⟨⟨(R u80 (R (R Z827 u72 72) u79 79) 80),(R Z5067 u79 79),(R u80 (R (R Z827 u72 72) u79 79) 80),(R u80 (R (R Z827 u72 72) u79 79) 80)⟩,⟨(R u93 Z1531 93),Z5544,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2497 49),(R Z6745 u4 4),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3530⟩,⟨⟨Z1119,(R (R Z5202 u79 79) u84 84),Z1119,Z1119⟩,⟨(R Z1817 u103 103),(R Z5672 u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2678 u84 84),(R Z6874 u4 4),(R Z2678 u84 84),(R Z2678 u84 84)⟩,Z3763⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z4336,(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1321,(R Z5324 u84 84),Z1321,Z1321⟩,⟨(R u56 (R u8 Z2050 8) 56),(R Z5954 u4 4),(R u56 (R u8 Z2050 8) 56),(R u56 (R u8 Z2050 8) 56)⟩,⟨Z2994,Z7321,Z2994,Z2994⟩⟩,⟨⟨Z504,Z4563,Z504,Z504⟩,⟨(R u12 Z1429 12),Z5452,(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨(R u109 Z2313 109),Z6378,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u64 Z3280 64),Z7638,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨(R Z930 u84 84),Z5095,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u93 Z1590 93),Z5578,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2521 113),(R Z6770 u4 4),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3613⟩,⟨⟨Z1140,(R Z5225 u79 79),Z1140,Z1140⟩,⟨(R u108 Z1855 108),Z5700,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2770,Z6959,Z2770,Z2770⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4183,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1180,(R (R Z5250 u79 79) u103 103),Z1180,Z1180⟩,⟨Z1943,Z5750,Z1943,Z1943⟩,⟨(R u64 (R u56 Z2845 56) 64),Z7087,(R u64 (R u56 Z2845 56) 64),(R u64 (R u56 Z2845 56) 64)⟩⟩,⟨⟨Z293,Z4424,Z293,Z293⟩,⟨Z1358,(R Z5363 u84 84),Z1358,Z1358⟩,⟨(R u108 Z2177 108),Z6058,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u127 Z3044 127),Z7489,(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨(R u12 Z568 12),(R Z4639 u103 103),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u29 Z1477 29),Z5488,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2338 45),Z6526,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3434,Z7718,Z3434,Z3434⟩⟩,⟨⟨Z993,Z5141,Z993,Z993⟩,⟨Z1712,(R Z5626 u103 103),Z1712,Z1712⟩,⟨(R u49 Z2578 49),(R Z6818 u4 4),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3674⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4226 u79 79),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u56 Z1205 56),(R Z5271 u79 79),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z1973,(R Z5790 u103 103),Z1973,Z1973⟩,⟨(R u56 Z2863 56),Z7124,(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),Z4492,(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨Z1390,(R (R Z5390 u84 84) u103 103),Z1390,Z1390⟩,⟨(R u108 Z2223 108),Z6146,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3087,Z7519,Z3087,Z3087⟩⟩,⟨⟨(R u80 Z708 80),Z4702,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1503 29),Z5522,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2393 45),(R Z6725 u4 4),(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3489⟩,⟨⟨(R u93 Z1077 93),(R Z5170 u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1765,Z5656,Z1765,Z1765⟩,⟨(R u113 Z2617 113),(R Z6839 u4 4),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3724⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4280 u84 84),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1251 u72 72) u120 120),(R Z5295 u79 79),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u8 Z2034 8),(R Z5829 u103 103),(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨Z2978,Z7248,Z2978,Z2978⟩⟩,⟨⟨(R u65 Z446 65),Z4535,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1411,Z5426,Z1411,Z1411⟩,⟨(R u108 (R Z2290 u76 76) 108),Z6250,(R u108 (R Z2290 u76 76) 108),(R u108 (R Z2290 u76 76) 108)⟩,⟨(R Z3209 u125 125),Z7576,(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5078 u84 84),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1535 93),Z5553,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2508 113),(R Z6753 u4 4),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3540⟩,⟨⟨Z1125,(R Z5208 u79 79),Z1125,Z1125⟩,⟨Z1824,Z5678,Z1824,Z1824⟩,⟨(R u113 Z2713 113),Z6893,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4350,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1330,(R Z5334 u84 84),Z1330,Z1330⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),(R Z5974 u4 4),(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨Z2998,Z7338,Z2998,Z2998⟩⟩,⟨⟨(R Z508 u76 76),(R Z4590 u103 103),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1440,Z5458,Z1440,Z1440⟩,⟨(R u109 Z2318 109),Z6410,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u64 (R u56 Z3284 56) 64),Z7661,(R u64 (R u56 Z3284 56) 64),(R u64 (R u56 Z3284 56) 64)⟩⟩,⟨⟨Z934,Z5100,Z934,Z934⟩,⟨(R u64 Z1624 64),Z5588,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u49 Z2526 49),(R Z6776 u4 4),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3617⟩,⟨⟨Z1145,(R Z5230 u79 79),Z1145,Z1145⟩,⟨(R u108 Z1859 108),Z5710,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2780,Z6976,Z2780,Z2780⟩,(R Z4126 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4199 u79 79),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1187,(R Z5255 u79 79),Z1187,Z1187⟩,⟨Z1951,(R Z5761 u103 103),Z1951,Z1951⟩,⟨(R u64 (R u56 Z2849 56) 64),Z7096,(R u64 (R u56 Z2849 56) 64),(R u64 (R u56 Z2849 56) 64)⟩⟩,⟨⟨(R Z297 u72 72),Z4442,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1368,(R Z5370 u84 84),Z1368,Z1368⟩,⟨Z2187,Z6105,Z2187,Z2187⟩,⟨Z3054,Z7496,Z3054,Z3054⟩⟩,⟨⟨(R (R (R u12 (R Z590 u4 4) 12) u16 16) u44 44),Z4650,(R (R (R u12 (R Z590 u4 4) 12) u16 16) u44 44),(R (R (R u12 (R Z590 u4 4) 12) u16 16) u44 44)⟩,⟨(R u93 Z1486 93),Z5497,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2358 109),Z6554,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3451,Z7733,Z3451,Z3451⟩⟩,⟨⟨Z1000,(R Z5149 u103 103),Z1000,Z1000⟩,⟨Z1736,Z5632,Z1736,Z1736⟩,⟨(R u49 Z2589 49),(R Z6823 u4 4),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4235 u79 79),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u56 (R u8 Z1211 8) 56),(R Z5278 u79 79),(R u56 (R u8 Z1211 8) 56),(R u56 (R u8 Z1211 8) 56)⟩,⟨Z1983,Z5796,Z1983,Z1983⟩,⟨(R u113 Z2933 113),Z7146,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u8 Z357 8),Z4503,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1395,(R (R Z5395 u84 84) u103 103),Z1395,Z1395⟩,⟨Z2230,Z6170,Z2230,Z2230⟩,⟨(R u108 Z3094 108),Z7533,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨(R Z745 u16 16),Z4723,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1507 29),Z5527,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u127 (R u109 Z2411 109) 127),(R Z6732 u4 4),(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩,Z3500⟩,⟨⟨Z1095,Z5180,Z1095,Z1095⟩,⟨Z1789,Z5661,Z1789,Z1789⟩,⟨(R u56 Z2647 56),(R Z6848 u4 4),(R u56 Z2647 56),(R u56 Z2647 56)⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4307 u84 84),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u29 Z1255 29),(R Z5301 u79 79),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u8 Z2039 8),Z5841,(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨Z2984,Z7259,Z2984,Z2984⟩⟩,⟨⟨(R u12 Z460 12),Z4546,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u12 Z1416 12),Z5438,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u108 (R Z2294 u76 76) 108),Z6286,(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),Z7585,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5085 u84 84),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1555 29),(R Z5561 u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2512 113),(R Z6758 u4 4),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3566⟩,⟨⟨Z1132,(R Z5213 u79 79),Z1132,Z1132⟩,⟨(R (R Z1844 u4 4) u44 44),(R Z5685 u103 103),(R (R Z1844 u4 4) u44 44),(R (R Z1844 u4 4) u44 44)⟩,⟨(R Z2731 u125 125),Z6906,(R Z2731 u125 125),(R Z2731 u125 125)⟩,Z3854⟩⟩,⟨⟨⟨Z247,Z4362,Z247,Z247⟩,⟨Z1341,(R Z5341 u84 84),Z1341,Z1341⟩,⟨(R u109 Z2122 109),(R Z5990 u4 4),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z3021 u63 63),Z7345,(R Z3021 u63 63),(R Z3021 u63 63)⟩⟩,⟨⟨(R u12 Z518 12),Z4599,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R (R Z1460 u76 76) u84 84),Z5466,(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u109 Z2324 109),Z6434,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3333,Z7674,Z3333,Z3333⟩⟩,⟨⟨Z959,Z5117,Z959,Z959⟩,⟨(R u80 Z1644 80),Z5596,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2549 113),(R Z6798 u4 4),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3633⟩,⟨⟨Z1154,(R Z5236 u79 79),Z1154,Z1154⟩,⟨Z1863,(R Z5717 u103 103),Z1863,Z1863⟩,⟨(R Z2784 u120 120),Z7011,(R Z2784 u120 120),(R Z2784 u120 120)⟩,Z4142⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4156,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1171,(R Z5241 u79 79),Z1171,Z1171⟩,⟨(R u109 Z1905 109),(R Z5729 u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u127 Z2828 127),Z7056,(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨(R u8 Z263 8),(R Z4391 u103 103),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1348,(R Z5352 u84 84),Z1348,Z1348⟩,⟨Z2156,(R Z6014 u4 4),Z2156,Z2156⟩,⟨(R u127 Z3031 127),Z7354,(R u127 Z3031 127),(R u127 Z3031 127)⟩⟩,⟨⟨Z558,Z4616,Z558,Z558⟩,⟨(R (R Z1465 u76 76) u84 84),Z5476,(R (R Z1465 u76 76) u84 84),(R (R Z1465 u76 76) u84 84)⟩,⟨(R u45 Z2331 45),Z6470,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3393,Z7689,Z3393,Z3393⟩⟩,⟨⟨(R Z983 u84 84),Z5128,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5610,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2554 113),(R Z6806 u4 4),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4210 u79 79),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1196,(R Z5261 u79 79),Z1196,Z1196⟩,⟨Z1963,Z5768,Z1963,Z1963⟩,⟨(R u64 (R u56 Z2854 56) 64),Z7112,(R u64 (R u56 Z2854 56) 64),(R u64 (R u56 Z2854 56) 64)⟩⟩,⟨⟨(R u8 Z308 8),Z4470,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1382,(R Z5380 u84 84),Z1382,Z1382⟩,⟨(R Z2212 u44 44),Z6122,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u64 Z3063 64),Z7504,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4675,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1493 93),Z5511,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2363 109),Z6606,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3460,Z7804,Z3460,Z3460⟩⟩,⟨⟨(R Z1015 u4 4),Z5155,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨Z1755,Z5641,Z1755,Z1755⟩,⟨(R u113 Z2604 113),(R Z6830 u4 4),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4248 u79 79),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u56 (R u8 Z1217 8) 56),(R (R Z5285 u79 79) u103 103),(R u56 (R u8 Z1217 8) 56),(R u56 (R u8 Z1217 8) 56)⟩,⟨Z1998,Z5814,Z1998,Z1998⟩,⟨Z2959,Z7203,Z2959,Z2959⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),(R Z4523 u103 103),(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨Z1403,(R Z5405 u84 84),Z1403,Z1403⟩,⟨(R u108 Z2273 108),Z6202,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u64 Z3169 64),Z7552,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R u80 Z819 80),(R Z5062 u79 79),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u93 Z1528 93),Z5536,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u108 (R u80 Z2468 80) 108),(R Z6740 u4 4),(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩,Z3521⟩,⟨⟨Z1111,(R (R Z5199 u79 79) u84 84),Z1111,Z1111⟩,⟨(R Z1813 u103 103),Z5667,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R Z2675 u120 120),(R Z6860 u4 4),(R Z2675 u120 120),(R Z2675 u120 120)⟩,Z3760⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z4326,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u93 Z1293 93),(R Z5320 u84 84),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u56 (R u8 Z2046 8) 56),Z5855,(R u56 (R u8 Z2046 8) 56),(R u56 (R u8 Z2046 8) 56)⟩,⟨Z2990,Z7312,Z2990,Z2990⟩⟩,⟨⟨Z492,(R Z4559 u103 103),Z492,Z492⟩,⟨(R u12 Z1423 12),Z5448,(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨(R u45 Z2304 45),Z6369,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u64 Z3277 64),Z7620,(R u64 Z3277 64),(R u64 Z3277 64)⟩⟩,⟨⟨Z908,Z5091,Z908,Z908⟩,⟨(R u93 Z1580 93),Z5570,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2517 113),(R Z6767 u4 4),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3579⟩,⟨⟨Z1137,(R Z5220 u79 79),Z1137,Z1137⟩,⟨Z1850,Z5695,Z1850,Z1850⟩,⟨Z2754,Z6950,Z2754,Z2754⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4171,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1177,(R Z5247 u79 79),Z1177,Z1177⟩,⟨Z1936,Z5741,Z1936,Z1936⟩,⟨(R u64 (R u56 Z2842 56) 64),Z7063,(R u64 (R u56 Z2842 56) 64),(R u64 (R u56 Z2842 56) 64)⟩⟩,⟨⟨Z290,Z4411,Z290,Z290⟩,⟨Z1355,(R Z5358 u84 84),Z1355,Z1355⟩,⟨(R u108 Z2164 108),Z6046,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u127 Z3038 127),Z7371,(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4627 u103 103),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1473 29),(R Z5483 u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2335 45),Z6502,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3399,Z7706,Z3399,Z3399⟩⟩,⟨⟨Z988,Z5138,Z988,Z988⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5622,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2558 113),(R Z6813 u4 4),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3660⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4216 u79 79),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1200,(R Z5268 u79 79),Z1200,Z1200⟩,⟨Z1969,Z5780,Z1969,Z1969⟩,⟨(R u64 (R u56 Z2858 56) 64),Z7120,(R u64 (R u56 Z2858 56) 64),(R u64 (R u56 Z2858 56) 64)⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R Z4484 u103 103),(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨Z1386,(R Z5385 u84 84),Z1386,Z1386⟩,⟨(R u108 Z2218 108),Z6137,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u108 Z3081 108),Z7514,(R u108 Z3081 108),(R u108 Z3081 108)⟩⟩,⟨⟨(R Z693 u16 16),Z4688,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1500,Z5518,Z1500,Z1500⟩,⟨(R u45 Z2383 45),(R Z6719 u4 4),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3465,Z7835,Z3465,Z3465⟩⟩,⟨⟨Z1065,Z5163,Z1065,Z1065⟩,⟨Z1761,Z5653,Z1761,Z1761⟩,⟨(R u113 Z2614 113),(R Z6835 u4 4),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4268 u84 84),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1229,(R (R Z5290 u79 79) u103 103),Z1229,Z1229⟩,⟨Z2030,(R Z5823 u103 103),Z2030,Z2030⟩,⟨Z2973,Z7230,Z2973,Z2973⟩⟩,⟨⟨(R u65 Z434 65),Z4530,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1408,(R Z5415 u84 84),Z1408,Z1408⟩,⟨(R u108 Z2280 108),Z6245,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R (R Z3206 u125 125) u128 128),Z7570,(R (R Z3206 u125 125) u128 128),(R (R Z3206 u125 125) u128 128)⟩⟩,⟨⟨(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),(R Z5070 u79 79),(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80)⟩,⟨(R u93 Z1532 93),Z5548,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2502 49),(R Z6750 u4 4),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3531⟩,⟨⟨Z1121,(R (R Z5203 u79 79) u84 84),Z1121,Z1121⟩,⟨Z1818,Z5674,Z1818,Z1818⟩,⟨(R (R Z2679 u84 84) u120 120),(R Z6875 u4 4),(R (R Z2679 u84 84) u120 120),(R (R Z2679 u84 84) u120 120)⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4338 u103 103),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1322,(R Z5325 u84 84),Z1322,Z1322⟩,⟨Z2067,(R Z5958 u4 4),Z2067,Z2067⟩,⟨Z2995,Z7332,Z2995,Z2995⟩⟩,⟨⟨Z505,Z4579,Z505,Z505⟩,⟨(R u12 Z1430 12),Z5454,(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u109 Z2314 109),Z6382,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u64 (R u56 Z3281 56) 64),Z7641,(R u64 (R u56 Z3281 56) 64),(R u64 (R u56 Z3281 56) 64)⟩⟩,⟨⟨(R Z931 u84 84),Z5096,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5579,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨Z2522,(R Z6771 u4 4),Z2522,Z2522⟩,Z3614⟩,⟨⟨Z1142,(R (R Z5227 u79 79) u103 103),Z1142,Z1142⟩,⟨Z1856,Z5705,Z1856,Z1856⟩,⟨Z2777,Z6971,Z2777,Z2777⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4192 u79 79) u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1181,(R Z5251 u79 79),Z1181,Z1181⟩,⟨Z1945,Z5754,Z1945,Z1945⟩,⟨(R u56 Z2846 56),Z7089,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R Z294 u72 72),Z4426,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1359,(R (R Z5365 u84 84) u103 103),Z1359,Z1359⟩,⟨(R u108 Z2178 108),Z6062,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z3049,Z7490,Z3049,Z3049⟩⟩,⟨⟨(R (R u12 (R Z586 u4 4) 12) u16 16),(R Z4642 u103 103),(R (R u12 (R Z586 u4 4) 12) u16 16),(R (R u12 (R Z586 u4 4) 12) u16 16)⟩,⟨(R u29 Z1483 29),Z5491,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2339 45),Z6534,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3436,Z7719,Z3436,Z3436⟩⟩,⟨⟨Z994,Z5142,Z994,Z994⟩,⟨Z1723,(R Z5627 u103 103),Z1723,Z1723⟩,⟨(R u49 Z2579 49),(R Z6819 u4 4),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4227 u79 79),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u8 Z1207 8),(R Z5274 u79 79),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z1974,(R Z5791 u103 103),Z1974,Z1974⟩,⟨(R u49 Z2895 49),Z7129,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z4494,(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨Z1391,(R (R Z5391 u84 84) u103 103),Z1391,Z1391⟩,⟨(R u108 Z2224 108),Z6150,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u108 Z3088 108),Z7523,(R u108 Z3088 108),(R u108 Z3088 108)⟩⟩,⟨⟨(R u80 Z711 80),Z4703,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u29 Z1504 29),Z5523,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2395 45),(R Z6726 u4 4),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3493⟩,⟨⟨(R u93 Z1082 93),Z5172,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1770,Z5657,Z1770,Z1770⟩,⟨Z2628,(R Z6840 u4 4),Z2628,Z2628⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4296 u84 84),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R (R Z1252 u72 72) u84 84) u120 120),(R Z5296 u79 79),(R (R (R Z1252 u72 72) u84 84) u120 120),(R (R (R Z1252 u72 72) u84 84) u120 120)⟩,⟨(R u56 Z2036 56),(R Z5830 u103 103),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨Z2979,Z7249,Z2979,Z2979⟩⟩,⟨⟨(R u65 Z447 65),Z4542,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1412,Z5428,Z1412,Z1412⟩,⟨(R u108 (R Z2291 u76 76) 108),Z6258,(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨(R u127 Z3254 127),Z7580,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5079 u84 84),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1536 93),Z5556,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2509 113),(R Z6754 u4 4),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3542⟩,⟨⟨Z1127,(R Z5209 u79 79),Z1127,Z1127⟩,⟨Z1830,(R Z5681 u103 103),Z1830,Z1830⟩,⟨(R u113 Z2714 113),Z6901,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4352,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1331,(R Z5335 u84 84),Z1331,Z1331⟩,⟨(R u45 Z2084 45),(R Z5978 u4 4),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2999,Z7339,Z2999,Z2999⟩⟩,⟨⟨(R Z509 u76 76),(R Z4591 u103 103),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1443,Z5461,Z1443,Z1443⟩,⟨(R u109 Z2319 109),Z6418,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3319,Z7662,Z3319,Z3319⟩⟩,⟨⟨Z936,Z5109,Z936,Z936⟩,⟨(R Z1627 u16 16),Z5592,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2528 49),(R Z6793 u4 4),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3619⟩,⟨⟨Z1146,(R Z5232 u79 79),Z1146,Z1146⟩,⟨Z1860,Z5712,Z1860,Z1860⟩,⟨(R Z2781 u120 120),Z6977,(R Z2781 u120 120),(R Z2781 u120 120)⟩,Z4130⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4202 u79 79),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1190,(R Z5256 u79 79),Z1190,Z1190⟩,⟨Z1956,(R Z5762 u103 103),Z1956,Z1956⟩,⟨(R u56 Z2850 56),Z7099,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z298,Z4447,Z298,Z298⟩,⟨Z1369,(R Z5371 u84 84),Z1369,Z1369⟩,⟨Z2189,Z6106,Z2189,Z2189⟩,⟨Z3056,Z7498,Z3056,Z3056⟩⟩,⟨⟨(R (R (R u12 (R Z591 u4 4) 12) u16 16) u44 44),Z4651,(R (R (R u12 (R Z591 u4 4) 12) u16 16) u44 44),(R (R (R u12 (R Z591 u4 4) 12) u16 16) u44 44)⟩,⟨(R u93 Z1487 93),Z5500,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2359 109),Z6570,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3452,Z7735,Z3452,Z3452⟩⟩,⟨⟨Z1002,Z5150,Z1002,Z1002⟩,⟨Z1737,Z5633,Z1737,Z1737⟩,⟨(R u49 Z2590 49),(R Z6824 u4 4),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4242 u79 79),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u8 Z1213 8),(R Z5279 u79 79),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z1984,Z5804,Z1984,Z1984⟩,⟨(R u113 Z2934 113),Z7147,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u8 Z363 8),Z4506,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1396,(R Z5398 u84 84),Z1396,Z1396⟩,⟨Z2232,Z6178,Z2232,Z2232⟩,⟨(R u108 Z3098 108),Z7540,(R u108 Z3098 108),(R u108 Z3098 108)⟩⟩,⟨⟨(R Z746 u16 16),Z4724,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1508 29),Z5529,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u127 (R u109 Z2420 109) 127),(R Z6734 u4 4),(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩,Z3505⟩,⟨⟨Z1101,Z5181,Z1101,Z1101⟩,⟨Z1791,Z5663,Z1791,Z1791⟩,⟨Z2648,(R Z6850 u4 4),Z2648,Z2648⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4314,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1281 93),(R Z5304 u79 79),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u56 (R u8 Z2040 8) 56),Z5844,(R u56 (R u8 Z2040 8) 56),(R u56 (R u8 Z2040 8) 56)⟩,⟨Z2985,Z7266,Z2985,Z2985⟩⟩,⟨⟨(R u12 Z471 12),Z4547,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1418,Z5440,Z1418,Z1418⟩,⟨(R u45 Z2297 45),Z6350,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),Z7588,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨Z883,(R Z5086 u84 84),Z883,Z883⟩,⟨(R u29 Z1556 29),(R Z5563 u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2513 113),(R Z6759 u4 4),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3569⟩,⟨⟨Z1133,(R Z5215 u79 79),Z1133,Z1133⟩,⟨(R u108 Z1846 108),Z5687,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2734,Z6920,Z2734,Z2734⟩,Z3856⟩⟩,⟨⟨⟨(R u8 Z249 8),Z4364,(R u8 Z249 8),(R u8 Z249 8)⟩,⟨Z1343,(R Z5345 u84 84),Z1343,Z1343⟩,⟨Z2133,(R Z5994 u4 4),Z2133,Z2133⟩,⟨Z3023,Z7347,Z3023,Z3023⟩⟩,⟨⟨(R u12 Z519 12),Z4603,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R Z1461 u84 84),Z5467,(R Z1461 u84 84),(R Z1461 u84 84)⟩,⟨(R u109 Z2326 109),Z6450,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3335,Z7675,Z3335,Z3335⟩⟩,⟨⟨Z960,Z5120,Z960,Z960⟩,⟨(R u80 Z1646 80),Z5598,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u113 Z2550 113),(R Z6800 u4 4),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3639⟩,⟨⟨Z1155,(R Z5237 u79 79),Z1155,Z1155⟩,⟨(R u108 Z1864 108),Z5719,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R Z2786 u120 120),Z7037,(R Z2786 u120 120),(R Z2786 u120 120)⟩,Z4146⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26069 ok26069)
